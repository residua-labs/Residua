-- provenance: ours (searched: reports/rsx-lrc/W11Run.lean, semantics/Rsx/CompileWasm.rsd, semantics/Rsx/LowerCode.rsd, lib/lrc/Pipeline.rsd and lib/lrc/KnownApply.rsd: isolated OS worker processes with m_rc=1 single-threaded heaps for frontend eta-check, erasure, and adaptive-LPT stateless pipeline maps, freeing frontend state immediately after erasure and shutting down before emission; plus a persistent dedicated-thread pool for canonical KnownApply with cached summaries, ResultArity, Specialize, LocalWords, and adaptive LPT typed emission; results merged in canonical index order)
import RsxCompileWasm

/-!
# The native compiler on several cores

This module accelerates `w11-compile --workers W` (`W > 1`) while producing the exact bytes of
the one-core compile (`--workers 1`) and leaving every definition inside `RsxCompileWasm`'s
closure untouched:

1. **Isolated OS worker subprocesses (`ProcPool`)**: processes of `w11-compile --w11-worker`
   (spawned with `setsid := true` and cleaned up via `Child.kill` + `Child.wait`, zero external `kill`),
   each with a private single-threaded Lean heap (`m_rc = 1`, full Perceus in-place reuse) for:
   - frontend `etaRows` + `validateCanonicalExecRawBodies` and dynamic work-stealing `eraseR2Arena`
     (full syntactic BFS pre-queue sorted largest-first, re-interned into the coordinator's `LArena`
     in exact single-core queue order), releasing all frontend state (`FreeFeState`) immediately
     after `fe.erase_reach`;
   - adaptive-LPT stateless pipeline declaration maps (`mergeCases`, `joinOnce + provedRewrites`,
     `plStepPreRcGuard`, `RecordReads.schedule + plStepPreRcMainWith`, `plStepPostRc`,
     `plStepPostInlineFold`, `plStepPostInlineMem`, `plStepLastFold + plStepCondStructuralFuel`),
     returning freshly decoded `m_rc = 1` declarations to the coordinator and shutting down
     immediately before emission.
2. **Proved-equal $O(1)$ de Bruijn renaming (`FastRen`)** and linear-time free-variable union for
   `convArenaGo` (`fastRen_id`, `fastRen_lift`, `fastRen_ofCaps_eq`).
3. **Persistent dedicated-thread pool (`ThreadPool`)**: `W - 1` long-lived 512 MiB threads for
   canonical `KnownApply` (1-decl stealing on large waves, pointer-identity `BodyInfo` reuse across
   incremental `optimizeAfterWith` rounds), `ResultArity`, `Specialize` (`.pap` fast-skip, parallel
   `loopHeads`, `wrapSites`, and ground-closure call pre-filter), `ScalarFields`/`LocalWords`/`LimbLiteral`,
   and adaptive LPT typed emission (`emitOnRuns`).

Every parallel replacement stands beside the canonical single-core definition with kernel-checked
equalities (`revWFns_eq`, `postWFns_eq`, `lrcPostFns_append`, `fastRen_id`, `fastRen_lift`,
`idxOf_none_of_allBelow`, `checkLutAt_sound`, `fastRen_ofCaps_eq`, `plMapDeclGo_eq`,
`plMapDecl_eq_map`, `plMapDecl_append`, `provedRewritesChecked_eq_map`,
`provedRewritesChecked_append`, `recordReads_fuse_eq`, `lastFoldFuel_fuse_eq`, `joinOnce_eq_map`,
`joinOnce_provedRewrites_fuse_eq`, `edbElimDecls_append`, `sp_isClosure_has_pap`, `sp_absBuilt_no_pap`,
`mergeCases_eq_map`, `pkRwDecls_eq_map`, `rgNewBodies_eq_map`, `bwApplyDecls_eq_map`, `sinkProj_eq_map`).
Without `--workers` (or with 1) and without `--phases`, `W11Run` calls `emitRsxWasm` directly and
this file is not reached.
-/

open Rsx.LowerCode
open Rsx.Lower

namespace W11Par

-- Private-symbol bridges into `RsxWasmInput`, `RsxCompileWasm`, `KnownApply`, `Specialize`, and `ResultArity` (no `import Lean` needed).
local macro "input%" id:ident : term => do
  let p := Lean.Name.num `_private.RsxWasmInput 0
  return Lean.mkIdentFrom id (p ++ `Rsx.LowerCode ++ id.getId)

local macro "input@" id:ident : term => do
  let p := Lean.Name.num `_private.RsxWasmInput 0
  let n := Lean.mkIdentFrom id (p ++ `Rsx.LowerCode ++ id.getId)
  `(@$n)

local macro "compile%" id:ident : term => do
  let p := Lean.Name.num `_private.RsxCompileWasm 0
  return Lean.mkIdentFrom id (p ++ `Rsx.LowerCode ++ id.getId)

local macro "ka%" id:ident : term => do
  let p := Lean.Name.num `_private.WasmLrc_KnownApply 0
  return Lean.mkIdentFrom id (p ++ `Lrc.KnownApply ++ id.getId)

local macro "sp%" id:ident : term => do
  let p := Lean.Name.num `_private.WasmLrc_Specialize 0
  return Lean.mkIdentFrom id (p ++ `Lrc.Specialize ++ id.getId)

local macro "ra%" id:ident : term => do
  let p := Lean.Name.num `_private.WasmLrc_ResultArity 0
  return Lean.mkIdentFrom id (p ++ `Lrc.ResultArity ++ id.getId)

/-! ## Worker thread stack size -/

@[extern "_ZN4lean7lthread21set_thread_stack_sizeEm"]
opaque threadStackSizeRaw (bytes : USize) : USize

@[noinline] def setWorkerStack (bytes : Nat) : IO Unit := do
  let r ← IO.mkRef (threadStackSizeRaw (USize.ofNat bytes))
  let _ ← r.get

/-- The main thread's stack in w11.recipe's Darwin link (`-stack_size 0x20000000`) and the jobs' `ulimit -s`. -/
def mainStackBytes : Nat := 0x20000000

/-! ## Phase clock -/

/-- A row for each phase or map run: its label, its nanoseconds, the size of its result. -/
abbrev Clock := IO.Ref (Array (String × Nat × Nat))

def newClock : IO Clock := IO.mkRef #[]

/-- A value computed where the action stands, not before or after it. -/
@[noinline] def nowPure {α : Type} (x : Unit → α) : BaseIO α := pure (x ())

@[noinline] def rowed {α : Type} (clk : Clock) (label : String) (size : α → Nat) (x : Unit → α) : BaseIO α := do
  let t0 ← IO.monoNanosNow
  let v ← nowPure x
  let t1 ← IO.monoNanosNow
  clk.modify fun rows => rows.push (label, t1 - t0, size v)
  return v

@[noinline, never_extract] unsafe def timed {α : Type} (clk : Clock) (label : String) (size : α → Nat) (x : Unit → α) : α :=
  unsafeBaseIO (rowed clk label size x)

@[noinline] def timedIO {α : Type} (clk : Clock) (label : String) (size : α → Nat) (act : IO α) : IO α := do
  let t0 ← IO.monoNanosNow
  let v ← act
  let t1 ← IO.monoNanosNow
  clk.modify fun rows => rows.push (label, t1 - t0, size v)
  return v

def writeClock (clk : Clock) (totalNanos : Nat) (path : String) : IO Unit := do
  let rows ← clk.get
  IO.FS.withFile path .write fun h => do
    h.putStrLn "phase\tus\tsize"
    for (label, ns, size) in rows do
      h.putStrLn s!"{label}\t{ns / 1000}\t{size}"
    h.putStrLn s!"total\t{totalNanos / 1000}\t0"

/-! ## Kernel-checked equality theorems -/

/-- Reversing accumulator law for `revWFns` (`[propext]`). -/
theorem revWFns_eq : ∀ (xs acc : List WFn), revWFns xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | f :: fs, acc => by simp [revWFns, revWFns_eq fs]

/-- Post-processing law for `postWFns` (`[propext, Quot.sound]`). -/
theorem postWFns_eq (doRi doReg : Bool) (dup drop : WFn) : ∀ (xs acc : List WFn),
    postWFns doRi doReg dup drop xs acc =
      acc.reverse ++ xs.map (fun f => let f1 := if doRi then riFunction dup drop f else f
                                      if doReg then rgFn f1 else f1)
  | [], acc => by simp [postWFns, revWFns_eq]
  | f :: fs, acc => by simp [postWFns, postWFns_eq doRi doReg dup drop fs]

/-- Append homomorphism of `lrcPostFns` (`[propext, Quot.sound]`). -/
theorem lrcPostFns_append (plan : LrcModulePlan) (xs ys : List WFn) :
    lrcPostFns plan (xs ++ ys) = lrcPostFns plan xs ++ lrcPostFns plan ys := by
  simp [lrcPostFns, postWFns_eq]

/-- $O(1)$ de Bruijn renaming representation replacing nested `liftRen` closures and linear `idxOf` scans. -/
inductive FastRenBase where
  | id
  | lut (arr : Array Nat) (defVal : Nat)
  | fallback (fs : List Nat)

structure FastRen where
  base : FastRenBase := .id
  depth : Nat := 0

def FastRen.id : FastRen := {}
def FastRen.lift (r : FastRen) : FastRen := { r with depth := r.depth + 1 }

def FastRen.applyBase : FastRenBase → Nat → Nat
  | .id, i => i
  | .lut _ _, 0 => 0
  | .lut arr defVal, j + 1 => (arr.get? j).getD defVal
  | .fallback fs, i => Rsx.Lower.capRen fs i

def FastRen.apply (r : FastRen) (i : Nat) : Nat :=
  if i < r.depth then i else FastRen.applyBase r.base (i - r.depth) + r.depth

/-- Identity renaming law (`[propext]`). -/
theorem fastRen_id (i : Nat) : FastRen.id.apply i = i := by
  simp [FastRen.id, FastRen.apply, FastRen.applyBase]

/-- Binder-lift law matching `Rsx.Lower.liftRen` (`[propext, Quot.sound]`). -/
theorem fastRen_lift (r : FastRen) (i : Nat) : r.lift.apply i = Rsx.Lower.liftRen r.apply i := by
  cases i with
  | zero => simp [FastRen.lift, FastRen.apply, Rsx.Lower.liftRen]
  | succ j =>
    simp only [FastRen.lift, FastRen.apply, Rsx.Lower.liftRen]
    by_cases h : j < r.depth
    · have h1 : j + 1 < r.depth + 1 := by omega
      simp [h, h1]
    · have h1 : ¬ j + 1 < r.depth + 1 := by omega
      have h2 : j + 1 - (r.depth + 1) = j - r.depth := by omega
      simp [h, h1, h2, Nat.add_assoc]

def checkLutAt (arr : Array Nat) (fs : List Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (arr.get? k == some ((Rsx.Lower.idxOf k fs).getD fs.length + 1)) && checkLutAt arr fs k

def allBelow (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < n) && allBelow n xs

/-- Out-of-range indices are absent from `fs` (`[propext, Quot.sound]`). -/
theorem idxOf_none_of_allBelow (n j : Nat) (hge : n ≤ j) : ∀ fs, allBelow n fs = true → Rsx.Lower.idxOf j fs = none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : j ≠ x := by omega
    simp [Rsx.Lower.idxOf, hne, idxOf_none_of_allBelow n j hge xs h.2]

/-- Soundness of the bounded lookup-table verifier `checkLutAt` (`[propext, Quot.sound]`). -/
theorem checkLutAt_sound (arr : Array Nat) (fs : List Nat) :
    ∀ k j, j < k → checkLutAt arr fs k = true → arr.get? j = some ((Rsx.Lower.idxOf j fs).getD fs.length + 1)
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, hc => by
    simp only [checkLutAt, Bool.and_eq_true, beq_iff_eq] at hc
    by_cases heq : j = k
    · subst heq; exact hc.1
    · exact checkLutAt_sound arr fs k j (by omega) hc.2

def buildCapLut (fs : List Nat) : Array Nat := Id.run do
  let maxV := fs.foldl max 0
  if maxV ≥ 512 then return #[]
  let defVal := fs.length + 1
  let mut arr := mkArray (maxV + 1) defVal
  for (i, x) in fs.enum.reverse do
    arr := arr.set! x (i + 1)
  return arr

def FastRen.ofCaps (fs : List Nat) : FastRen :=
  match fs with
  | [] => { base := .fallback [], depth := 0 }
  | _ :: _ =>
    let arr := buildCapLut fs
    if !arr.isEmpty && allBelow arr.size fs && checkLutAt arr fs arr.size then
      { base := .lut arr (fs.length + 1), depth := 0 }
    else
      { base := .fallback fs, depth := 0 }

/-- `FastRen.ofCaps` agrees pointwise with `Rsx.Lower.capRen` (`[propext, Quot.sound]`). -/
theorem fastRen_ofCaps_eq (fs : List Nat) (i : Nat) : (FastRen.ofCaps fs).apply i = Rsx.Lower.capRen fs i := by
  cases fs with
  | nil => simp [FastRen.ofCaps, FastRen.apply, FastRen.applyBase]
  | cons x xs =>
    dsimp only [FastRen.ofCaps]
    split
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      cases i with
      | zero => simp [FastRen.apply, FastRen.applyBase, Rsx.Lower.capRen]
      | succ j =>
        simp only [FastRen.apply, FastRen.applyBase, Rsx.Lower.capRen, Nat.not_lt_zero, ite_false,
          Nat.sub_zero, Nat.add_zero]
        by_cases hlt : j < (buildCapLut (x :: xs)).size
        · rw [checkLutAt_sound _ (x :: xs) _ j hlt hok.2]; rfl
        · have hnone : (buildCapLut (x :: xs)).get? j = none := by
            simp [Array.get?, hlt]
          rw [hnone, idxOf_none_of_allBelow _ j (by omega) (x :: xs) hok.1.2]
          rfl
    · simp [FastRen.apply, FastRen.applyBase]

/-- Single-declaration step of `Lrc.provedRewritesChecked`. -/
def prCheckedDecl (d : Lrc.Decl) : Lrc.Decl :=
  let d1 := Lrc.declProvedRewrites d
  if Lrc.prAcceptsDecl d d1 then d1 else d

/-- Tail-recursive `Lrc.plMapDeclGo` equals reversed accumulator plus `List.map` (`[propext]`). -/
theorem plMapDeclGo_eq (f : Lrc.Decl → Lrc.Decl) :
    ∀ (ds acc : List Lrc.Decl), Lrc.plMapDeclGo f ds acc = acc.reverse ++ ds.map f
  | [], acc => by simp [Lrc.plMapDeclGo]
  | d :: ds, acc => by simp [Lrc.plMapDeclGo, plMapDeclGo_eq f ds]

/-- `Lrc.plMapDecl` equals `List.map` (`[propext]`). -/
theorem plMapDecl_eq_map (f : Lrc.Decl → Lrc.Decl) (ds : List Lrc.Decl) :
    Lrc.plMapDecl f ds = ds.map f := by
  simpa [Lrc.plMapDecl] using plMapDeclGo_eq f ds []

/-- Chunk-append homomorphism of `Lrc.plMapDecl` (`[propext]`). -/
theorem plMapDecl_append (f : Lrc.Decl → Lrc.Decl) (xs ys : List Lrc.Decl) :
    Lrc.plMapDecl f (xs ++ ys) = Lrc.plMapDecl f xs ++ Lrc.plMapDecl f ys := by
  simp [plMapDecl_eq_map]

/-- `Lrc.provedRewritesChecked` equals `List.map prCheckedDecl` (`[propext]`). -/
theorem provedRewritesChecked_eq_map :
    ∀ (ds : List Lrc.Decl), Lrc.provedRewritesChecked ds = ds.map prCheckedDecl
  | [] => rfl
  | d :: ds => by simp [Lrc.provedRewritesChecked, prCheckedDecl, provedRewritesChecked_eq_map ds]

/-- Chunk-append homomorphism of `Lrc.provedRewritesChecked` (`[propext]`). -/
theorem provedRewritesChecked_append (xs ys : List Lrc.Decl) :
    Lrc.provedRewritesChecked (xs ++ ys) = Lrc.provedRewritesChecked xs ++ Lrc.provedRewritesChecked ys := by
  simp [provedRewritesChecked_eq_map]

/-- Fusion of `Lrc.RecordReads.run` into `Lrc.plStepPreRcMainWith` when stability holds (`[propext, Quot.sound]`). -/
theorem recordReads_fuse_eq (opts : Nat) (internTys : List Nat) (ds : List Lrc.Decl)
    (h : ds.all (fun d => d.ext || Lrc.RecordReads.stableNode 4096 d.body) = true) :
    Lrc.plMapDecl (Lrc.plStepPreRcMainWith opts internTys) (Lrc.RecordReads.run ds) =
      ds.map (fun d => Lrc.plStepPreRcMainWith opts internTys (Lrc.RecordReads.schedule d)) := by
  simp [Lrc.RecordReads.run, h, plMapDecl_eq_map, List.map_map]

/-- Fusion of `Lrc.plStepLastFold` and `Lrc.plStepCondStructuralFuel` (`[propext, Quot.sound]`). -/
theorem lastFoldFuel_fuse_eq (opts : Nat) (ds : List Lrc.Decl) :
    Lrc.plMapDecl Lrc.plStepCondStructuralFuel (Lrc.plMapDecl (Lrc.plStepLastFold opts) ds) =
      ds.map (fun d => Lrc.plStepCondStructuralFuel (Lrc.plStepLastFold opts d)) := by
  simp [plMapDecl_eq_map, List.map_map]

/-- `Lrc.joinOnce` equals `List.map Lrc.declJoinOnce` (`[propext]`). -/
theorem joinOnce_eq_map : ∀ (ds : List Lrc.Decl), Lrc.joinOnce ds = ds.map Lrc.declJoinOnce
  | [] => rfl
  | d :: ds => by simp [Lrc.joinOnce, joinOnce_eq_map ds]

/-- Fusion of `Lrc.joinOnce` into `Lrc.provedRewritesChecked` (`[propext, Quot.sound]`). -/
theorem joinOnce_provedRewrites_fuse_eq (ds : List Lrc.Decl) :
    Lrc.provedRewritesChecked (Lrc.joinOnce ds) = ds.map (fun d => prCheckedDecl (Lrc.declJoinOnce d)) := by
  simp [provedRewritesChecked_eq_map, joinOnce_eq_map, List.map_map]

/-- Append homomorphism of `Lrc.edbElimDecls` (`[propext]`). -/
theorem edbElimDecls_append (s : Lrc.EdbState) :
    ∀ (xs ys : List Lrc.Decl) (i : Nat),
      Lrc.edbElimDecls s i (xs ++ ys) = Lrc.edbElimDecls s i xs ++ Lrc.edbElimDecls s (i + xs.length) ys
  | [], ys, i => by simp [Lrc.edbElimDecls]
  | d :: xs, ys, i => by
    simp [Lrc.edbElimDecls, edbElimDecls_append s xs ys (i + 1), Nat.add_right_comm, Nat.add_assoc]

mutual
/-- Structural predicate: a specialization shape contains at least one `.pap` leaf. -/
def shapeHasPap : Lrc.Specialize.Shape → Bool
  | .pap _ _ => true
  | .ctor _ _ _ _ fields => shapesHavePap fields
  | .opaque => false

def shapesHavePap : List Lrc.Specialize.Shape → Bool
  | [] => false
  | s :: ss => shapeHasPap s || shapesHavePap ss
end

mutual
/-- Every closure-bearing specialization shape contains a `.pap` leaf (`[propext]`). -/
theorem sp_isClosure_has_pap : ∀ sh, (sp% isClosure) sh = true → shapeHasPap sh = true
  | .pap _ _, _ => rfl
  | .ctor _ _ _ _ fields, h => sp_closures_has_pap fields h
  | .opaque, h => Bool.noConfusion h

theorem sp_closures_has_pap : ∀ ss, (sp% closures) ss = true → shapesHavePap ss = true
  | [], h => Bool.noConfusion h
  | s :: ss, h => by
    have h1 : (sp% isClosure) s = true := ((Bool.and_eq_true _ _).mp h).1
    have hs := sp_isClosure_has_pap s h1
    change (shapeHasPap s || shapesHavePap ss) = true
    rw [hs]; rfl
end

/-- Without a `.pap` leaf, `Specialize.absBuilt false` on non-closure/non-built captures returns `.top` (`[]`). -/
theorem sp_absBuilt_no_pap (caps : List (sp% Abs))
    (h : ∀ v ∈ caps, v ≠ (sp% Abs.closure) ∧ v ≠ (sp% Abs.built)) :
    (sp% absBuilt) false caps = (sp% Abs.top) := by
  cases caps with
  | nil => rfl
  | cons v vs =>
    have hv := h v (List.Mem.head vs)
    cases v with
    | top => rfl
    | param => rfl
    | closure => exact absurd rfl hv.1
    | built => exact absurd rfl hv.2

/-- `Lrc.mergeCases` equals `List.map` (`[propext]`). -/
theorem mergeCases_eq_map : ∀ (ds : List Lrc.Decl),
    Lrc.mergeCases ds = ds.map (fun d => if d.ext then d else { d with body := Lrc.mcGo d.body })
  | [] => rfl
  | d :: ds => by simp [Lrc.mergeCases, mergeCases_eq_map ds]

/-- `Lrc.pkRwDecls` equals `List.map` (`[propext]`). -/
theorem pkRwDecls_eq_map (s : Lrc.PkS) : ∀ (ds : List Lrc.Decl),
    Lrc.pkRwDecls s ds = ds.map (fun d => if d.ext then d else { d with body := Lrc.pkRw s [] d.body })
  | [] => rfl
  | d :: ds => by simp [Lrc.pkRwDecls, pkRwDecls_eq_map s ds]

/-- Per-declaration body rewrite of `Lrc.rgNewBodies`. -/
def rgNewBodyOne (c : Lrc.RgCert) (d : Lrc.Decl) : Lrc.Decl :=
  let df : Int := (d.f : Int)
  if d.ext then d
  else if Lrc.isOwnFnI c.cx df then
    if Lrc.ivmHas c.s.ps (Lrc.rgAt df Lrc.rgMark) then
      { d with body := (Lrc.rgBody { c.cx with rw := true } c.groups d false c.s).node }
    else d
  else { d with body := (Lrc.rgBody { c.cx with rw := true } c.groups d true c.s).node }

theorem revRgDecls_eq : ∀ (xs acc : List Lrc.Decl), Lrc.revRgDecls xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | d :: ds, acc => by simp [Lrc.revRgDecls, revRgDecls_eq ds]

theorem revAppendDecls_eq : ∀ (xs tail : List Lrc.Decl), Lrc.revAppendDecls xs tail = xs.reverse ++ tail
  | [], _ => rfl
  | d :: ds, tail => by simp [Lrc.revAppendDecls, revAppendDecls_eq ds]

theorem rgNewBodiesGo_eq (c : Lrc.RgCert) : ∀ (ds acc : List Lrc.Decl),
    Lrc.rgNewBodiesGo c ds acc = acc.reverse ++ ds.map (rgNewBodyOne c)
  | [], acc => by simp [Lrc.rgNewBodiesGo, revRgDecls_eq]
  | d :: ds, acc => by simp [Lrc.rgNewBodiesGo, rgNewBodyOne, rgNewBodiesGo_eq c ds]

/-- `Lrc.rgNewBodies` equals `List.map (rgNewBodyOne c)` (`[propext]`). -/
theorem rgNewBodies_eq_map (c : Lrc.RgCert) (ds : List Lrc.Decl) :
    Lrc.rgNewBodies c ds = ds.map (rgNewBodyOne c) := by
  simpa [Lrc.rgNewBodies] using rgNewBodiesGo_eq c ds []

/-- Per-declaration rewrite of `Lrc.bwApplyDecls`, checking `bwPMFind` before walking the body. -/
def bwApplyDeclFast (paramMap : Lrc.BwMap) (d : Lrc.Decl) : Lrc.Decl :=
  if d.ext then d
  else match Lrc.bwPMFind (Lrc.bwParamKeyDecl d.f) paramMap with
    | some xs => { d with xs := xs, body := Lrc.bwApplyBody d.f paramMap d.body }
    | none => d

/-- `Lrc.bwApplyDecls` equals `List.map (bwApplyDeclFast paramMap)` (`[propext, Quot.sound]`). -/
theorem bwApplyDecls_eq_map (paramMap : Lrc.BwMap) : ∀ (ds : List Lrc.Decl),
    Lrc.bwApplyDecls paramMap ds = ds.map (bwApplyDeclFast paramMap)
  | [] => rfl
  | d :: ds => by
    simp only [Lrc.bwApplyDecls, List.map, bwApplyDeclFast, bwApplyDecls_eq_map paramMap ds]
    by_cases h : d.ext = true
    · simp [h]
    · simp [h]; cases Lrc.bwPMFind (Lrc.bwParamKeyDecl d.f) paramMap <;> rfl

/-- Per-declaration rewrite of `Lrc.sinkProj`. -/
def sinkProjDeclOne (d : Lrc.Decl) : Lrc.Decl :=
  if d.ext || Lrc.declIsClosed d then d
  else Lrc.declNormalizeIds { d with body := Lrc.sinkProjBody (Lrc.sjGo d.body) }

theorem revSpDecls_eq : ∀ (xs acc : List Lrc.Decl), Lrc.revSpDecls xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | d :: ds, acc => by simp [Lrc.revSpDecls, revSpDecls_eq ds]

theorem sinkProjGo_eq : ∀ (ds acc : List Lrc.Decl),
    Lrc.sinkProjGo ds acc = acc.reverse ++ ds.map sinkProjDeclOne
  | [], acc => by simp [Lrc.sinkProjGo, revSpDecls_eq]
  | d :: ds, acc => by simp [Lrc.sinkProjGo, sinkProjDeclOne, sinkProjGo_eq ds]

/-- `Lrc.sinkProj` equals `List.map sinkProjDeclOne` (`[propext]`). -/
theorem sinkProj_eq_map (ds : List Lrc.Decl) : Lrc.sinkProj ds = ds.map sinkProjDeclOne := by
  simpa [Lrc.sinkProj] using sinkProjGo_eq ds []

/-! ## Persistent dedicated-thread pool (`BaseMutex` + `Condvar`) -/

private structure WorkerSlot where
  lock : IO.BaseMutex
  cv : IO.Condvar
  job : IO.Ref (Option (BaseIO Unit × IO.Promise Unit))
  stop : IO.Ref Bool

private partial def threadWorkerLoop (slot : WorkerSlot) : BaseIO Unit := do
  slot.lock.lock
  let mut next : Option (BaseIO Unit × IO.Promise Unit) := none
  let mut stopped := false
  while next.isNone && !stopped do
    match (← slot.job.get) with
    | some pair =>
      slot.job.set none
      next := some pair
    | none =>
      if (← slot.stop.get) then
        stopped := true
      else
        slot.cv.wait slot.lock
  slot.lock.unlock
  match next with
  | none => pure ()
  | some (fn, doneP) =>
    fn
    doneP.resolve ()
    threadWorkerLoop slot

structure ThreadPool where
  w : Nat
  slots : Array WorkerSlot
  tasks : Array (Task Unit)

def ThreadPool.create (w : Nat) : IO ThreadPool := do
  if w ≤ 1 then return { w := 1, slots := #[], tasks := #[] }
  setWorkerStack mainStackBytes
  let mut slots : Array WorkerSlot := Array.mkEmpty (w - 1)
  let mut tasks : Array (Task Unit) := Array.mkEmpty (w - 1)
  for _ in [:w - 1] do
    let lock ← IO.BaseMutex.new
    let cv ← IO.Condvar.new
    let job ← IO.mkRef none
    let stop ← IO.mkRef false
    let slot : WorkerSlot := { lock, cv, job, stop }
    let t ← BaseIO.asTask (threadWorkerLoop slot) Task.Priority.dedicated
    slots := slots.push slot
    tasks := tasks.push t
  return { w, slots, tasks }

def ThreadPool.shutdown (pool : ThreadPool) : BaseIO Unit := do
  for slot in pool.slots do
    slot.lock.lock
    slot.stop.set true
    slot.cv.notifyOne
    slot.lock.unlock
  for t in pool.tasks do
    let _ ← IO.wait t

/-- A counter of its own for each call: never a closed term shared between calls. -/
@[never_extract, noinline] def freshCounter (n : Nat) : BaseIO (IO.Ref Nat) := IO.mkRef (n - n)

unsafe def parMapWithPool {α β : Type} [Inhabited α] [Inhabited β]
    (pool : Option ThreadPool) (w : Nat) (f : α → β) (xs : Array α) : Array β :=
  let n := xs.size
  let effW := min w n
  if effW ≤ 1 then xs.map f
  else unsafeBaseIO do
    let next ← freshCounter n
    match pool with
    | some tp =>
      let numHelpers := min (effW - 1) tp.slots.size
      let mut active : Array (IO.Ref (Array (Nat × β)) × IO.Promise Unit) := Array.mkEmpty numHelpers
      for j in [:numHelpers] do
        let outRef ← IO.mkRef (#[] : Array (Nat × β))
        let doneP ← IO.Promise.new
        let job : BaseIO Unit := do
          let mut done : Array (Nat × β) := #[]
          repeat
            let i ← next.modifyGet fun i => (i, i + 1)
            if h : i < n then done := done.push (i, f xs[i])
            else break
          outRef.set done
        if h : j < tp.slots.size then
          let slot := tp.slots[j]
          slot.lock.lock
          slot.job.set (some (job, doneP))
          slot.cv.notifyOne
          slot.lock.unlock
          active := active.push (outRef, doneP)
      let mut mine : Array (Nat × β) := #[]
      repeat
        let i ← next.modifyGet fun i => (i, i + 1)
        if h : i < n then mine := mine.push (i, f xs[i])
        else break
      let mut out : Array β := mkArray n default
      for (i, b) in mine do out := out.set! i b
      for (outRef, doneP) in active do
        let _ ← IO.wait doneP.result
        let pairs ← outRef.get
        for (i, b) in pairs do out := out.set! i b
      return out
    | none =>
      let worker : BaseIO (Array (Nat × β)) := do
        let mut done := #[]
        repeat
          let i ← next.modifyGet fun i => (i, i + 1)
          if h : i < n then done := done.push (i, f xs[i])
          else break
        return done
      let tasks ← (List.range (effW - 1)).mapM fun _ => BaseIO.asTask worker Task.Priority.dedicated
      let mine ← worker
      let mut out : Array β := mkArray n default
      for (i, b) in mine do out := out.set! i b
      for t in tasks do
        for (i, b) in (← IO.wait t) do out := out.set! i b
      return out

unsafe def parMapImpl {α β : Type} [Inhabited α] [Inhabited β] (w : Nat) (f : α → β) (xs : Array α) : Array β :=
  parMapWithPool none w f xs

/-- Parallel `Lrc.callScc`: computes per-declaration filtered callee lists on `ThreadPool`, then folds `mapPut`
    and runs Tarjan SCC in exact single-core index order. -/
unsafe def parCallScc (pool : Option ThreadPool) (w : Nat) (decls : List Lrc.Decl) : Lrc.CallScc :=
  if w ≤ 1 || decls.length < 256 then Lrc.callScc decls
  else Id.run do
    let arr := decls.toArray
    let n := arr.size
    let edgesArr : Array (Option (List Int)) := parMapWithPool pool w (fun d =>
      if d.ext || Lrc.declIsClosed d then none
      else some ((Lrc.cgCallees d.body []).filter (fun c => c < Int.ofNat n))) arr
    let mut adj := map0 0
    for i in [:n] do
      if let some es := edgesArr[i]! then
        adj := Lrc.mapPut adj (Int.ofNat arr[i]!.f) 1 0 0 es
    let groups :=
      if n < 4294967294 then (Lrc.tjfFrom adj 0 n Lrc.tjfInit).groups
      else (Lrc.tjFrom adj 0 n { disc := Lrc.imEmpty, low := Lrc.imEmpty, on := Lrc.imEmpty, stk := [], clk := 0, groups := [] }).groups
    return Lrc.sccMark adj groups { adj := adj, groups := groups.reverse, recs := Lrc.vsEmpty, comps := map0 0, compOf := Lrc.it0, nextComp := 0 }

/-- `f` on every element of `xs`, on `w` threads; the results in the order of `xs`. -/
@[implemented_by parMapImpl]
def parMap {α β : Type} [Inhabited α] [Inhabited β] (w : Nat) (f : α → β) (xs : Array α) : Array β := xs.map f

/-- `xs` in consecutive runs of `c` elements (the last one shorter), each with the position of its first element. -/
def runsOf {α : Type} (c : Nat) (xs : List α) : Array (Nat × List α) := Id.run do
  let c := max c 1
  let mut out := #[]
  let mut cur := #[]
  let mut start := 0
  let mut i := 0
  for x in xs do
    cur := cur.push x
    i := i + 1
    if cur.size == c then
      out := out.push (start, cur.toList)
      cur := #[]
      start := i
  if cur.size > 0 then out := out.push (start, cur.toList)
  return out

/-- How elements are cut for the persistent thread pool. -/
structure Par where
  w : Nat
  perWorker : Nat := 8
  minRound : Nat := 64
  pool : Option ThreadPool := none

def Par.cut {α : Type} (par : Par) (xs : List α) : Array (Nat × List α) :=
  let k := max 1 (par.w * par.perWorker)
  runsOf ((xs.length + k - 1) / k) xs

unsafe def Par.onRuns {α β : Type} [Inhabited β] (par : Par) (f : List α → β) (xs : List α) : Array β :=
  let runRes := parMapWithPool par.pool par.w (fun (_, run) => f run) (par.cut xs)
  runRes

unsafe def Par.mapList {α β : Type} (par : Par) (f : α → β) (xs : List α) : List β :=
  if par.w ≤ 1 then xs.map f
  else (par.onRuns (fun run => run.map f) xs).foldr (· ++ ·) []

unsafe def kaMaps (par : Par) (clk : Clock) : Lrc.KnownApply.Maps where
  decl := fun f ds => timed clk "ka.decls" List.length fun _ => par.mapList f ds
  info := fun f ds => timed clk "ka.summaries" List.length fun _ => par.mapList f ds
  step := fun f ds => timed clk "ka.rewrites" List.length fun _ =>
    if par.w ≤ 1 || ds.length < par.minRound then ds.map f
    else
      let stepRuns := par.onRuns (fun run => run.map f) ds
      stepRuns.foldr (· ++ ·) []

private def emitDeclQuickSize (cap : Nat) (d : Lrc.Decl) : Nat :=
  if d.ext || d.body.op == Lrc.opUnreachable then 1
  else Id.run do
    let mut cnt := 0
    let mut stk : Array Lrc.N := #[d.body]
    while stk.size > 0 && cnt < cap do
      let n := stk[stk.size - 1]!
      stk := stk.pop
      cnt := cnt + 1
      for k in n.kids do stk := stk.push k
    return cnt

/-- Adaptive run cutting for `emitPackedDecls`: isolates every large declaration into its own 1-decl run
    while grouping small/unreachable declarations into runs of up to 64, preserving canonical order. -/
private def emitCutAdaptive (ds : List Lrc.Decl) : Array (Nat × List Lrc.Decl) := Id.run do
  let mut runs : Array (Nat × List Lrc.Decl) := #[]
  let mut cur : Array Lrc.Decl := #[]
  let mut curW : Nat := 0
  for d in ds do
    let w := emitDeclQuickSize 128 d
    if w ≥ 128 then
      if cur.size > 0 then
        runs := runs.push (curW, cur.toList)
        cur := #[]
        curW := 0
      runs := runs.push (emitDeclQuickSize 8192 d, [d])
    else
      cur := cur.push d
      curW := curW + w
      if cur.size ≥ 64 || curW ≥ 128 then
        runs := runs.push (curW, cur.toList)
        cur := #[]
        curW := 0
  if cur.size > 0 then
    runs := runs.push (curW, cur.toList)
  return runs

/-- LPT-dispatched parallel emission over `ThreadPool`, scattering results back into canonical run order. -/
unsafe def emitOnRuns (par : Par) (f : List Lrc.Decl → EmitP) (ds : List Lrc.Decl) : Array EmitP :=
  let runs := emitCutAdaptive ds
  let n := runs.size
  if n == 0 then #[]
  else
    let indexed : Array (Nat × Nat × List Lrc.Decl) := Id.run do
      let mut out := Array.mkEmpty n
      for i in [:n] do
        let (w, r) := runs[i]!
        out := out.push (i, w, r)
      return out.qsort fun a b =>
        if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1 < b.1
    let results := parMapWithPool par.pool par.w (fun (_, _, r) => f r) indexed
    Id.run do
      let mut out : Array EmitP := mkArray n default
      for k in [:n] do
        let (origIdx, _, _) := indexed[k]!
        out := out.set! origIdx results[k]!
      return out

unsafe def emitRuns (par : Par) (f : List Lrc.Decl → EmitP) (ds : List Lrc.Decl) : EmitP :=
  if par.w ≤ 1 then emitEach f ds [] []
  else
    let res := emitOnRuns par f ds
    match res.find? (fun r => !r.ok) with
    | some bad => { ok := false, fn := bad.fn, publics := [], internals := [] }
    | none => { ok := true, fn := 0, publics := res.foldr (fun r acc => r.publics ++ acc) [],
                internals := res.foldr (fun r acc => r.internals ++ acc) [] }

unsafe def maps (par : Par) (clk : Clock) : EmitMaps where
  ka := kaMaps par clk
  emit := fun f ds => timed clk "emit" (fun e => e.publics.length + e.internals.length) fun _ =>
    emitRuns { par with perWorker := 32 } f ds

/-! ## Compact O(N) postorder binary wire codec (`Wire`) -/

namespace Wire

def bytesEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [:a.size] do
    if a.get! i != b.get! i then return false
  return true

@[inline] def zigzag (i : Int) : Nat :=
  if i ≥ 0 then 2 * i.toNat else 2 * (-i - 1).toNat + 1

@[inline] def unzigzag (n : Nat) : Int :=
  if n % 2 == 0 then Int.ofNat (n / 2) else -Int.ofNat (n / 2) - 1

@[inline] def putU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  let b1 := buf.push (v % 256).toUInt8
  let b2 := b1.push ((v / 256) % 256).toUInt8
  let b3 := b2.push ((v / 65536) % 256).toUInt8
  b3.push ((v / 16777216) % 256).toUInt8

@[inline] def getU32LE (b : ByteArray) (pos : Nat) : Except String (Nat × Nat) :=
  if pos + 4 ≤ b.size then
    let v := (b.get! pos).toNat
      + (b.get! (pos + 1)).toNat * 256
      + (b.get! (pos + 2)).toNat * 65536
      + (b.get! (pos + 3)).toNat * 16777216
    .ok (v, pos + 4)
  else
    .error "w11_wire:eof_u32"

@[inline] def putNat (buf : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then buf.push n.toUInt8
  else Id.run do
    let mut b := buf
    let mut v := n
    while v ≥ 128 do
      b := b.push ((v % 128) + 128).toUInt8
      v := v / 128
    return b.push v.toUInt8

@[inline] def putInt (buf : ByteArray) (i : Int) : ByteArray :=
  putNat buf (zigzag i)

@[inline] def getNatFast (b : ByteArray) (pos : Nat) : Nat × Nat :=
  if pos ≥ b.size then (0, b.size + 1)
  else
    let b0 := (b.get! pos).toNat
    if b0 < 128 then (b0, pos + 1)
    else Id.run do
      let mut p := pos
      let mut acc : Nat := 0
      let mut shift : Nat := 1
      while p < b.size do
        let byte := (b.get! p).toNat
        p := p + 1
        acc := acc + (byte % 128) * shift
        if byte < 128 then return (acc, p)
        shift := shift * 128
      return (0, b.size + 1)

@[inline] def getIntFast (b : ByteArray) (pos : Nat) : Int × Nat :=
  let (n, p) := getNatFast b pos
  (unzigzag n, p)

def getNat (b : ByteArray) (pos : Nat) : Except String (Nat × Nat) :=
  let (v, p) := getNatFast b pos
  if p ≤ b.size then .ok (v, p) else .error "w11_wire:eof_nat"

def getInt (b : ByteArray) (pos : Nat) : Except String (Int × Nat) := do
  let (n, p) ← getNat b pos
  return (unzigzag n, p)

def putString (buf : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (putNat buf bytes.size) ++ bytes

def getStringFast (b : ByteArray) (pos : Nat) : Option (String × Nat) :=
  let (len, p) := getNatFast b pos
  if p + len > b.size then none
  else
    match String.fromUTF8? (b.extract p (p + len)) with
    | some s => some (s, p + len)
    | none => none

def putIntList (buf : ByteArray) (xs : List Int) : ByteArray :=
  xs.foldl putInt (putNat buf xs.length)

def getIntListFast (b : ByteArray) (pos : Nat) : List Int × Nat := Id.run do
  let (len, p0) := getNatFast b pos
  if p0 > b.size then return ([], b.size + 1)
  let mut p := p0
  let mut acc : Array Int := Array.mkEmpty len
  for _ in [:len] do
    let (v, p1) := getIntFast b p
    if p1 > b.size then return ([], b.size + 1)
    acc := acc.push v
    p := p1
  return (acc.toList, p)

def putNatList (buf : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl putNat (putNat buf xs.length)

def getNatList (b : ByteArray) (pos : Nat) : Except String (List Nat × Nat) := do
  let (len, p0) ← getNat b pos
  let mut p := p0
  let mut acc : Array Nat := Array.mkEmpty len
  for _ in [:len] do
    let (v, p1) ← getNat b p
    acc := acc.push v
    p := p1
  return (acc.toList, p)

/-- Iterative right-to-left-kids postorder encoding of `Lrc.N` with `op + 1` and `0` end-sentinel.
    Right-to-left kid emission keeps decoder stack size ≤ 3 on arbitrarily deep `opVDecl` spines. -/
def putN (buf0 : ByteArray) (root : Lrc.N) : ByteArray := Id.run do
  let mut buf := buf0
  let mut stk : Array (Lrc.N × Bool) := #[(root, false)]
  while stk.size > 0 do
    let (n, ready) := stk[stk.size - 1]!
    stk := stk.pop
    if !ready then
      match n.kids with
      | [] =>
        let flags : Nat :=
          (if n.a != 0 then 1 else 0)
          + (if n.b != 0 then 2 else 0)
          + (if n.c != 0 then 4 else 0)
          + (if n.d != 0 then 8 else 0)
          + (if !n.ys.isEmpty then 16 else 0)
          + (if !n.s.isEmpty then 32 else 0)
        buf := (putNat buf (n.op + 1)).push flags.toUInt8
        if n.a != 0 then buf := putInt buf n.a
        if n.b != 0 then buf := putInt buf n.b
        if n.c != 0 then buf := putInt buf n.c
        if n.d != 0 then buf := putInt buf n.d
        if !n.ys.isEmpty then buf := putIntList buf n.ys
        if !n.s.isEmpty then buf := putString buf n.s
      | [k0] =>
        stk := (stk.push (n, true)).push (k0, false)
      | [k0, k1] =>
        stk := ((stk.push (n, true)).push (k0, false)).push (k1, false)
      | ks =>
        stk := stk.push (n, true)
        for k in ks do
          stk := stk.push (k, false)
    else
      let klen := n.kids.length
      let kbits : Nat := if klen < 3 then klen else 3
      let flags : Nat :=
        (if n.a != 0 then 1 else 0)
        + (if n.b != 0 then 2 else 0)
        + (if n.c != 0 then 4 else 0)
        + (if n.d != 0 then 8 else 0)
        + (if !n.ys.isEmpty then 16 else 0)
        + (if !n.s.isEmpty then 32 else 0)
        + kbits * 64
      buf := (putNat buf (n.op + 1)).push flags.toUInt8
      if n.a != 0 then buf := putInt buf n.a
      if n.b != 0 then buf := putInt buf n.b
      if n.c != 0 then buf := putInt buf n.c
      if n.d != 0 then buf := putInt buf n.d
      if !n.ys.isEmpty then buf := putIntList buf n.ys
      if !n.s.isEmpty then buf := putString buf n.s
      if kbits == 3 then buf := putNat buf klen
  return buf.push 0

/-- Iterative `Id.run` postorder decoder for `Lrc.N`: O(N) time, O(1) stack on `opVDecl` spines. -/
def getNFast (b : ByteArray) (pos0 : Nat) : Option (Lrc.N × Nat) := Id.run do
  let mut p := pos0
  let mut stk : Array Lrc.N := Array.mkEmpty 32
  while p < b.size do
    let (op1, p1) := getNatFast b p
    if p1 > b.size then return none
    if op1 == 0 then
      if stk.size == 1 then return some (stk[0]!, p1) else return none
    if p1 ≥ b.size then return none
    let op := op1 - 1
    let flags := (b.get! p1).toNat
    p := p1 + 1
    let mut a : Int := 0
    let mut bv : Int := 0
    let mut c : Int := 0
    let mut d : Int := 0
    let mut ys : List Int := []
    let mut s : String := ""
    if flags % 2 == 1 then
      let (v, p') := getIntFast b p
      if p' > b.size then return none
      a := v
      p := p'
    if (flags / 2) % 2 == 1 then
      let (v, p') := getIntFast b p
      if p' > b.size then return none
      bv := v
      p := p'
    if (flags / 4) % 2 == 1 then
      let (v, p') := getIntFast b p
      if p' > b.size then return none
      c := v
      p := p'
    if (flags / 8) % 2 == 1 then
      let (v, p') := getIntFast b p
      if p' > b.size then return none
      d := v
      p := p'
    if (flags / 16) % 2 == 1 then
      let (v, p') := getIntListFast b p
      if p' > b.size then return none
      ys := v
      p := p'
    if (flags / 32) % 2 == 1 then
      match getStringFast b p with
      | some (sv, p') => s := sv; p := p'
      | none => return none
    let kbits := flags / 64
    let mut klen := kbits
    if kbits == 3 then
      let (k, p') := getNatFast b p
      if p' > b.size then return none
      klen := k
      p := p'
    if stk.size < klen then return none
    if klen == 0 then
      stk := stk.push { op, a, b := bv, c, d, ys, s, kids := [] }
    else if klen == 1 then
      let k0 := stk[stk.size - 1]!
      stk := (stk.pop).push { op, a, b := bv, c, d, ys, s, kids := [k0] }
    else if klen == 2 then
      let k0 := stk[stk.size - 1]!
      let stk1 := stk.pop
      let k1 := stk1[stk1.size - 1]!
      stk := (stk1.pop).push { op, a, b := bv, c, d, ys, s, kids := [k0, k1] }
    else
      let mut arr : Array Lrc.N := Array.mkEmpty klen
      for _ in [:klen] do
        arr := arr.push stk[stk.size - 1]!
        stk := stk.pop
      stk := stk.push { op, a, b := bv, c, d, ys, s, kids := arr.toList }
  return none

def putParam (buf : ByteArray) (p : Lrc.Param) : ByteArray :=
  let b1 := putNat buf p.x
  let b2 := b1.push (if p.borrow then 1 else 0)
  putInt b2 p.ty

def getParamFast (b : ByteArray) (pos : Nat) : Option (Lrc.Param × Nat) :=
  let (x, p1) := getNatFast b pos
  if p1 ≥ b.size then none
  else
    let borrow := (b.get! p1) != 0
    let (ty, p2) := getIntFast b (p1 + 1)
    if p2 > b.size then none else some ({ x, borrow, ty }, p2)

def putDecl (buf : ByteArray) (d : Lrc.Decl) : ByteArray := Id.run do
  let mut b := putNat buf d.f
  let flags : Nat :=
    (if d.ext then 1 else 0)
    + (if d.fuelFree then 2 else 0)
    + (if d.cloSlot.isSome then 4 else 0)
  b := b.push flags.toUInt8
  if let some cs := d.cloSlot then b := putNat b cs
  b := putNat b d.xs.length
  for p in d.xs do b := putParam b p
  b := putIntList b d.rets
  return putN b d.body

def getDeclFast (b : ByteArray) (pos : Nat) : Option (Lrc.Decl × Nat) := Id.run do
  let (f, p1) := getNatFast b pos
  if p1 ≥ b.size then return none
  let flags := (b.get! p1).toNat
  let ext := flags % 2 == 1
  let fuelFree := (flags / 2) % 2 == 1
  let hasClo := (flags / 4) % 2 == 1
  let mut p := p1 + 1
  let mut cloSlot : Option Nat := none
  if hasClo then
    let (cs, p') := getNatFast b p
    if p' > b.size then return none
    cloSlot := some cs
    p := p'
  let (nxs, p2) := getNatFast b p
  if p2 > b.size then return none
  p := p2
  let mut xs : Array Lrc.Param := Array.mkEmpty nxs
  for _ in [:nxs] do
    match getParamFast b p with
    | some (pr, p') => xs := xs.push pr; p := p'
    | none => return none
  let (rets, p3) := getIntListFast b p
  if p3 > b.size then return none
  match getNFast b p3 with
  | some (body, p4) => return some ({ f, xs := xs.toList, rets, body, ext, cloSlot, fuelFree }, p4)
  | none => return none

def encodeDecls (ds : List Lrc.Decl) : ByteArray := Id.run do
  let mut b := putNat (ByteArray.mkEmpty (ds.length * 64 + 8)) ds.length
  for d in ds do
    b := putDecl b d
  return b

def decodeDeclsArr (b : ByteArray) (pos0 : Nat := 0) : Except String (Array Lrc.Decl × Nat) :=
  let res : Option (Array Lrc.Decl × Nat) := Id.run do
    let (len, p0) := getNatFast b pos0
    if p0 > b.size then return none
    let mut p := p0
    let mut out : Array Lrc.Decl := Array.mkEmpty len
    for _ in [:len] do
      match getDeclFast b p with
      | some (d, p') => out := out.push d; p := p'
      | none => return none
    return some (out, p)
  match res with
  | some r => .ok r
  | none => .error "w11_wire:decode_decls"

def decodeDecls (b : ByteArray) (pos0 : Nat := 0) : Except String (List Lrc.Decl × Nat) := do
  let (arr, p) ← decodeDeclsArr b pos0
  return (arr.toList, p)

def encodeLNodes (rootId : Nat) (nodes : Array (input% LNode)) : ByteArray := Id.run do
  let mut b := putNat (putNat (ByteArray.mkEmpty (nodes.size * 6 + 12)) rootId) nodes.size
  for nd in nodes do
    match nd with
    | (input% LNode.bvar) i => b := putNat (b.push 0) i
    | (input% LNode.box) => b := b.push 1
    | (input% LNode.lit) k => b := putNat (b.push 2) k
    | (input% LNode.ctor) r => b := putNat (b.push 3) r
    | (input% LNode.rigid) r => b := putNat (b.push 4) r
    | (input% LNode.glob) g => b := putNat (b.push 5) g
    | (input% LNode.app) f a => b := putNat (putNat (b.push 6) f) a
    | (input% LNode.lam) body => b := putNat (b.push 7) body
    | (input% LNode.letE) v body => b := putNat (putNat (b.push 8) v) body
  return b

def decodeLNodes (b : ByteArray) (pos0 : Nat := 0) : Except String (Nat × Array (input% LNode)) :=
  let res : Option (Nat × Array (input% LNode)) := Id.run do
    let (rootId, p0) := getNatFast b pos0
    if p0 > b.size then return none
    let (len, p1) := getNatFast b p0
    if p1 > b.size then return none
    let mut p := p1
    let mut out : Array (input% LNode) := Array.mkEmpty len
    for _ in [:len] do
      if p ≥ b.size then return none
      let tag := (b.get! p).toNat
      p := p + 1
      match tag with
      | 0 =>
        let (i, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.bvar) i)
        p := p'
      | 1 => out := out.push (input% LNode.box)
      | 2 =>
        let (k, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.lit) k)
        p := p'
      | 3 =>
        let (r, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.ctor) r)
        p := p'
      | 4 =>
        let (r, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.rigid) r)
        p := p'
      | 5 =>
        let (g, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.glob) g)
        p := p'
      | 6 =>
        let (f, p') := getNatFast b p
        if p' > b.size then return none
        let (a, p'') := getNatFast b p'
        if p'' > b.size then return none
        out := out.push ((input% LNode.app) f a)
        p := p''
      | 7 =>
        let (body, p') := getNatFast b p
        if p' > b.size then return none
        out := out.push ((input% LNode.lam) body)
        p := p'
      | 8 =>
        let (v, p') := getNatFast b p
        if p' > b.size then return none
        let (body, p'') := getNatFast b p'
        if p'' > b.size then return none
        out := out.push ((input% LNode.letE) v body)
        p := p''
      | _ => return none
    return some (rootId, out)
  match res with
  | some r => .ok r
  | none => .error "w11_wire:decode_lnodes"

def readExact (s : IO.FS.Stream) (n : Nat) (allowEofAtStart : Bool := false) : IO (Option ByteArray) := do
  if n == 0 then return some ByteArray.empty
  let mut out := ByteArray.mkEmpty n
  while out.size < n do
    let rem := n - out.size
    let want : USize := (min rem 65536).toUSize
    let chunk ← s.read want
    if chunk.size == 0 then
      if allowEofAtStart && out.size == 0 then return none
      else throw (IO.userError s!"w11_wire:short_eof got={out.size} want={n}")
    out := out ++ chunk
  return some out

def writeFrame (s : IO.FS.Stream) (tag : UInt8) (payload : ByteArray) : IO Unit := do
  let hdr := putU32LE ((ByteArray.mkEmpty 5).push tag) payload.size
  s.write hdr
  if payload.size > 0 then s.write payload
  s.flush

def readFrame (s : IO.FS.Stream) : IO (Option (UInt8 × ByteArray)) := do
  let some hdr ← readExact s 5 true | return none
  let tag := hdr.get! 0
  let (len, _) ← IO.ofExcept (getU32LE hdr 1)
  let some payload ← readExact s len false | throw (IO.userError "w11_wire:eof_payload")
  return some (tag, payload)

end Wire

/-! ## Fast O(|xs| + |ys|) free-variable union and O(1) `FastRen` closure conversion -/

private def fastUnionL (xs ys : List Nat) : List Nat :=
  if xs.isEmpty then ys
  else if ys.isEmpty then xs
  else if xs.length + ys.length < 16 then Rsx.Lower.unionL xs ys
  else Id.run do
    let mut seen : Std.HashSet Nat := {}
    for x in xs do seen := seen.insert x
    let mut extra : Array Nat := #[]
    for y in ys do
      if !seen.contains y then
        seen := seen.insert y
        extra := extra.push y
    if extra.isEmpty then return xs
    else return xs ++ extra.toList

private def fastComputeFreeVars0 (ar : (input% LArena)) : PArray (List Nat) := Id.run do
  let nodes := (input% LArena.nodes) ar
  let sz := nodes.size
  let mut fvs : Array (List Nat) := Array.mkEmpty sz
  for id in [:sz] do
    let cur : List Nat :=
      if (input% LArena.looseOf) ar id == 0 then []
      else match nodes.get? id with
        | some ((input% LNode.bvar) i) => [i]
        | some ((input% LNode.app) f a) =>
            fastUnionL ((fvs.get? f).getD []) ((fvs.get? a).getD [])
        | some ((input% LNode.lam) b) =>
            (input% shiftDown1) ((fvs.get? b).getD [])
        | some ((input% LNode.letE) v b) =>
            fastUnionL ((fvs.get? v).getD []) ((input% shiftDown1) ((fvs.get? b).getD []))
        | _ => []
    fvs := fvs.push cur
  return ⟨fvs⟩

private def fastConvArenaGo (ar : (input% LArena)) (fvs0 : PArray (List Nat)) :
    Nat → FastRen → Nat → (input% ConvState) → Nat × (input% ConvState)
  | 0, _, _, st => (input% ConvState.mkD) st (input% DNode.box)
  | fuel + 1, ρ, lid, st =>
      match ((input% LArena.nodes) ar).get? lid with
      | some ((input% LNode.lam) b) =>
          match ((input% ConvState.lamMemo) st).find? lid with
          | some (label, fs) => (input% ConvState.mkD) st ((input% DNode.clo) label (fs.map ρ.apply))
          | none =>
              let fs := (fvs0.get? lid).getD []
              let (dBody, st1) := fastConvArenaGo ar fvs0 fuel (FastRen.ofCaps fs) b st
              let ck := (input% DCodeKey.mk) fs.length dBody
              let (label, st2) := match ((input% ConvState.codeDedup) st1).find? ck with
                | some existing => (existing, st1)
                | none =>
                    let code := (input% ConvState.code) st1
                    let lbl := code.size
                    (lbl, (input% ConvState.mk) ((input% ConvState.nodes) st1) ((input% ConvState.intern) st1)
                      (code.push ck) (((input% ConvState.codeDedup) st1).insert ck lbl)
                      ((input% ConvState.lamMemo) st1) ((input% ConvState.convMemo) st1)
                      ((input% ConvState.bodyAudit) st1))
              let st3 := (input% ConvState.mk) ((input% ConvState.nodes) st2) ((input% ConvState.intern) st2)
                ((input% ConvState.code) st2) ((input% ConvState.codeDedup) st2)
                (((input% ConvState.lamMemo) st2).insert lid (label, fs))
                ((input% ConvState.convMemo) st2) ((input% ConvState.bodyAudit) st2)
              (input% ConvState.mkD) st3 ((input% DNode.clo) label (fs.map ρ.apply))
      | some nd =>
          let lr := (input% LArena.looseOf) ar lid
          let useMemo := lr ≤ 16
          let key := (input% ConvKey.mk) lid (if useMemo then (List.range lr).map ρ.apply else [])
          match if useMemo then ((input% ConvState.convMemo) st).find? key else none with
          | some hit => (hit, st)
          | none =>
              let (did, st1) := match nd with
                | (input% LNode.bvar) i => (input% ConvState.mkD) st ((input% DNode.var) (ρ.apply i))
                | (input% LNode.box) => (input% ConvState.mkD) st (input% DNode.box)
                | (input% LNode.lit) k => (input% ConvState.mkD) st ((input% DNode.lit) k)
                | (input% LNode.ctor) r => (input% ConvState.mkD) st ((input% DNode.ctor) r)
                | (input% LNode.rigid) r => (input% ConvState.mkD) st ((input% DNode.rigid) r)
                | (input% LNode.glob) g => (input% ConvState.mkD) st ((input% DNode.glob) g)
                | (input% LNode.app) f a =>
                    let (df, s1) := fastConvArenaGo ar fvs0 fuel ρ f st
                    let (da, s2) := fastConvArenaGo ar fvs0 fuel ρ a s1
                    (input% ConvState.mkD) s2 ((input% DNode.apply) df da)
                | (input% LNode.letE) v b =>
                    let (dv, s1) := fastConvArenaGo ar fvs0 fuel ρ v st
                    let (db, s2) := fastConvArenaGo ar fvs0 fuel ρ.lift b s1
                    (input% ConvState.mkD) s2 ((input% DNode.letE) dv db)
                | (input% LNode.lam) _ => (input% ConvState.mkD) st (input% DNode.box)
              let st2 := if useMemo then
                  (input% ConvState.mk) ((input% ConvState.nodes) st1) ((input% ConvState.intern) st1)
                    ((input% ConvState.code) st1) ((input% ConvState.codeDedup) st1)
                    ((input% ConvState.lamMemo) st1) (((input% ConvState.convMemo) st1).insert key did)
                    ((input% ConvState.bodyAudit) st1)
                else st1
              (did, st2)
      | none => (input% ConvState.mkD) st (input% DNode.box)

/-! ## Persistent OS subprocess worker pool (`ProcPool`) -/

private abbrev WorkerChild := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }

structure ProcPool where
  workers : Array WorkerChild

def ProcPool.spawn (w : Nat) (bundlePath bindingsPath : String) (fuel : Nat) (allowProc : Bool) : IO ProcPool := do
  let app ← IO.appPath
  let mut workers : Array WorkerChild := Array.mkEmpty w
  try
    for _ in [:w] do
      let ch ← IO.Process.spawn {
        cmd := app.toString
        args := #["--w11-worker", bundlePath, bindingsPath, toString fuel, if allowProc then "1" else "0"]
        stdin := .piped
        stdout := .piped
        stderr := .inherit
        setsid := true
      }
      workers := workers.push ch
    return { workers }
  catch e =>
    for ch in workers do
      try ch.kill catch _ => pure ()
      try let _ ← ch.wait catch _ => pure ()
    throw e

def ProcPool.shutdown (pool : ProcPool) : IO Unit := do
  for ch in pool.workers do
    try Wire.writeFrame (IO.FS.Stream.ofHandle ch.stdin) 0 ByteArray.empty catch _ => pure ()
  for ch in pool.workers do
    try ch.kill catch _ => pure ()
    try let _ ← ch.wait catch _ => pure ()

def ProcPool.runChunks (pool : ProcPool) (tag : UInt8) (reqPayloads : Array ByteArray) :
    IO (Array ByteArray) := do
  let n := reqPayloads.size
  if n == 0 then return #[]
  let nextIdx ← IO.mkRef (0 : Nat)
  let activeWorkers := pool.workers.extract 0 (min pool.workers.size n)
  let runOne (ch : WorkerChild) : IO (Array (Nat × ByteArray)) := do
    let sIn := IO.FS.Stream.ofHandle ch.stdin
    let sOut := IO.FS.Stream.ofHandle ch.stdout
    let mut done : Array (Nat × ByteArray) := #[]
    repeat
      let i ← nextIdx.modifyGet fun k => (k, k + 1)
      if h : i < n then
        Wire.writeFrame sIn tag reqPayloads[i]
        let some (status, resp) ← Wire.readFrame sOut
          | throw (IO.userError s!"w11_par:worker_eof tag={tag} chunk={i}")
        unless status == 0 do
          let msg := (String.fromUTF8? resp).getD s!"status={status}"
          throw (IO.userError s!"w11_par:worker_err tag={tag} chunk={i}: {msg}")
        done := done.push (i, resp)
      else
        break
    return done
  let tasks ← activeWorkers.mapM fun ch => IO.asTask (prio := .dedicated) (runOne ch)
  let mut out : Array ByteArray := mkArray n ByteArray.empty
  for t in tasks do
    let pairs ← match (← IO.wait t) with
      | .ok v => pure v
      | .error e => throw e
    for (i, b) in pairs do
      out := out.set! i b
  return out

/-- Direct per-worker release of frontend state so every worker drops `WorkerFeState` deterministically. -/
def ProcPool.freeFeState (pool : ProcPool) : IO Unit := do
  let tasks ← pool.workers.mapM fun ch => IO.asTask (prio := .dedicated) do
    let sIn := IO.FS.Stream.ofHandle ch.stdin
    let sOut := IO.FS.Stream.ofHandle ch.stdout
    Wire.writeFrame sIn 3 ByteArray.empty
    let some (status, resp) ← Wire.readFrame sOut
      | throw (IO.userError "w11_par:worker_eof free_fe")
    unless status == 0 do
      let msg := (String.fromUTF8? resp).getD s!"status={status}"
      throw (IO.userError s!"w11_par:worker_err free_fe: {msg}")
  for t in tasks do
    match (← IO.wait t) with
    | .ok () => pure ()
    | .error e => throw e

/-- Stateless LPT declaration map over `ProcPool`: sorts declarations descending by bounded quick-size,
    packs monster declarations (`≥ 2048` nodes) into 1-decl chunks and medium/small ones up to 2048 weight
    or 128 count, executes on workers' `m_rc = 1` heaps, and decodes fresh `m_rc = 1` declarations in order. -/
def ProcPool.mapDeclChunks (pool : ProcPool) (tag : UInt8) (hdr : ByteArray) (ds : List Lrc.Decl) :
    IO (List Lrc.Decl) := do
  let arr0 := ds.toArray
  let n := arr0.size
  if n == 0 then return []
  let mut items : Array (Nat × Nat × Lrc.Decl) := Array.mkEmpty n
  for i in [:n] do
    let d := arr0[i]!
    items := items.push (i, emitDeclQuickSize 2048 d, d)
  let sorted := items.qsort fun a b =>
    if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1 < b.1
  let mut reqPayloads : Array ByteArray := #[]
  let mut flatIdxs : Array Nat := Array.mkEmpty n
  let mut curDecls : Array Lrc.Decl := #[]
  let mut curWeight := 0
  for (origIdx, w, d) in sorted do
    flatIdxs := flatIdxs.push origIdx
    curDecls := curDecls.push d
    curWeight := curWeight + w
    if curWeight >= 2048 || curDecls.size >= 128 then
      reqPayloads := reqPayloads.push (hdr ++ Wire.encodeDecls curDecls.toList)
      curDecls := #[]
      curWeight := 0
  if curDecls.size > 0 then
    reqPayloads := reqPayloads.push (hdr ++ Wire.encodeDecls curDecls.toList)
  let resps ← pool.runChunks tag reqPayloads
  let mut flatOut : Array Lrc.Decl := Array.mkEmpty n
  for resp in resps do
    let (partArr, _) ← IO.ofExcept (Wire.decodeDeclsArr resp 0)
    for d' in partArr do
      flatOut := flatOut.push d'
  unless flatOut.size == n do
    throw (IO.userError s!"w11_par:chunk_count_mismatch got={flatOut.size} want={n}")
  let mut outArr := arr0
  for k in [:n] do
    let origIdx := flatIdxs[k]!
    let dstDeclIdx := origIdx
    outArr := outArr.set! dstDeclIdx flatOut[k]!
  return outArr.toList

def packedOfByteArray (b : ByteArray) : PackedBytes := Id.run do
  let n := b.size
  let full := n / 8
  let mut chunks : Array Nat := Array.mkEmpty (full + 1)
  let mut i := 0
  for _ in [:full] do
    let b0 := (b.get! i).toNat
    let b1 := (b.get! (i + 1)).toNat
    let b2 := (b.get! (i + 2)).toNat
    let b3 := (b.get! (i + 3)).toNat
    let b4 := (b.get! (i + 4)).toNat
    let b5 := (b.get! (i + 5)).toNat
    let b6 := (b.get! (i + 6)).toNat
    let b7 := (b.get! (i + 7)).toNat
    let p0 : UInt64 := UInt64.ofNat (b0 + b1 * 256 + b2 * 65536)
    let p1 : UInt64 := UInt64.ofNat (b3 + b4 * 256 + b5 * 65536)
    let p2 : UInt64 := UInt64.ofNat (b6 + b7 * 256)
    chunks := chunks.push (p0 + p1 * 16777216 + p2 * 281474976710656).toNat
    i := i + 8
  if i < n then
    let mut remBytes : List UInt8 := []
    for j in [i:n] do
      remBytes := b.get! j :: remBytes
    let tail := PackedBytes.ofBytes remBytes.reverse
    for c in tail.chunks do
      chunks := chunks.push c
  return { byteLen := n, chunks := chunks.toList }

def natPArrayOfByteArray (b : ByteArray) : PArray Nat := Id.run do
  let n := b.size
  let mut arr : Array Nat := Array.mkEmpty n
  for i in [:n] do
    arr := arr.push (b.get! i).toNat
  return ⟨arr⟩

def byteArrayOfPacked (pb : PackedBytes) : ByteArray := Id.run do
  let mut out := ByteArray.mkEmpty pb.byteLen
  let mut rem := pb.byteLen
  for w in pb.chunks do
    if rem == 0 then break
    let mut u : UInt64 := UInt64.ofNat w
    let take := min 8 rem
    for _ in [:take] do
      out := out.push (u &&& 255).toUInt8
      u := u / 256
    rem := rem - take
  return out

/-! ## Worker subprocess implementation (`--w11-worker`) -/

private structure WorkerFeState where
  r2 : R2Env
  env : Rsx.ResolvedEnv
  globalFn : Nat → Option Nat
  caseIndex : BucketMap Nat CasesRule
  bodies0 : PArray (Nat × Rsx.Expr Nat)
  refOfSlot : Array (Option Nat)
  etaCache : Array (Option (Nat × Rsx.Expr Nat))
  fuel : Nat

private def loadWorkerFe (bundlePath bindingsPath : String) (fuel : Nat) (allowProc : Bool) : IO WorkerFeState := do
  let b1 ← IO.FS.readBinFile bundlePath
  let b2 ← IO.FS.readBinFile bindingsPath
  let rsxArr := natPArrayOfByteArray b1
  let bindingsArr := natPArrayOfByteArray b2
  let lib := W11.natLibrary
  let select := w11NativeSelection lib
  let (count, kernelArr, seenNames, binary) ← IO.ofExcept ((input% readNativeKernel) rsxArr true)
  let (bst, procRefs) ← IO.ofExcept <|
    if allowProc then
      (input% readNativeProcBindings) bindingsArr count kernelArr seenNames
    else do
      pure (← (input% readNativeBindings) bindingsArr count kernelArr seenNames, [])
  if ((input% BindingsState.roots) bst).isEmpty then throw (IO.userError "[bindings_no_roots]")
  let env : Rsx.ResolvedEnv := ⟨fun r =>
    if r < count then (kernelArr.get? r).map Prod.snd
    else ((input% BindingsState.extMembers) bst).find? r⟩
  let casesRules := extractCasesRules env ((input% BindingsState.caseRecRefs) bst)
  unless casesRules.length == ((input% BindingsState.caseRecRefs) bst).length do
    throw (IO.userError "[binding_cases_extract]")
  let resolve := fun name => seenNames.find? name
  let procNativeRefs := procRefs.filterMap fun (op, ref) =>
    if (input% ProcOperation.isHandle) op || (input% ProcOperation.isProcess) op then some ref else none
  let nativeResolve := if procNativeRefs.isEmpty then resolve
    else fun name => (resolve name).filter fun ref => !procNativeRefs.contains ref
  let mut native := select nativeResolve
  -- (as in `lowerFrontendPar`: the native references decide the numbers of the globals, and the parent names a global by its number)
  if procRefs.isEmpty then
    native := native.forRoots env
      { lit := ((input% BindingsState.litOpt) bst), casesRules, extern := ((input% BindingsState.externOpt) bst) }
      ((input% BindingsState.roots) bst).toList
  for (op, ref) in procRefs.reverse do
    if (((input% BindingsState.globalOfRef) bst).find? ref).isSome ||
        ((input% BindingsState.inlineRefs) bst).contains ref || native.refs.contains ref then
      throw (IO.userError "[binding_proc_conflict]")
    let nameOf := fun r => ((kernelArr.get? r).bind Prod.fst).map RsxIdentity.name
    let rc ← IO.ofExcept ((input% procResultCtor) op env resolve nameOf ref)
    native := (input% withProcBinding) native op ref rc env resolve nameOf
  let r2 : R2Env := {
    lit := ((input% BindingsState.litOpt) bst),
    casesRules := casesRules,
    inlineRefs := ((input% BindingsState.inlineRefs) bst),
    extern := ((input% BindingsState.externOpt) bst),
    nativeRefs := native.refs }
  let (globals, bodies0) := (input% extendRawGlobals) r2 env count kernelArr binary bst
  let mut refOfSlot : Array (Option Nat) := mkArray bodies0.size none
  for bucket in globals.buckets do
    for (r, i) in bucket do
      if i < refOfSlot.size then
        refOfSlot := refOfSlot.set! i (some r)
  return {
    r2, env,
    globalFn := fun r => globals.find? r,
    caseIndex := (input% indexCases) r2,
    bodies0, refOfSlot,
    etaCache := mkArray bodies0.size none,
    fuel
  }

private def workerEtaSlot (fe : WorkerFeState) (slot : Nat) : WorkerFeState × Option (Nat × Rsx.Expr Nat) :=
  match (fe.etaCache.get? slot).join with
  | some pair => (fe, some pair)
  | none =>
    match fe.bodies0.get? slot with
    | none => (fe, none)
    | some (lv, rawBody) =>
      let pair := match (fe.refOfSlot.get? slot).join with
        | some r =>
          match fe.env.members r with
          | some m => (lv, (input% etaTerm) fe.env 65536 [] (some m.mtype) ((input% etaBody) fe.env m.mtype rawBody))
          | none => (lv, rawBody)
        | none => (lv, rawBody)
      ({ fe with etaCache := fe.etaCache.set! slot (some pair) }, some pair)

private def workerEraseGlobal (fe : WorkerFeState) (slot : Nat) : WorkerFeState × ByteArray :=
  let targetSlot := slot
  let (fe1, pairOpt) := workerEtaSlot fe targetSlot
  match pairOpt with
  | none => (fe1, ByteArray.mk #[0])
  | some (gArity, gBody) =>
    let memo0 : (input% EraseMemo) := {}
    let ar0 := (input% LArena.mk) {} {} {} {} {} none
    match (input% eraseR2Arena) fe1.r2 fe1.env fe1.globalFn fe1.caseIndex gArity fe1.fuel [] gBody memo0 ar0 with
    | (none, _, _) => (fe1, ByteArray.mk #[2])
    | (some res, _, ar1) =>
      let rootId := (input% EraseCached.nodeId) res
      let nodes := ((input% LArena.nodes) ar1).data
      let encoded := Wire.encodeLNodes rootId nodes
      (fe1, (ByteArray.mk #[1]) ++ encoded)

unsafe def workerMain (args : List String) : IO Unit := do
  let [bundlePath, bindingsPath, fuelStr, allowProcStr] := args
    | throw (IO.userError "w11_worker:bad_args")
  let some fuel := fuelStr.toNat? | throw (IO.userError "w11_worker:bad_fuel")
  let allowProc := allowProcStr == "1"
  let hin ← IO.getStdin
  let hout ← IO.getStdout
  let mut feInitOpt : Option (Except IO.Error WorkerFeState) :=
    some (← try .ok <$> loadWorkerFe bundlePath bindingsPath fuel allowProc catch e => pure (.error e))
  let mut feOpt : Option WorkerFeState := none
  let ensureFe (cur : Option WorkerFeState) (init : Option (Except IO.Error WorkerFeState)) :
      IO (WorkerFeState × Option (Except IO.Error WorkerFeState)) := do
    match cur with
    | some st => return (st, none)
    | none =>
      match init with
      | some (.ok st) => return (st, none)
      | some (.error e) => throw e
      | none => return (← loadWorkerFe bundlePath bindingsPath fuel allowProc, none)
  repeat
    let some (tag, payload) ← Wire.readFrame hin | break
    if tag == 0 then break
    try
      match tag.toNat with
      | 1 => -- EtaCheckRange (lo, hi)
        let (fe0, init') ← ensureFe feOpt feInitOpt
        feInitOpt := init'
        let mut fe := fe0
        let (lo, p1) ← IO.ofExcept (Wire.getNat payload 0)
        let (hi, _) ← IO.ofExcept (Wire.getNat payload p1)
        let mut allClosed := true
        for slot in [lo:hi] do
          let (fe', pairOpt) := workerEtaSlot fe slot
          fe := fe'
          if let some (_, body) := pairOpt then
            if !(input% canonicalExecExprClosedAt) 0 body then
              allClosed := false
        feOpt := some fe
        Wire.writeFrame hout 0 (ByteArray.mk #[if allClosed then 1 else 0])
      | 2 => -- EraseGlobal (slot)
        let (fe, init') ← ensureFe feOpt feInitOpt
        feInitOpt := init'
        let (slot, _) ← IO.ofExcept (Wire.getNat payload 0)
        let (fe', resp) := workerEraseGlobal fe slot
        feOpt := some fe'
        Wire.writeFrame hout 0 resp
      | 3 => -- FreeFeState
        feOpt := none
        feInitOpt := none
        Wire.writeFrame hout 0 ByteArray.empty
      | 5 => -- ProvedRewrites (fuseJoin : u8, decls)
        if payload.size == 0 then throw (IO.userError "w11_worker:empty_tag5")
        let fuseJoin := (payload.get! 0).toNat
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload 1)
        let out := if fuseJoin == 1 then ds.map (fun d => prCheckedDecl (Lrc.declJoinOnce d))
          else Lrc.provedRewritesChecked ds
        Wire.writeFrame hout 0 (Wire.encodeDecls out)
      | 6 => -- PreRcGuard (opts, nImg, decls)
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 0)
        let (nImg, p2) ← IO.ofExcept (Wire.getNat payload p1)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p2)
        Wire.writeFrame hout 0 (Wire.encodeDecls (Lrc.plMapDecl (Lrc.plStepPreRcGuard opts nImg) ds))
      | 7 => -- PreRcMain (doRR : u8, opts, internTys, decls)
        if payload.size == 0 then throw (IO.userError "w11_worker:empty_tag7")
        let doRR := (payload.get! 0).toNat
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 1)
        let (internTys, p2) ← IO.ofExcept (Wire.getNatList payload p1)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p2)
        let out := if doRR == 1 then
            ds.map (fun d => Lrc.plStepPreRcMainWith opts internTys (Lrc.RecordReads.schedule d))
          else Lrc.plMapDecl (Lrc.plStepPreRcMainWith opts internTys) ds
        Wire.writeFrame hout 0 (Wire.encodeDecls out)
      | 8 => -- PostRcPerceus (opts, internTys, decls)
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 0)
        let (internTys, p2) ← IO.ofExcept (Wire.getNatList payload p1)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p2)
        Wire.writeFrame hout 0 (Wire.encodeDecls (Lrc.plMapDecl (Lrc.plStepPostRc opts internTys) ds))
      | 9 => -- PostInlineFold (opts, nImg, decls)
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 0)
        let (nImg, p2) ← IO.ofExcept (Wire.getNat payload p1)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p2)
        Wire.writeFrame hout 0 (Wire.encodeDecls (Lrc.plMapDecl (Lrc.plStepPostInlineFold opts nImg) ds))
      | 10 => -- PostInlineMem (opts, decls)
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 0)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p1)
        Wire.writeFrame hout 0 (Wire.encodeDecls (Lrc.plMapDecl (Lrc.plStepPostInlineMem opts) ds))
      | 11 => -- LastFoldFuel (doLastFold : u8, opts, decls)
        if payload.size == 0 then throw (IO.userError "w11_worker:empty_tag11")
        let doLastFold := (payload.get! 0).toNat
        let (opts, p1) ← IO.ofExcept (Wire.getNat payload 1)
        let (ds, _) ← IO.ofExcept (Wire.decodeDecls payload p1)
        let out := if doLastFold == 1 then
            ds.map (fun d => Lrc.plStepCondStructuralFuel (Lrc.plStepLastFold opts d))
          else Lrc.plMapDecl Lrc.plStepCondStructuralFuel ds
        Wire.writeFrame hout 0 (Wire.encodeDecls out)
      | _ =>
        throw (IO.userError s!"w11_worker:unknown_tag:{tag}")
    catch e =>
      Wire.writeFrame hout 1 e.toString.toUTF8

/-! ## Parallel frontend (`etaRows` + dynamic work-stealing `eraseR2Arena` + `FastRen` `convArenaGo`) -/

private structure EraseQueue where
  exact : List Nat := []
  spec : List Nat := []
  dispatched : Array Bool
  promises : Array (Option (IO.Promise (Except String (Nat × Array (input% LNode)))))
  done : Bool := false

private def replayLocalArena (coordAr : (input% LArena)) (localRoot : Nat)
    (localNodes : Array (input% LNode)) : Nat × (input% LArena) := Id.run do
  let mut ar := coordAr
  let mut idMap : Array Nat := Array.mkEmpty localNodes.size
  for nd in localNodes do
    let remapped := match nd with
      | (input% LNode.app) f a => (input% LNode.app) (idMap.getD f f) (idMap.getD a a)
      | (input% LNode.lam) b => (input% LNode.lam) (idMap.getD b b)
      | (input% LNode.letE) v b => (input% LNode.letE) (idMap.getD v v) (idMap.getD b b)
      | other => other
    let (cid, ar') := (input% LArena.internNode) ar remapped
    ar := ar'
    idMap := idMap.push cid
  return (idMap.getD localRoot 0, ar)

private def syntacticCalleesOf (globalFn : Nat → Option Nat) (bodies0 : PArray (Nat × Rsx.Expr Nat)) :
    Array (List Nat) := Id.run do
  let n := bodies0.size
  let mut out : Array (List Nat) := Array.mkEmpty n
  for i in [:n] do
    match bodies0.get? i with
    | none => out := out.push []
    | some (_, e) =>
      let rawRefs := (input% canonicalExecExprRefsAcc) e []
      let mut seen : Std.HashSet Nat := {}
      let mut gs : List Nat := []
      for r in rawRefs do
        if let some g := globalFn r then
          if !seen.contains g then
            seen := seen.insert g
            gs := g :: gs
      out := out.push gs.reverse
  return out

private def exprQuickSize (cap : Nat) (e : Rsx.Expr Nat) : Nat := Id.run do
  let mut cnt := 0
  let mut stk : Array (Rsx.Expr Nat) := #[e]
  while stk.size > 0 && cnt < cap do
    let some cur := stk.back? | break
    stk := stk.pop
    cnt := cnt + 1
    match cur with
    | .app f x => stk := (stk.push f).push x
    | .lam a b => stk := (stk.push a).push b
    | .pi a b => stk := (stk.push a).push b
    | .letE t v b => stk := ((stk.push t).push v).push b
    | _ => pure ()
  return cnt

private def parReachGlobals (pool : ProcPool) (globalFn : Nat → Option Nat)
    (bodies0 : PArray (Nat × Rsx.Expr Nat)) (initialPending : List Nat) (arena0 : (input% LArena)) :
    IO (BucketMap Nat Nat × List Nat × (input% LArena)) := do
  let n := bodies0.size
  let synCallees := syntacticCalleesOf globalFn bodies0
  let qLock ← IO.BaseMutex.new
  let qRef ← IO.mkRef ({
    exact := initialPending,
    spec := [],
    dispatched := mkArray n false,
    promises := mkArray n none,
    done := false
  } : EraseQueue)
  let qCv ← IO.Condvar.new
  let withLock {α : Type} (act : IO α) : IO α := do
    qLock.lock
    try act finally qLock.unlock

  -- Pre-populate full syntactic BFS frontier sorted largest-first so all FE workers saturate at t=0.
  withLock do
    let q ← qRef.get
    let mut visited : Array Bool := mkArray n false
    let mut bfsQ : Array Nat := Array.mkEmpty n
    for g in initialPending do
      if g < n && !visited[g]! then
        visited := visited.set! g true
        bfsQ := bfsQ.push g
    let mut head := 0
    while head < bfsQ.size do
      let g := bfsQ[head]!
      head := head + 1
      for c in synCallees.getD g [] do
        if c < n && !visited[c]! then
          visited := visited.set! c true
          bfsQ := bfsQ.push c
    let mut sized : Array (Nat × Nat × Nat) := Array.mkEmpty bfsQ.size
    for pos in [:bfsQ.size] do
      let g := bfsQ[pos]!
      let sz := match bodies0.get? g with
        | some (_, e) => exprQuickSize 2048 e
        | none => 1
      sized := sized.push (pos, sz, g)
    let sorted := sized.qsort fun a b =>
      if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1 < b.1
    let mut specRev : List Nat := []
    for (_, _, g) in sorted do
      specRev := g :: specRev
    qRef.set { q with spec := specRev.reverse }

  let ensurePromise (g : Nat) : IO (IO.Promise (Except String (Nat × Array (input% LNode)))) := do
    if g ≥ n then throw (IO.userError s!"[erase_global_missing] {g}")
    withLock do
      let q ← qRef.get
      match (q.promises.get? g).join with
      | some p => return p
      | none =>
        let p ← IO.Promise.new
        let promises := q.promises.set! g (some p)
        let exact := if q.dispatched.getD g false then q.exact else g :: q.exact
        qRef.set { q with promises, exact }
        qCv.notifyOne
        return p

  let enqueueSpec (gs : List Nat) : IO Unit := do
    withLock do
      let q ← qRef.get
      let mut exact := q.exact
      let mut spec := q.spec
      for g in gs do
        if g < n && !q.dispatched.getD g false then
          exact := exact ++ [g]
          for c in synCallees.getD g [] do
            if c < n && !q.dispatched.getD c false then
              spec := c :: spec
      qRef.set { q with exact, spec }
      qCv.notifyAll

  let popWork : IO (Option (Nat × IO.Promise (Except String (Nat × Array (input% LNode))))) := do
    withLock do
      repeat
        let q ← qRef.get
        let mut exact := q.exact
        let mut spec := q.spec
        let mut dispatched := q.dispatched
        let mut promises := q.promises
        let mut chosen : Option Nat := none
        while chosen.isNone do
          match exact with
          | [] => break
          | g :: rest =>
            exact := rest
            if g < n && !dispatched.getD g false then
              chosen := some g
        while chosen.isNone do
          match spec with
          | [] => break
          | g :: rest =>
            spec := rest
            if g < n && !dispatched.getD g false then
              chosen := some g
        match chosen with
        | some g =>
          dispatched := dispatched.set! g true
          let p ← match (promises.get? g).join with
            | some p => pure p
            | none => do
              let p ← IO.Promise.new
              promises := promises.set! g (some p)
              pure p
          qRef.set { q with exact, spec, dispatched, promises }
          return some (g, p)
        | none =>
          if q.done then
            qRef.set { q with exact := [], spec := [] }
            return none
          qRef.set { q with exact := [], spec := [] }
          qCv.wait qLock
      return none

  let workerDriver (ch : WorkerChild) : IO Unit := do
    let sIn := IO.FS.Stream.ofHandle ch.stdin
    let sOut := IO.FS.Stream.ofHandle ch.stdout
    repeat
      let some (g, p) ← popWork | break
      try
        Wire.writeFrame sIn 2 (Wire.putNat ByteArray.empty g)
        let some (status, resp) ← Wire.readFrame sOut
          | throw (IO.userError s!"w11_par:worker_eof erase g={g}")
        unless status == 0 do
          let msg := (String.fromUTF8? resp).getD s!"status={status}"
          p.resolve (.error s!"w11_par:worker_err erase g={g}: {msg}")
          continue
        if resp.size == 0 then
          p.resolve (.error s!"w11_par:empty_erase g={g}")
        else
          let kind := (resp.get! 0).toNat
          if kind == 0 then
            p.resolve (.error s!"[erase_global_missing] {g}")
          else if kind == 2 then
            p.resolve (.error s!"[erase_global_fuel] {g}")
          else if kind == 1 then
            p.resolve (Wire.decodeLNodes resp 1)
          else
            p.resolve (.error s!"w11_par:bad_erase_kind:{kind}")
      catch e =>
        p.resolve (.error e.toString)

  let driverTasks ← pool.workers.mapM fun ch => IO.asTask (prio := .dedicated) (workerDriver ch)

  let res ← try
      let mut pending := initialPending
      let mut doneMap : BucketMap Nat Nat := {}
      let mut orderRev : List Nat := []
      let mut coordAr := arena0
      let mut budget := n * (n + 2) + 16
      while !pending.isEmpty do
        if budget == 0 then throw (IO.userError "[erase_global_budget]")
        budget := budget - 1
        let g :: rest := pending | break
        if (doneMap.find? g).isSome then
          pending := rest
        else
          let p ← ensurePromise g
          let (localRoot, localNodes) ← IO.ofExcept (← IO.wait p.result)
          let (coordRoot, ar1) := replayLocalArena coordAr localRoot localNodes
          coordAr := ar1
          let done1 := doneMap.insert g coordRoot
          let found := (input% collectGlobRefsArena) coordAr [coordRoot] []
          let mut newlyQueued : List Nat := []
          let mut nextPending := rest
          for g' in found do
            if (done1.find? g').isNone then
              let prevLen := nextPending.length
              nextPending := (input% addUniqNat) nextPending g'
              if nextPending.length > prevLen then
                newlyQueued := g' :: newlyQueued
          if !newlyQueued.isEmpty then
            enqueueSpec newlyQueued.reverse
          doneMap := done1
          orderRev := g :: orderRev
          pending := nextPending
      pure (doneMap, orderRev.reverse, coordAr)
    finally
      withLock do
        let q ← qRef.get
        qRef.set { q with done := true }
        qCv.notifyAll
      for t in driverTasks do
        let _ ← IO.wait t
  return res

private def parEtaAndValidate (pool : ProcPool) (nGlobals : Nat) : IO Unit := do
  if nGlobals == 0 then return ()
  let w := max 1 pool.workers.size
  let step := (nGlobals + w - 1) / w
  let mut reqs : Array ByteArray := #[]
  let mut lo := 0
  while lo < nGlobals do
    let hi := min nGlobals (lo + step)
    reqs := reqs.push (Wire.putNat (Wire.putNat ByteArray.empty lo) hi)
    lo := hi
  let resps ← pool.runChunks 1 reqs
  for resp in resps do
    if resp.size == 0 || (resp.get! 0).toNat != 1 then
      throw (IO.userError "[canonical_exec_raw_open]")

private structure LoweredFrontend where
  program : Rsx.LowerLrc.Program
  arities : List Nat
  layout : Rsx.LowerLrc.Layout
  resolve : RsxName → Option Nat
  nameOf : Nat → Option RsxName
  facts : Rsx.LowerLrc.CaseFacts

private def lowerFrontendPar (poolOpt : Option ProcPool) (_shutdownPool : IO Unit) (clk : Clock) (eraseFuel : Nat)
    (rsxRaw bindingsRaw : ByteArray) (allowProc : Bool) (mapAdmissionErr : Bool)
    (extraAbiRefs : R2Env → Rsx.ResolvedEnv → (RsxName → Option Nat) → (Nat → Option RsxName) →
      PArray (Nat × Nat) → Except String (List Nat × Option (Nat × List String × Bool × ProcResultFamily))) :
    IO (LoweredFrontend × Option (Nat × List String × Bool × ProcResultFamily)) := do
  let lib := W11.natLibrary
  let select := w11NativeSelection lib
  let wrapAdm {α : Type} (r : Except String α) : Except String α :=
    if mapAdmissionErr then r.mapError canonicalExecInputError else r
  let (count, kernelArr, seenNames, binary) ← timedIO clk "fe.read_kernel" (fun r => r.1) do
    IO.ofExcept (← W11Par.nowPure fun _ => wrapAdm ((input% readNativeKernel) (natPArrayOfByteArray rsxRaw) true))
  let (bst, env, resolve, nameOf, native, r2) ← timedIO clk "fe.read_bindings"
      (fun r => ((input% BindingsState.rawGlobals) r.1).size) do
    IO.ofExcept (← W11Par.nowPure fun _ => wrapAdm (do
      let bindArr := natPArrayOfByteArray bindingsRaw
      let (bst, procRefs) ← if allowProc then
          (input% readNativeProcBindings) bindArr count kernelArr seenNames
        else do
          pure (← (input% readNativeBindings) bindArr count kernelArr seenNames, [])
      if ((input% BindingsState.roots) bst).isEmpty then throw "[bindings_no_roots]"
      let env : Rsx.ResolvedEnv := ⟨fun r =>
        if r < count then (kernelArr.get? r).map Prod.snd
        else ((input% BindingsState.extMembers) bst).find? r⟩
      let casesRules := extractCasesRules env ((input% BindingsState.caseRecRefs) bst)
      unless casesRules.length == ((input% BindingsState.caseRecRefs) bst).length do throw "[binding_cases_extract]"
      let resolve := fun name => seenNames.find? name
      let nameOf := fun r => ((kernelArr.get? r).bind Prod.fst).map RsxIdentity.name
      let procNativeRefs := procRefs.filterMap fun (op, ref) =>
        if (input% ProcOperation.isHandle) op || (input% ProcOperation.isProcess) op then some ref else none
      let nativeResolve := if procNativeRefs.isEmpty then resolve
        else fun name => (resolve name).filter fun ref => !procNativeRefs.contains ref
      let mut native := select nativeResolve
      if procRefs.isEmpty then
        native := native.forRoots env
          { lit := ((input% BindingsState.litOpt) bst), casesRules, extern := ((input% BindingsState.externOpt) bst) }
          ((input% BindingsState.roots) bst).toList
      for (op, ref) in procRefs.reverse do
        if (((input% BindingsState.globalOfRef) bst).find? ref).isSome ||
            ((input% BindingsState.inlineRefs) bst).contains ref || native.refs.contains ref then
          throw "[binding_proc_conflict]"
        native := (input% withProcBinding) native op ref
          (← (input% procResultCtor) op env resolve nameOf ref) env resolve nameOf
      let r2 : R2Env := {
        lit := ((input% BindingsState.litOpt) bst),
        casesRules := casesRules,
        inlineRefs := ((input% BindingsState.inlineRefs) bst),
        extern := ((input% BindingsState.externOpt) bst),
        nativeRefs := native.refs }
      pure (bst, env, resolve, nameOf, native, r2)))
  let (globals, bodies0) ← timedIO clk "fe.extend_globals" (fun r => r.2.size) do
    W11Par.nowPure fun _ => (input% extendRawGlobals) r2 env count kernelArr binary bst
  let globalFn := fun r => globals.find? r
  let roots := (input% BindingsState.roots) bst
  let (bodiesSeqOpt) ← timedIO clk "fe.eta_validate" (fun _ => bodies0.size) do
    match poolOpt with
    | some pool =>
      let etaTask ← IO.asTask (prio := .dedicated) (parEtaAndValidate pool bodies0.size)
      let refOrderRes := wrapAdm ((input% validateCanonicalExecReferenceOrderOf) binary kernelArr
        (fun r => ((input% BindingsState.globalOfRef) bst).find? r))
      match (← IO.wait etaTask) with
      | .ok () => pure ()
      | .error e =>
        if mapAdmissionErr then throw (IO.userError (canonicalExecInputError e.toString))
        else throw e
      IO.ofExcept refOrderRes
      pure none
    | none =>
      let bodies := (input% etaRows) env globals bodies0
      IO.ofExcept (wrapAdm ((input% validateCanonicalExecRawBodies) bodies))
      IO.ofExcept (wrapAdm ((input% validateCanonicalExecReferenceOrderOf) binary kernelArr
        (fun r => ((input% BindingsState.globalOfRef) bst).find? r)))
      pure (some bodies)
  let (abiRefs, argvInfo) ← IO.ofExcept (extraAbiRefs r2 env resolve nameOf roots)
  unless (input% canonicalExecRootsComputable) r2 env globalFn roots do
    throw (IO.userError "[canonical_exec_computable]")
  let (remappedArena, idMap, erasedRoots, denseGlobalIds) ←
      timedIO clk "fe.erase_reach" (fun (_, _, _, d) => d.size) do
    if roots.isEmpty then throw (IO.userError "[bindings_no_roots]")
    let caseIndex := (input% indexCases) r2
    let arena0 := (input% LArena.mk) {} {} {} {} {} none
    let memo0 : (input% EraseMemo) := {}
    let (memo, arena, erasedRoots, rootIdsRev) ← IO.ofExcept <|
      (input% foldRangeE) roots.size (memo0, arena0, ({} : PArray (Nat × Nat)), ([] : List Nat))
        fun idx (memo, arena, erasedRoots, rootIdsRev) => do
          let some (r, inputs) := roots.get? idx | throw "[root_index]"
          if r2.isRigidPrim r then
            let (rid, ar1) := (input% LArena.internNode) arena ((input% LNode.rigid) r)
            pure (memo, ar1, erasedRoots.push (inputs, rid), rid :: rootIdsRev)
          else match globalFn r with
          | some gSlot =>
              let (gid, ar1) := (input% LArena.internNode) arena ((input% LNode.glob) gSlot)
              pure (memo, ar1, erasedRoots.push (inputs, gid), gid :: rootIdsRev)
          | none =>
              let some m := env.members r | throw s!"[root_missing] {r}"
              let some b := m.body | throw s!"[root_body_missing] {r}"
              match (input% eraseR2Arena) r2 env globalFn caseIndex m.arity eraseFuel [] b memo arena with
              | (none, _, _) => throw s!"[erase_root_fuel] {r}"
              | (some res, memo1, ar1) =>
                  let rid := (input% EraseCached.nodeId) res
                  pure (memo1, (input% LArena.noteBody) ar1 r, erasedRoots.push (inputs, rid), rid :: rootIdsRev)
    let initialPending := (input% collectGlobRefsArena) arena rootIdsRev.reverse []
    let (doneGlobals, reachOrder, arena1) ← match poolOpt, bodiesSeqOpt with
      | some pool, _ =>
        let r ← parReachGlobals pool globalFn bodies0 initialPending arena
        -- Release frontend worker state immediately so 0 frontend RAM remains during LRC/pipeline.
        pool.freeFeState
        pure r
      | none, some bodies =>
        let maxBudget := bodies.size * (bodies.size + 2) + 16
        let (dg, ro, _, a1) ← IO.ofExcept <|
          (input% reachGlobalsArenaGo) r2 env globalFn caseIndex eraseFuel bodies maxBudget
            initialPending ({} : BucketMap Nat Nat) [] memo arena
        pure (dg, ro, a1)
      | none, none => throw (IO.userError "w11_par:missing_bodies")
    let reachArr := PArray.ofList reachOrder
    let denseMap := (input% foldRange) reachArr.size ({} : BucketMap Nat Nat) fun idx dm =>
      match reachArr.get? idx with
      | some oldG => dm.insert oldG idx
      | none => dm
    let remap : Nat → Nat := fun oldG => (denseMap.find? oldG).getD oldG
    let (remappedArena, idMap) := (input% remapGlobArena) remap arena1
    let mapId (id : Nat) : Nat := (idMap.get? id).getD id
    IO.ofExcept ((input% checkRootWidths) remappedArena mapId erasedRoots.toList)
    let denseGlobalIds ← IO.ofExcept <| (input% foldRangeE) reachArr.size ({} : PArray Nat) fun idx acc => do
      let some oldG := reachArr.get? idx | throw "[dense_global_idx]"
      let some gId := doneGlobals.find? oldG | throw "[dense_global_missing]"
      pure (acc.push (mapId gId))
    IO.ofExcept ((input% checkClosedWidths) remappedArena denseGlobalIds.toList)
    pure (remappedArena, idMap, erasedRoots, denseGlobalIds)
  let (stFinal, firstDid, restDids) ← timedIO clk "fe.conv_arena"
      (fun r => ((input% ConvState.code) r.1).size) do
    IO.ofExcept (← W11Par.nowPure fun _ => do
      let mapId (id : Nat) : Nat := (idMap.get? id).getD id
      let fvs0 := fastComputeFreeVars0 remappedArena
      let convFuel := ((input% LArena.nodes) remappedArena).size + 1
      let emptyConv := (input% ConvState.mk) {} {} {} {} {} {} none
      let (boxDid, initConv) := (input% ConvState.mkD) emptyConv (input% DNode.box)
      let initCode := (input% foldRange) denseGlobalIds.size ({} : PArray (input% DCodeKey)) fun _ acc =>
        acc.push ((input% DCodeKey.mk) 0 boxDid)
      let st0 := (input% ConvState.mk) ((input% ConvState.nodes) initConv) ((input% ConvState.intern) initConv)
        initCode ((input% ConvState.codeDedup) initConv) ((input% ConvState.lamMemo) initConv)
        ((input% ConvState.convMemo) initConv) ((input% ConvState.bodyAudit) initConv)
      let stAfterGlobals := (input% foldRange) denseGlobalIds.size st0 fun gSlotIdx curSt =>
        match denseGlobalIds.get? gSlotIdx with
        | some gLid =>
            let (gDid, stNext) := fastConvArenaGo remappedArena fvs0 convFuel FastRen.id gLid curSt
            (input% ConvState.mk) ((input% ConvState.nodes) stNext) ((input% ConvState.intern) stNext)
              (((input% ConvState.code) stNext).setD gSlotIdx ((input% DCodeKey.mk) 0 gDid))
              ((input% ConvState.codeDedup) stNext) ((input% ConvState.lamMemo) stNext)
              ((input% ConvState.convMemo) stNext) ((input% ConvState.bodyAudit) stNext)
        | none => curSt
      let (stFinal, dEntriesArr) := (input% foldRange) erasedRoots.size (stAfterGlobals, ({} : PArray Nat))
        fun idx (curSt, dArr) =>
          match erasedRoots.get? idx with
          | some (inputs, rLid) =>
              let (dBody, stNext) := fastConvArenaGo remappedArena fvs0 convFuel FastRen.id (mapId rLid) curSt
              let (applied, stApp) := (List.range inputs).foldl
                (fun (fnDid, s0) i =>
                  let (vDid, s1) := (input% ConvState.mkD) s0 ((input% DNode.var) i)
                  (input% ConvState.mkD) s1 ((input% DNode.apply) fnDid vDid))
                (dBody, stNext)
              (stApp, dArr.push applied)
          | none => (curSt, dArr)
      let firstDid :: restDids := dEntriesArr.toList | throw "[defunc_no_roots]"
      pure (stFinal, firstDid, restDids))
  let (p, layout) ← timedIO clk "fe.lower_entries" (fun r => r.1.decls.length) do
    IO.ofExcept (← W11Par.nowPure fun _ => do
      let (_, inputs) :: moreRoots := roots.toList | throw "rsx_lrc:entry_index"
      unless restDids.length == moreRoots.length do throw "rsx_lrc:entry_count"
      let _ ← (input% validateCanonicalExecComputableNodes) r2 env ((input% ConvState.nodes) stFinal).toList
      let (terms, refs, rigids, globalsCnt) ←
        (input% buildDirectTermsGo) ((input% ConvState.nodes) stFinal).toList #[] [] [] 0
      let get := fun i => match terms[i]? with
        | some t => .ok t
        | none => .error s!"rsx_lrc:dag_index:{i}"
      let natArrayMasks ← (input% checkedNativeMasks) env r2 rigids native
      let nativeLayout ← native.prepare rigids
      let layout ← Rsx.LowerLrc.layoutOf env r2
        (nativeLayout.firstCtors ++ refs.reverse ++ abiRefs ++ nativeLayout.ctors)
        rigids none true nativeLayout.ints
      let fallbackListCtors := match nativeLayout.firstCtors with
        | nilRef :: consRef :: _ =>
            if layout.cases.any (fun (_, rule) =>
              layout.rawRecs.contains (rule.recRef - recTagStride) &&
              (rule.ctors.any fun ctor => ctor.ctorRef == nilRef) &&
              (rule.ctors.any fun ctor => ctor.ctorRef == consRef)) then
              some (nilRef, consRef)
            else none
        | _ => none
      let listCtors := match layout.listCtors with
        | some pair => some pair
        | none => fallbackListCtors
      let layout := { layout with listCtors := listCtors, carrierCases := nativeLayout.carrierCases, words := nativeLayout.words }
      let layout := { layout with natArrayMasks }
      let layout := if native.rootText.isSome then
          { layout with rootText := native.rootText, stringHash := none, textLiterals := nativeLayout.textLiterals }
        else layout
      let oneField := Rsx.LowerLrc.oneFieldFamilies layout
        (nativeLayout.cells.map (nativeLayout.firstCtors ++ abiRefs ++ ·))
      let oneField := oneField ++ nativeLayout.oneField.filter fun s => !oneField.any (·.family == s.family)
      let layout := { layout with oneField, carrierCases := layout.carrierCases ++ oneField.map (·.family) }
      let code ← (input% directCodeRows) terms ((input% ConvState.code) stFinal).toList
      let entries ← (moreRoots.zip restDids).mapM fun ((_, arity), d) => do pure (arity, ← get d)
      let rootTerm ← get firstDid
      let p ← (Rsx.LowerLrc.lowerEntries globalsCnt code inputs rootTerm entries layout (some lib)
        nativeLayout.build true true).mapError ((input% nameRigidError) env nameOf)
      pure (p, layout))
  let facts := scalarFacts resolve nameOf (layout.caseFacts env r2 roots.toList)
  return ({ program := p, arities := roots.toList.map Prod.snd, layout, resolve, nameOf, facts }, argvInfo)

/-! ## Summary-cached `KnownApply`, parallel `ResultArity`, and enhanced `Specialize` on `ThreadPool` -/

private def rawEdgesOf (d : Lrc.Decl) : List Int :=
  if d.ext || d.body.op == Lrc.opUnreachable then []
  else Lrc.cgCallees d.body ((Lrc.lwScan d.body [] 0).cfs.map Int.ofNat)

private def inlineRanksFromEdges (declsArr : Array Lrc.Decl) (edgesArr : Array (List Int)) :
    Std.HashMap Nat Nat :=
  let size := declsArr.size
  let adj := Id.run do
    let mut m := map0 0
    for i in [:size] do
      let d := declsArr[i]!
      if !d.ext then
        let edges := edgesArr[i]!
        m := Lrc.mapPut m (Int.ofNat d.f) 1 0 0 (edges.filter (fun f => f < Int.ofNat size))
    return m
  let s := Lrc.tjfFrom adj 0 size Lrc.tjfInit
  (Lrc.enumL s.groups.reverse).foldl (fun m (rank, group) =>
    group.foldl (fun m f => m.insert f.toNat rank) m) {}

private def reachRawEdgesArr (edgesArr : Array (List Int)) (n : Nat) (roots : List Nat) :
    Array Nat := Id.run do
  let mut seen : Array Nat := mkArray n 0
  let mut stk : Array Nat := Array.mkEmpty roots.length
  for r in roots.reverse do stk := stk.push r
  while stk.size > 0 do
    let f := stk[stk.size - 1]!
    stk := stk.pop
    if f < n && seen[f]! == 0 then
      seen := seen.set! f 1
      for t in edgesArr[f]! do
        stk := stk.push t.toNat
  return seen

private structure KaState where
  decls : List Lrc.Decl
  declsArr : Array Lrc.Decl
  tab : Lrc.DeclTab
  infos : (ka% BodyTable)
  infosArr : Array (ka% BodyInfo)
  rawEdgesArr : Array (List Int)
  ranks : Std.HashMap Nat Nat
  ranksArr : Array Nat

private def declHasPap (st : KaState) (f : Nat) : Bool :=
  !((ka% BodyInfo.paps) (st.infosArr.getD f default)).isEmpty

private unsafe def buildKaState (par : Par) (clk : Clock) (region : Lrc.KnownApply.Region)
    (decls : List Lrc.Decl) : KaState :=
  timed clk "ka.build_state" (fun s => s.declsArr.size) fun _ => Id.run do
    let declsArr := decls.toArray
    let n := declsArr.size
    let pairs := par.mapList (fun d => ((ka% summarize) region d, rawEdgesOf d)) decls
    let mut infos : (ka% BodyTable) := {}
    let mut infosArr : Array (ka% BodyInfo) := Array.mkEmpty n
    let mut rawEdgesArr : Array (List Int) := Array.mkEmpty n
    let mut i := 0
    for (info, edges) in pairs do
      if i < n then
        infos := infos.insert declsArr[i]!.f info
        infosArr := infosArr.push info
        rawEdgesArr := rawEdgesArr.push edges
      i := i + 1
    let ranks := inlineRanksFromEdges declsArr rawEdgesArr
    let ranksArr := (ka% ranksFlat) n ranks
    return { decls, declsArr, tab := Lrc.dtOfList decls, infos, infosArr, rawEdgesArr, ranks, ranksArr }

private unsafe def refreshKaStateAfterRounds (par : Par) (region : Lrc.KnownApply.Region)
    (baseArr : Array Lrc.Decl) (baseInfos : (ka% BodyTable))
    (baseInfosArr : Array (ka% BodyInfo)) (baseEdgesArr : Array (List Int))
    (decls : List Lrc.Decl) : KaState := Id.run do
  let outArr := decls.toArray
  let n := outArr.size
  let baseN := baseArr.size
  let mut infos : (ka% BodyTable) := if n ≥ baseN then baseInfos else {}
  let mut infosArr : Array (ka% BodyInfo) := Array.mkEmpty n
  let mut rawEdgesArr : Array (List Int) := Array.mkEmpty n
  let mut missesRev : List Nat := []
  for i in [:n] do
    let d := outArr[i]!
    if i < baseN && d.f == i && baseArr[i]!.f == i && ptrEq baseArr[i]! d then
      let inf := baseInfosArr[i]!
      infosArr := infosArr.push inf
      rawEdgesArr := rawEdgesArr.push baseEdgesArr[i]!
      if n < baseN then infos := infos.insert i inf
    else
      infosArr := infosArr.push default
      rawEdgesArr := rawEdgesArr.push []
      missesRev := i :: missesRev
  let misses := missesRev.reverse
  let computed := if misses.length ≥ 32 && par.w > 1 then
      par.mapList (fun i =>
        let d := outArr[i]!
        (i, (ka% summarize) region d, rawEdgesOf d)) misses
    else
      misses.map fun i =>
        let d := outArr[i]!
        (i, (ka% summarize) region d, rawEdgesOf d)
  for (i, inf, edges) in computed do
    infosArr := infosArr.set! i inf
    rawEdgesArr := rawEdgesArr.set! i edges
    infos := infos.insert outArr[i]!.f inf
  let ranks := inlineRanksFromEdges outArr rawEdgesArr
  let ranksArr := (ka% ranksFlat) n ranks
  return { decls, declsArr := outArr, tab := Lrc.dtOfList decls, infos, infosArr, rawEdgesArr, ranks, ranksArr }

/-- Pointer-identity incremental `KnownApply.optimizeAfterWith`: reuses `infos`, `infosArr`, `rawEdgesArr`,
    `ranks`, and `ranksArr` from `prev` via `ptrEq` (skipping redundant full-program `lwScan + cgCallees`
    walks and `BodyTable` rebuilds), then delegates the wave fixpoint directly to canonical `KnownApply.rounds`. -/
private unsafe def fastOptimizeAfterWith (par : Par) (clk : Clock)
    (wasRegion region : Lrc.KnownApply.Region) (prev : KaState)
    (after : List Lrc.Decl) (changed : List Nat) : Lrc.KnownApply.Result × KaState :=
  let n := after.length
  if !region.flatRounds || !Lrc.declsDense 0 after || !Lrc.declsDense 0 prev.decls || n == 0 then
    let res := Lrc.KnownApply.optimizeAfterWith wasRegion region prev.decls after changed (kaMaps par clk)
    (res, buildKaState par clk region res.decls)
  else Id.run do
    let context := (ka% ApplyContext.mk) region ((ka% applyArities) region after)
      ((ka% applyRetTys) after) ((ka% extFns) after)
    let cx := context {}
    let mark0 : (ka% Pending) := changed.foldl (fun m f => m.insert f ()) {}
    let afterArr := after.toArray
    let prevN := prev.declsArr.size
    let mut firstArr : Array Lrc.Decl := Array.mkEmpty n
    let mut rawEdgesArr : Array (List Int) := Array.mkEmpty n
    let mut changedMask : Array Bool := Array.mkEmpty n
    let mut dirtyRev : List Nat := []
    for i in [:n] do
      let d0 := afterArr[i]!
      if !mark0.contains i && i < prevN && ptrEq prev.declsArr[i]! d0 then
        firstArr := firstArr.push d0
        rawEdgesArr := rawEdgesArr.push prev.rawEdgesArr[i]!
        changedMask := changedMask.push false
      else
        firstArr := firstArr.push d0
        rawEdgesArr := rawEdgesArr.push []
        changedMask := changedMask.push true
        dirtyRev := i :: dirtyRev
    let dirtyList := dirtyRev.reverse
    let rwPairs := if dirtyList.length ≥ 32 && par.w > 1 then
        par.mapList (fun i =>
          let d0 := afterArr[i]!
          let d1 := if mark0.contains i then (ka% allocDecl) region ((ka% applyDecl) cx d0) else d0
          (i, d1, rawEdgesOf d1)) dirtyList
      else
        dirtyList.map fun i =>
          let d0 := afterArr[i]!
          let d1 := if mark0.contains i then (ka% allocDecl) region ((ka% applyDecl) cx d0) else d0
          (i, d1, rawEdgesOf d1)
    for (i, d1, edges) in rwPairs do
      firstArr := firstArr.set! i d1
      rawEdgesArr := rawEdgesArr.set! i edges
    let mut mark := mark0
    if let some exports := region.roots then
      let mut roots := exports
      for i in [:n] do
        let d := firstArr[i]!
        if d.ext || d.f < region.first then roots := d.f :: roots
      let live := reachRawEdgesArr rawEdgesArr n roots
      for i in [:n] do
        if live[i]! == 0 then
          if firstArr[i]!.body.op != Lrc.opUnreachable then
            mark := mark.insert i ()
            changedMask := changedMask.set! i true
          firstArr := firstArr.set! i { firstArr[i]! with body := Lrc.mkUnreachable }
          rawEdgesArr := rawEdgesArr.set! i []
    let mut infos : (ka% BodyTable) := if n ≥ prevN then prev.infos else {}
    let mut infosArr : Array (ka% BodyInfo) := Array.mkEmpty n
    let mut sumRev : List Nat := []
    for i in [:n] do
      if !changedMask[i]! && i < prevN then
        let cachedInfo := prev.infosArr[i]!
        infosArr := infosArr.push cachedInfo
        if n < prevN then infos := infos.insert i cachedInfo
      else
        infosArr := infosArr.push default
        sumRev := i :: sumRev
    let sumList := sumRev.reverse
    let sumPairs := if sumList.length ≥ 32 && par.w > 1 then
        par.mapList (fun i => (i, (ka% summarize) region firstArr[i]!)) sumList
      else
        sumList.map fun i => (i, (ka% summarize) region firstArr[i]!)
    for (i, inf) in sumPairs do
      infosArr := infosArr.set! i inf
      infos := infos.insert i inf
    let ranks := inlineRanksFromEdges firstArr rawEdgesArr
    let ranksArr := (ka% ranksFlat) n ranks
    let firstList := firstArr.toList
    let cs := (ka% candidatesBy) true region ranks ranksArr firstList infos
    let was := (ka% candidatesBy) true wasRegion prev.ranks prev.ranksArr prev.decls prev.infos
    let dirty := (ka% pending) region firstList infos mark was cs
    if dirty.isEmpty then
      let stOut : KaState := {
        decls := firstList, declsArr := firstArr, tab := Lrc.dtOfList firstList,
        infos, infosArr, rawEdgesArr, ranks, ranksArr
      }
      return ({ decls := firstList, rounds := 1 }, stOut)
    else
      let w0 := (ka% Wave.mk) firstList infos dirty cs true ranksArr none none {} {} {} 1 0 0
      -- what each function takes, read off the program the rounds start from (`optimizeAfterWith`)
      let cx := context (Lrc.KnownApply.holdOf region firstList (some ranks))
      let res := (ka% rounds) (kaMaps par clk) cx ranks w0
      return (res, refreshKaStateAfterRounds par region firstArr infos infosArr rawEdgesArr res.decls)

private unsafe def kaRebuiltCallsCached (par : Par) (clk : Clock) (region : Lrc.KnownApply.Region)
    (r : Lrc.KnownApply.Result) (st : KaState) : Lrc.KnownApply.Result × KaState :=
  let table := Lrc.KnownApply.cellBuildersOf region st.decls
  if table.isEmpty then (r, st)
  else Id.run do
    let flags := par.mapList (fun d => !d.ext && (ka% callsBuilder) table d.body) st.decls
    let mut changedRev : List Nat := []
    let mut i := 0
    for hit in flags do
      if hit && i < st.declsArr.size then changedRev := st.declsArr[i]!.f :: changedRev
      i := i + 1
    let changed := changedRev.reverse
    if changed.isEmpty then return (r, st)
    let regWith := { region with cellBuilders := table }
    let (again, st1) := fastOptimizeAfterWith par clk regWith regWith st st.decls changed
    return ({ again with rounds := r.rounds + again.rounds, visits := r.visits + again.visits,
                         skipped := r.skipped + again.skipped }, st1)

/-- Parallel `ResultArity.runFrom` on `ThreadPool`: parallelizes `returnedGo`, `readsOf` (skipping `siteGo`
    whenever `Reads.head` has no `1`), `parCallScc`, and `sameCalls` (single `callScc` for both fuel checks). -/
private unsafe def raRunFromPar (pool : Option ThreadPool) (w : Nat) (region : Lrc.KnownApply.Region)
    (raCarry : Lrc.ResultArity.Carry) (st0 : KaState) : Lrc.ResultArity.Result :=
  let decls := st0.decls
  let as : Lrc.ResultArity.Result := { decls, caseForms := region.caseForms, carry := raCarry }
  if !region.resultArity || !region.dropDeadCalls || !Lrc.declsDense 0 decls then as
  else
    let applyOpt := match Lrc.dtFind st0.tab region.applyFn with
      | some d => if !d.ext && d.xs.length == 2 then some d else none
      | none => none
    match applyOpt with
    | none => as
    | some apply => Id.run do
      let size := st0.declsArr.size
      let retArr : Array (Option (Bool × List Nat)) := parMapWithPool pool w (fun d =>
        if !(ra% formable) region d || d.f ≥ size then none
        else
          let r := (ra% returnedGo) region (mkArray (Lrc.declMaxIndex d + 1) 0) [d.body] ((ra% Returned.mk) false [])
          some ((ra% Returned.use) r, (ra% Returned.via) r)) st0.declsArr
      let mut marks : Array Nat := mkArray size 0
      let mut callers : Std.HashMap Nat (List Nat) := {}
      let mut start : List Nat := []
      for i in [:size] do
        if let some (use, via) := retArr[i]! then
          let df := st0.declsArr[i]!.f
          if use then
            marks := marks.set! df 1
            start := df :: start
          else
            for g in via do
              callers := callers.insert g (df :: callers.getD g [])
      let useful := (ra% spread) callers marks start
      if !useful.any (· != 0) then return as
      let recs := (parCallScc pool w decls).recs
      let readsArr : Array (Option (ra% Reads)) := parMapWithPool pool w (fun d =>
        if d.ext || d.f < region.first || region.isApplyFn d.f || d.body.op == Lrc.opUnreachable then none
        else
          let r := (ra% readsOf) region d
          if ((ra% Reads.head) r).any (· == 1) then some r else none) st0.declsArr
      let mut st := (ra% FormSt.mk) st0.tab useful recs size raCarry.forms [] 0 size []
      let mut revs : List Lrc.Decl := []
      let mut changed : List Nat := []
      for i in [:size] do
        let d := st0.declsArr[i]!
        match readsArr[i]! with
        | none => revs := d :: revs
        | some r =>
          let prevSites := (ra% FormSt.sites) st
          let (st', body) := (ra% siteGo) region false r {} st d.body []
          if (ra% FormSt.sites) st' == prevSites then
            revs := d :: revs
          else
            st := st'
            revs := { d with body } :: revs
            changed := d.f :: changed
      let (st2, forms) := (ra% formsGo) region apply st []
      let (redone, fresh) := forms.partition (fun d => d.f < size)
      let out := (if redone.isEmpty then revs.reverse
          else revs.reverse.map fun d => (redone.find? (·.f == d.f)).getD d) ++
        fresh.mergeSort (fun l r => l.f <= r.f)
      let stSites := (ra% FormSt.sites) st2
      if stSites == 0 then return as
      let earlier := raCarry.forms.fold (fun (s : Lrc.VSet) _ g => Lrc.vsInsert s g) Lrc.vsEmpty
      let outArr := out.toArray
      let onlyArr := parMapWithPool pool w (fun d =>
        if d.ext then d
        else
          let scs := (ra% sameCalls) [d.body] []
          let b := scs.foldl (fun k f => Lrc.mkVDecl 0 Lrc.tyTObj (Lrc.mkFap f []) k) Lrc.mkUnreachable
          { d with body := b }) outArr
      let recsOut := (parCallScc pool w onlyArr.toList).recs
      let fuelOk := out.all (fun d => d.f < size || !Lrc.vsContains recsOut d.f) &&
        out.all (fun d => !Lrc.vsContains earlier d.f || !Lrc.vsContains recsOut d.f)
      if !fuelOk then return as
      let stForms := (ra% FormSt.forms) st2
      let cases := stForms.fold (fun (s : Lrc.VSet) (f, _) g =>
        if region.isCase f then Lrc.vsInsert s g else s) region.caseForms
      return { decls := out, caseForms := cases, forms := stForms.size, sites := stSites,
               changed := changed ++ forms.map (·.f), carry := { forms := stForms } }

private unsafe def raAgainPar (par : Par) (clk : Clock) (region : Lrc.KnownApply.Region)
    (st : KaState) : Lrc.KnownApply.Region × KaState :=
  let r := raRunFromPar par.pool par.w region (if region.specForms then { forms := region.arityForms } else {}) st
  if r.changed.isEmpty then (region, st)
  else
    let region1 := { region with
      caseForms := r.caseForms,
      arityForms := (if region.specForms then r.carry.forms else region.arityForms) }
    let region1 := region1.holdForms r.changed
    let (_, st1) := fastOptimizeAfterWith par clk region1 region1 st r.decls r.changed
    (region1, st1)

/-- Parallel `Specialize.loopHeads`: computes `refsGo` across live declarations on `ThreadPool` and folds
    `places`, `out`, and Tarjan SCC in exact canonical declaration order. -/
private unsafe def loopHeadsPar (pool : Option ThreadPool) (w : Nat) (region : Lrc.KnownApply.Region)
    (st : KaState) : Std.HashMap Nat Unit := Id.run do
  let baseOf : Std.HashMap Nat Nat := region.arityForms.fold
    (fun (m : Std.HashMap Nat Nat) (key : Nat × Nat) (form : Nat) => m.insert form key.1) {}
  let own := fun (f : Nat) => match baseOf[f]? with
    | some g => (baseOf[g]?).getD g
    | none => f
  let live : Std.HashMap Nat Unit := st.decls.foldl (fun s d =>
    if (sp% included) region d && d.body.op != Lrc.opUnreachable then s.insert d.f () else s) {}
  let refsArr : Array (Option (List Nat)) := parMapWithPool pool w (fun d =>
    if live.contains d.f && !(baseOf.contains d.f && live.contains (own d.f)) then
      some ((sp% refsGo) d.body [])
    else none) st.declsArr
  let mut places : Std.HashMap Nat Nat := {}
  for f in region.roots.getD [] do
    places := places.insert (own f) (places.getD (own f) 0 + 1)
  let mut out : Std.HashMap Nat (List Int) := {}
  for i in [:st.declsArr.size] do
    if let some refs := refsArr[i]! then
      let df := st.declsArr[i]!.f
      let mut edges := out.getD (own df) []
      for f in refs do
        let g := own f
        places := places.insert g (places.getD g 0 + 1)
        if !edges.contains (Int.ofNat g) then edges := Int.ofNat g :: edges
      out := out.insert (own df) edges
  let mut adj := map0 0
  let mut vertices : List Nat := []
  for (f, edges) in out.toList do
    if !edges.isEmpty then
      adj := Lrc.mapPut adj (Int.ofNat f) 1 0 0 edges
      vertices := f :: vertices
  let order := vertices.mergeSort fun a b => a <= b
  let s := order.foldl (fun s v => if Lrc.tjfGet s.disc v == Lrc.tjfNoDisc then Lrc.tjfVisit adj v s else s) Lrc.tjfInit
  let mut heads : Std.HashMap Nat Unit := {}
  for g in s.groups do
    let onCycle := match g with
      | [v] => (Lrc.mapXs adj v).contains v
      | _ => true
    if onCycle then
      for v in g do
        if places.getD v.toNat 0 >= 2 then heads := heads.insert v.toNat ()
  return heads

/-- Parallel `Specialize.wrapSites`: skips declarations without `.pap` (`sp_absBuilt_no_pap`), computes per-decl
    `wrapsIn` on `ThreadPool`, and merges in exact canonical declaration order. -/
private unsafe def specWrapSitesPar (pool : Option ThreadPool) (w : Nat) (st : KaState) :
    Std.HashMap Nat (List Nat) := Id.run do
  let mut cands : Array Lrc.Decl := #[]
  for d in st.declsArr do
    if !d.ext && !d.xs.isEmpty && declHasPap st d.f then
      cands := cands.push d
  if cands.isEmpty then return {}
  let locals : Array (List (Nat × List Nat)) :=
    if cands.size ≥ 8 && w > 1 then
      parMapWithPool pool w (fun d =>
        ((sp% wrapsIn) d.f ((sp% asgOf) d.xs (d.xs.map fun (_ : Lrc.Param) => (sp% Abs.param))) d.body {}).toList) cands
    else
      cands.map fun d =>
        ((sp% wrapsIn) d.f ((sp% asgOf) d.xs (d.xs.map fun (_ : Lrc.Param) => (sp% Abs.param))) d.body {}).toList
  let mut acc : Std.HashMap Nat (List Nat) := {}
  for localList in locals do
    for (callee, placesRev) in localList do
      let mut cur := acc.getD callee []
      for i in placesRev.reverse do
        if !cur.contains i then cur := i :: cur
      acc := acc.insert callee cur
  return acc

/-- Sound read-only pre-filter for top-level `Specialize.walk` (`ren = imEmpty`): returns `false` only when
    every `opFap` in `n` exits `Specialize.onFap` before reading or mutating `S`. -/
private partial def hasGroundCallGo (region : Lrc.KnownApply.Region)
    (grounds : Std.HashMap Nat Lrc.Specialize.Ground) (n : Lrc.N) : Bool :=
  if n.op == Lrc.opVDecl then
    let e := Lrc.vdeclExpr n
    let hit := e.op == Lrc.opFap &&
      !(Lrc.fapSame e && !(region.resultArity && e.d == 0)) &&
      !region.isApplyFn (Lrc.fapFn e) &&
      (Lrc.fapArgs e).any (fun y => y >= 0 && grounds.contains y.toNat)
    hit || hasGroundCallGo region ((sp% note) grounds (Lrc.vdeclVar n) e) (Lrc.bodyOf n)
  else if n.op == Lrc.opJDecl then
    hasGroundCallGo region grounds (Lrc.jdeclBody n) || hasGroundCallGo region grounds (Lrc.bodyOf n)
  else if n.op == Lrc.opCase then
    (Lrc.caseAlts n).any (fun a => hasGroundCallGo region grounds (Lrc.altBody a))
  else if Lrc.isTerminal n then false
  else hasGroundCallGo region grounds (Lrc.bodyOf n)

/-- Proved-fast `Specialize.runFrom`: reuses `kaSt.tab`, computes `ilSize`, `wrapSites`, and sound
    `hasGroundCallGo` pre-filter on `ThreadPool`, and skips `.pap`-free declarations (`sp_isClosure_has_pap`). -/
private unsafe def specRunFromFast (pool : Option ThreadPool) (w : Nat) (region : Lrc.KnownApply.Region)
    (specCarry : Lrc.Specialize.Carry) (kaSt : KaState) : Lrc.Specialize.Result × Lrc.Specialize.Carry :=
  let decls := kaSt.decls
  let sizes := if region.freeCopies then ({} : Std.HashMap Nat Nat)
    else Id.run do
      let szArr := parMapWithPool pool w (fun d => (d.f, Lrc.ilSize d.body)) kaSt.declsArr
      let mut m : Std.HashMap Nat Nat := {}
      for (f, sz) in szArr do m := m.insert f sz
      return m
  let first := (sp% maxFn) decls + 1
  let live := if specCarry.live == 0 then (sp% liveCount) decls else specCarry.live
  let cmap := if specCarry.cacheMap.isEmpty && !specCarry.cache.isEmpty then
      specCarry.cache.foldr (fun (k, f) m => m.insert k f) ({} : Std.HashMap Lrc.Specialize.Key Nat)
    else specCarry.cacheMap
  let wrapped := if region.specComponents then specWrapSitesPar pool w kaSt else {}
  let activeArr : Array Bool := Id.run do
    let n := kaSt.declsArr.size
    let mut candIdxs : Array Nat := #[]
    for i in [:n] do
      let d := kaSt.declsArr[i]!
      if (sp% included) region d && d.body.op != Lrc.opUnreachable && declHasPap kaSt d.f then
        candIdxs := candIdxs.push i
    let mut act : Array Bool := mkArray n false
    if candIdxs.size ≥ 8 && w > 1 then
      let res := parMapWithPool pool w (fun i => (i, hasGroundCallGo region {} kaSt.declsArr[i]!.body)) candIdxs
      for (i, hit) in res do
        if hit then act := act.set! i true
    else
      for i in candIdxs do
        if hasGroundCallGo region {} kaSt.declsArr[i]!.body then
          act := act.set! i true
    return act
  let st0 := (sp% S.mk) region live [] kaSt.tab sizes {} wrapped specCarry.cache cmap
    first first specCarry.copies false false 0 0 specCarry.keep [] region.holdFns region.holdNow specCarry.hitsOnly
  let (st, originals, rewritten) := Id.run do
    let mut st := st0
    let mut acc : List Lrc.Decl := []
    let mut changed : List Nat := []
    for i in [:kaSt.declsArr.size] do
      let d := kaSt.declsArr[i]!
      if !activeArr.getD i false then
        acc := d :: acc
      else
        let (st', body) := (sp% walk) st Lrc.imEmpty {} (((sp% S.sizes) st).getD d.f 0) d.body []
        st := st'
        if Lrc.bodyEq d.body body then acc := d :: acc
        else
          acc := { d with body } :: acc
          changed := d.f :: changed
    return (st, acc, changed)
  let stCopies := (sp% S.copies) st
  let made := stCopies - specCarry.copies
  let report := if (sp% S.stopped) st then s!"specialize stop f{(sp% S.stopFn) st} {(sp% S.notTaken) st}"
    else s!"specialize copies={made}"
  let stAdded := (sp% S.added) st
  let (redone, fresh) := stAdded.partition (fun d => d.f < first)
  let result := if !(sp% S.rewrote) st then decls else
    (if redone.isEmpty then originals.reverse
      else originals.reverse.map fun d => (redone.find? (·.f == d.f)).getD d) ++
    fresh.mergeSort (fun l r => l.f <= r.f)
  ({ decls := result, report, copies := made, stopped := (sp% S.notTaken) st,
     changed := rewritten ++ stAdded.map (·.f),
     holdFns := (sp% S.holdFns) st, holdNow := (sp% S.holdNow) st },
   { cache := (sp% S.cache) st, cacheMap := (sp% S.cacheMap) st, copies := stCopies, live, keep := specCarry.keep })

private unsafe def specRoundsWithPar (par : Par) (clk : Clock) (region : Lrc.KnownApply.Region)
    (st0 : KaState) : Lrc.KnownApply.Region × KaState :=
  if !region.specHold then
    let (r, ds) := Lrc.Specialize.roundsWith region st0.decls (kaMaps par clk)
    (r, buildKaState par clk r ds)
  else
    let heads := loopHeadsPar par.pool par.w region st0
    let start := ({ region with holdFns := heads }).holdForms []
    let base := start.holdFns
    let rec heldRounds : Nat → Lrc.KnownApply.Region → Lrc.Specialize.Carry → KaState → Bool →
        Lrc.KnownApply.Region × KaState × List Lrc.Decl × List Nat × Lrc.Specialize.Carry × Bool
      | 0, held, sc, kc, made =>
        let (r, _) := specRunFromFast par.pool par.w held { sc with hitsOnly := true } kc
        (held, kc, r.decls, r.changed, sc, made)
      | n + 1, held, sc, kc, made =>
        let (r, sc1) := specRunFromFast par.pool par.w held sc kc
        let held1 := { held with holdFns := r.holdFns, holdNow := r.holdNow }
        if r.copies == 0 then (held1, kc, r.decls, r.changed, sc1, made)
        else
          let kc1 := if region.specIncremental then
              (fastOptimizeAfterWith par clk held1 held1 kc r.decls r.changed).2
            else
              let res := Lrc.KnownApply.optimize held1 r.decls (kaMaps par clk)
              buildKaState par clk held1 res.decls
          let (held2, kc2) := if region.specForms then raAgainPar par clk held1 kc1 else (held1, kc1)
          heldRounds n held2 sc1 kc2 true
    let rec phases : Nat → Lrc.KnownApply.Region → Lrc.Specialize.Carry → KaState →
        Lrc.KnownApply.Region × KaState
      | 0, reg, _, kc => (reg, kc)
      | n + 1, reg, sc, kc =>
        let held : Lrc.KnownApply.Region := { reg with holdNow := base }
        let (heldEnd, beforeKc, afterDecls, changed, sc1, made) := heldRounds region.specRounds held sc kc false
        let regEnd := { heldEnd with holdNow := {} }
        let (_, nextKc) := fastOptimizeAfterWith par clk heldEnd regEnd beforeKc afterDecls changed
        if made then phases n regEnd sc1 nextKc else (regEnd, nextKc)
    let (regOut, kcOut) := phases region.specPhases start { keep := region.specForms } st0
    ({ regOut with holdFns := {}, holdNow := {} }, kcOut)

/-! ## Parallel LRC pipeline (`ProcPool` stateless adaptive-LPT `m_rc = 1` maps) -/

private unsafe def pipelineWithRootsPar (procPoolOpt : Option ProcPool) (shutdownProcPool : IO Unit)
    (w : Nat) (clk : Clock) (opts : Nat) (nImg : Nat)
    (decls : List Lrc.Decl) (callerLimit : Option Nat) (roots : List Int) (erasedTag : Option Nat := none)
    (internTys : List Nat := []) (recordReads : Bool := false) : IO (List Lrc.Decl) := do
  match procPoolOpt with
  | none =>
    timedIO clk "pipe.all_1c" List.length do
      W11Par.nowPure fun _ => Lrc.pipelineWithRoots opts nImg decls callerLimit roots erasedTag internTys recordReads
  | some pp =>
    if w ≤ 1 then
      timedIO clk "pipe.all_1c" List.length do
        W11Par.nowPure fun _ => Lrc.pipelineWithRoots opts nImg decls callerLimit roots erasedTag internTys recordReads
    else
      let inl := opts % 4
      let (lowered, decls) ← timedIO clk "pipe.01_closures" (fun p => p.2.length) do
        W11Par.nowPure fun _ =>
          let l0 := Lrc.lwLowerPartsN (opts / 2048 % 2 == 1) decls erasedTag
          let l1 := if opts / 35184372088832 % 2 == 0 then Lrc.applyChainsChecked erasedTag l0 else l0
          (l1, Lrc.lwWorkerSignatures l1.2 (Lrc.lwLinkWorkers l1))
      let fuseJoinOnce := opts / 1024 % 2 == 0 && inl != 0 && opts / 281474976710656 % 2 == 0
      let decls ← timedIO clk "pipe.02ab_pre" List.length do
        W11Par.nowPure fun _ =>
          let d1 := if opts / 8 % 2 == 0 && inl == 2 then Lrc.appendsRec nImg decls else decls
          let d2 := if opts / 8192 % 2 == 0 then Lrc.mergeCases d1 else d1
          let d3 := if opts / 16 % 2 == 0 then Lrc.packScalars d2 else d2
          let d4 := if inl == 2 && opts / 576460752303423488 % 2 == 0 then Lrc.contifyWith nImg d3 callerLimit else d3
          let d5 := if inl != 0 && opts / 64 % 2 == 0 then Lrc.inlineOnceWith nImg d4 callerLimit else d4
          if fuseJoinOnce then Lrc.rangeFacts nImg (Lrc.inlineScalarWith nImg d5 callerLimit)
          else if opts / 1024 % 2 == 0 && inl != 0 then
            Lrc.joinOnce (Lrc.rangeFacts nImg (Lrc.inlineScalarWith nImg d5 callerLimit))
          else if opts / 1024 % 2 == 0 then Lrc.rangeFacts nImg d5 else d5
      let d7 ← timedIO clk "pipe.02c1_proved_rw" List.length do
        if opts / 281474976710656 % 2 == 0 then
          pp.mapDeclChunks 5 (ByteArray.mk #[if fuseJoinOnce then 1 else 0]) decls
        else pure decls
      let d9 ← timedIO clk "pipe.02c2_closed" List.length do
        W11Par.nowPure fun _ =>
          let d8 := (Lrc.applyImportedCsimp [] d7).1
          let d8 := if inl == 2 && opts / 1152921504606846976 % 2 == 0 then Lrc.cellCalls nImg d8 else d8
          let d9 := if opts / 32 % 2 == 0 then Lrc.closedCellsWith (opts / 2048 % 2 == 1) nImg d8 (opts / 288230376151711744 % 2 == 0) else d8
          if inl == 1 then Lrc.inlineDeclsWith nImg d9 callerLimit else d9
      let ds ← timedIO clk "pipe.02c34_tv_simp" List.length do
        W11Par.nowPure fun _ =>
          if inl != 0 && opts / 4503599627370496 % 2 == 0 then
            Lrc.tvUntrustedSimpPass nImg d9
          else d9
      let ds ← timedIO clk "pipe.03_cse" List.length do
        W11Par.nowPure fun _ =>
          let still := recordReads && opts / 4 % 2 == 0 && Lrc.cseStill ds
          if still then Lrc.cseWholeWith true Lrc.recordFieldsStep 6 ds
          else Lrc.cseBeforeRC (opts / 4 % 2 == 0) ds
      let ds ← timedIO clk "pipe.04a_guard" List.length do
        pp.mapDeclChunks 6 (Wire.putNat (Wire.putNat ByteArray.empty opts) nImg) ds
      let ds ← timedIO clk "pipe.04b_edb" List.length do
        W11Par.nowPure fun _ => Lrc.elimDeadBranchesChecked ds
      let ds ← timedIO clk "pipe.05_prerc_main" List.length do
        let doRR := recordReads && opts / 4 % 2 == 0 &&
          ds.all (fun d => d.ext || Lrc.RecordReads.stableNode 4096 d.body)
        let hdr := Wire.putNatList (Wire.putNat (ByteArray.mk #[if doRR then 1 else 0]) opts) internTys
        pp.mapDeclChunks 7 hdr ds
      let ds ← timedIO clk "pipe.06_qbe_borrow" List.length do
        W11Par.nowPure fun _ =>
          let d1 := if opts / 562949953421312 % 2 == 0 then Lrc.qbeQuotientPre nImg ds else ds
          Lrc.inferBorrowBy (opts / 137438953472 % 2 == 1) d1 (opts / 9007199254740992 % 2 == 1)
            (opts / 2305843009213693952 % 2 == 0)
      let ds ← timedIO clk "pipe.07_rc" List.length do
        W11Par.nowPure fun _ =>
          let dRc := Lrc.plMapDecl (Lrc.plStepExplicitRcDeadWith opts (Lrc.dtOfList ds)) ds
          let d1 := Lrc.lwRestoreWorkers lowered.2 dRc
          if opts / 17592186044416 % 2 == 0 then Lrc.applyEntriesChecked lowered.2 d1 else d1
      let ds ← timedIO clk "pipe.08_perceus" List.length do
        pp.mapDeclChunks 8 (Wire.putNatList (Wire.putNat ByteArray.empty opts) internTys) ds
      let (ds, escTargets) ← timedIO clk "pipe.09_post_inl" (fun p => p.1.length) do
        W11Par.nowPure fun _ =>
          let d1 := if inl == 2 && opts / 1099511627776 % 2 == 0 then Lrc.splitColdJoins nImg ds else ds
          let d2 := if inl == 2 then Lrc.inlineDeclsLeaf nImg d1 callerLimit (Lrc.plLeafMax opts) else d1
          let d3 := if inl == 2 && opts / 1073741824 % 2 == 0 && !roots.isEmpty then
              Lrc.sizesKnown roots (Lrc.guardElim nImg (Lrc.joinOnce (Lrc.foldKnown (Lrc.joinSmall d2))))
            else d2
          let esc :=
            if inl == 2 && opts / 524288 % 2 == 0 && opts / 67108864 % 2 == 0 && opts / 134217728 % 2 == 0 && opts / 68719476736 % 2 == 0 && d3.length >= nImg + Lrc.nHelpers then
              Lrc.escapeAnalyze nImg d3
            else []
          let lit := if inl == 2 && opts / 262144 % 2 == 0 then Lrc.literalCalls nImg Lrc.ilLimit d3 else d3
          let d4 := if lit.length == d3.length then d3 else Lrc.inlineDeclsLeaf nImg lit callerLimit (Lrc.plLeafMax opts)
          let unr :=
            if inl == 2 && opts / 536870912 % 2 == 0 then
              if esc.isEmpty then Lrc.unrollLits nImg Lrc.ilLimit d4
              else Lrc.unrollLitsWith nImg Lrc.ilLimit (Lrc.escapeKeepSet esc Lrc.vsEmpty) d4
            else d4
          let lo := d4.length
          let d5 := if unr.length == d4.length then d4
            else Lrc.inlineDeclsLeaf nImg (Lrc.inlineOnceFromWith nImg d4.length unr callerLimit) callerLimit (Lrc.plLeafMax opts)
          let d6 := if unr.length == lo then d5 else Lrc.inlineFormsWith nImg lo Lrc.ulBodyMax d5 callerLimit
          (d6, esc)
      let (ds, firstFuelForm) ← timedIO clk "pipe.10_loops" (fun p => p.1.length) do
        W11Par.nowPure fun _ =>
          let d2 := if inl == 2 && opts / 524288 % 2 == 0 then Lrc.loopBounds nImg ds (opts / 268435456 % 2 == 0) else ds
          let d3 := if inl == 2 && opts / 1048576 % 2 == 0 then Lrc.loopNat nImg d2 else d2
          let d4 := if inl == 2 && opts / 67108864 % 2 == 0 then Lrc.loopUniq nImg d3 else d3
          let d5 := if inl == 2 && opts / 140737488355328 % 2 == 0 then Lrc.unboxSelectiveNat nImg d4 else d4
          let d6 := if inl == 2 && opts / 134217728 % 2 == 0 then Lrc.loopFuel nImg d5 else d5
          let d7 := if inl == 2 && opts / 1073741824 % 2 == 0 && !roots.isEmpty then Lrc.sizesKnown roots d6 else d6
          (d7, d5.length)
      let ds ← timedIO clk "pipe.11_post_fold" List.length do
        if inl == 2 then
          pp.mapDeclChunks 9 (Wire.putNat (Wire.putNat ByteArray.empty opts) nImg) ds
        else pure ds
      let ds ← timedIO clk "pipe.12_trmc" List.length do
        W11Par.nowPure fun _ =>
          let d2 := if inl == 2 && opts / 4096 % 2 == 0 then Lrc.unboxCounters nImg ds else ds
          let d3 := if inl == 2 && Lrc.pipelineSinkProjEnabled opts then Lrc.sinkProj d2 else d2
          let d4 := if inl == 2 && opts / 8388608 % 2 == 0 then Lrc.sinkArrays nImg d3 else d3
          let d5 := if inl == 2 && opts / 67108864 % 2 == 0 && d4.length > firstFuelForm then
              let r := Lrc.luDecls nImg d4.length (d4.drop firstFuelForm)
              if r.added.isEmpty then d4 else d4.take firstFuelForm ++ r.decls ++ r.added
            else d4
          let d6 := if inl == 2 && opts / 8388608 % 2 == 0 && opts / 134217728 % 2 == 0 then Lrc.streamArrays nImg d5 else d5
          if opts / 8 % 2 == 0 then Lrc.trmcWith nImg (opts / 256 % 4) d6 callerLimit (Lrc.pipelineTrmcWords opts) internTys else d6
      let ds ← timedIO clk "pipe.13_post_mem" List.length do
        if inl == 2 then
          pp.mapDeclChunks 10 (Wire.putNat ByteArray.empty opts) ds
        else pure ds
      let ds ← timedIO clk "pipe.14a_fuel_known" List.length do
        W11Par.nowPure fun _ =>
          let d1 := Lrc.fuelKnown nImg ds
          if opts / 549755813888 % 2 == 0 then Lrc.coalesceFuelGuards nImg d1 else d1
      let ds ← timedIO clk "pipe.14b_last_fold" List.length do
        pp.mapDeclChunks 11 (Wire.putNat (ByteArray.mk #[if inl == 2 then 1 else 0]) opts) ds
      -- Shut down ProcPool immediately after the last pipeline worker map; 0 subprocesses remain during emit.
      shutdownProcPool
      let ds ← timedIO clk "pipe.14c_split_tail" List.length do
        W11Par.nowPure fun _ =>
          let d6 := if inl == 2 && opts / 131072 % 2 == 0 then Lrc.split ds else ds
          let d7 := if escTargets.isEmpty then d6 else Lrc.escapeRewrite nImg escTargets d6
          if opts / 70368744177664 % 2 == 0 then Lrc.fuelKnownChecked nImg d7 else d7
      return ds

/-! ## Parallel `emitRsxWasmPar` and `compileImagePar` -/

private unsafe def scalarFieldsLayoutPar (par : Par) (region : Lrc.KnownApply.Region)
    (t : Lrc.ScalarFields.Table) (decls : List Lrc.Decl) : Lrc.ScalarFields.Result :=
  let r := Lrc.ScalarFields.rewrite t decls
  if !r.refused.isEmpty || r.written.isEmpty then r
  else
    let written := r.written.foldl Lrc.vsInsert Lrc.vsEmpty
    let ds := par.mapList (fun d => if Lrc.vsContains written d.f then Lrc.ScalarFields.tidy region d else d) r.decls
    let wf := Lrc.WordForms.run region ds
    if wf.ok then { r with decls := wf.decls } else { r with decls := ds, refused := "word_forms" }

unsafe def emitRsxWasmPar (workers : Nat) (clk : Clock)
    (p : Rsx.LowerLrc.Program) (arities : List Nat) (ioEntry : Bool := false)
    (cases : Option Rsx.LowerLrc.CaseFacts := none) (argvEntry : Bool := false)
    (extendedIoTable : Bool := false) (internTys : List Nat := [])
    (procPoolOpt : Option ProcPool := none) (shutdownProcPool : IO Unit := pure ()) : IO PackedBytes := do
  let n := p.imageFns
  unless arities.length <= n && (p.decls.enum.all fun (i, d) => i == d.f) do
    throw (IO.userError "rsx_lrc:entry_layout")
  if ioEntry && arities != [1] then throw (IO.userError "rsx_lrc:io_entry_layout")
  if argvEntry && arities != [2] then throw (IO.userError "rsx_lrc:argv_entry_layout")
  let launch := ioEntry || argvEntry
  let lay := (layersFromBits 14274).getD layersOff
  let entries := p.entry :: p.moreEntries
  let pubs := entries.enum.flatMap (fun (i, entry) => [Int.ofNat i, Int.ofNat entry]) ++ W11.natPubs
  let roots := (List.range (pubs.length / 2)).filterMap fun i =>
    (pubs.get? (2 * i + 1)).map Int.toNat
  let callerLimit := some 512
  let inlineLimit := some 1024
  let hasHostIO := Lrc.declsUsePrimRange n Lrc.primIOHost Lrc.primIOHost p.decls
  if extendedIoTable && (!argvEntry || !hasHostIO) then
    throw (IO.userError "rsx_lrc:extended_io_table_layout")
  let natFn := fun (op : Rsx.Lower.NatBinOp) => (p.natOps.find? (fun (o, _) => o == op)).map (·.2)
  let region : Lrc.KnownApply.Region := {
    first := p.directBase, applyFn := p.applyFn, imageFns := n,
    firstWideApply := p.firstWideApply, endWideApply := p.endWideApply,
    firstCase := p.firstCase, endCase := p.endCase, roots := some roots, inlineLimit,
    dropDeadCalls := !hasHostIO, floatLets := !hasHostIO, closedCalls := !hasHostIO, onceConsts := !hasHostIO,
    natFold := { add := natFn .add, sub := natFn .sub, mul := natFn .mul, div := natFn .div,
                 succ := p.natSucc, mod := natFn .mod, pow := natFn .pow },
    boxUnboxPairs := (p.wordFns.map fun (wordOf, wordBox) => [(wordBox, wordOf)]).getD [] }
  let threadPoolOpt ← if workers > 1 then some <$> ThreadPool.create workers else pure none
  try
    let par : Par := { w := workers, perWorker := 8, minRound := 64, pool := threadPoolOpt }
    let m := maps par clk
    let prepared ← timedIO clk "pre.01_validate" List.length do
      IO.ofExcept (← W11Par.nowPure fun _ => Lrc.ApplyResult.validate p.typeIndex p.decls)
    let fieldTable : Lrc.ScalarFields.Table := match cases with
      | some facts => if launch then {} else scalarFieldTable p facts
      | none => {}
    let hashFieldTys := internTys.filter fun tid =>
      !lay.narrow && fieldTable.uniformBack.contains (Lrc.ScalarFields.keyOf tid Lrc.ScalarFields.anyCtor)
    let (region, prepared) ← timedIO clk "pre.02_tag_total" (fun r => r.2.length) do
      IO.ofExcept (← W11Par.nowPure fun _ => do
        let r := Lrc.ScalarFields.tag fieldTable (ownCode p) prepared
        unless r.refused.isEmpty do throw s!"rsx_lrc:scalar_fields:{r.refused}"
        let p1 := r.decls
        let p2 := match cases with
          | some facts =>
            if launch || facts.entries.length != entries.length then p1
            else (Lrc.TotalCases.run region p1 (some (Lrc.TotalCases.tableOfPairs facts.table))
              (some (entries.zip facts.entries))).decls
          | none => p1
        let p2 := Lrc.TotalCases.endRefusals region p2
        let handed := match cases with
          | some facts => if launch || facts.entries.length != entries.length then [0] else facts.entries.flatten
          | none => [0]
        let reg1 := if handed.contains 0 then region
          else { region with computedFields := Lrc.KnownApply.computedFieldsOf region handed p2 }
        pure (reg1, p2))
    let (region, direct) ←
      if workers > 1 then
        let kaSt0 ← timedIO clk "pre.03_ka_opt" (fun s => s.decls.length) do
          W11Par.nowPure fun _ =>
            let r0 := Lrc.KnownApply.optimize region prepared m.ka
            let r1 := Lrc.KnownApply.rebuiltCalls region r0 m.ka
            buildKaState par clk region r1.decls
        let (reg1, kaSt1) ← timedIO clk "pre.04_ra1" (fun r => r.2.decls.length) do
          W11Par.nowPure fun _ => raAgainPar par clk region kaSt0
        let (reg2, kaSt2) ← timedIO clk "pre.05_specialize" (fun r => r.2.decls.length) do
          W11Par.nowPure fun _ => specRoundsWithPar par clk reg1 kaSt1
        let (reg3, directDecls) ← timedIO clk "pre.06_ra2_rebuilt" (fun r => r.2.length) do
          W11Par.nowPure fun _ =>
            let (reg3a, st3a) := raAgainPar par clk reg2 kaSt2
            let (r3b, _) := kaRebuiltCallsCached par clk reg3a { decls := st3a.decls, rounds := 0 } st3a
            (reg3a, r3b.decls)
        pure (reg3, directDecls)
      else
        let reduced ← timedIO clk "pre.03_ka_opt" (fun r => r.decls.length) do
          W11Par.nowPure fun _ =>
            let r0 := Lrc.KnownApply.optimize region prepared {}
            Lrc.KnownApply.rebuiltCalls region r0 {}
        let (region, reduced) ← timedIO clk "pre.04_ra1" (fun r => r.2.length) do
          W11Par.nowPure fun _ => Lrc.ResultArity.again region reduced.decls {}
        let (region, direct) ← timedIO clk "pre.05_specialize" (fun r => r.2.length) do
          W11Par.nowPure fun _ => Lrc.Specialize.roundsWith region reduced {}
        let (region, direct) ← timedIO clk "pre.06_ra2_rebuilt" (fun r => r.2.length) do
          W11Par.nowPure fun _ =>
            let (reg1, d1) := Lrc.ResultArity.again region direct {}
            (reg1, (Lrc.KnownApply.rebuiltCalls reg1 { decls := d1, rounds := 0 } {}).decls)
        pure (region, direct)
    let direct ← timedIO clk "pre.07_closed_calls" List.length do
      W11Par.nowPure fun _ =>
        let d1 := (Lrc.ClosedCalls.run region direct).decls
        let d2 := Lrc.ClosedCalls.sink region d1
        Lrc.ClosedCalls.keep region d2
    let lwMaps : Lrc.KnownApply.Maps := { decl := fun f ds => par.mapList f ds }
    let direct ← timedIO clk "pre.08_words_local" List.length do
      IO.ofExcept (← W11Par.nowPure fun _ => do
        let r1 := Lrc.WordForms.run region direct
        unless r1.ok do throw "rsx_lrc:word_forms"
        let d1 := r1.decls
        let d2 ← if region.resultParts then
            let r2 := Lrc.ResultParts.run region d1
            unless r2.ok do throw "rsx_lrc:result_parts"
            pure r2.decls
          else pure d1
        let r3 := scalarFieldsLayoutPar par region fieldTable d2
        unless r3.refused.isEmpty do throw s!"rsx_lrc:scalar_fields:{r3.refused}"
        let d3 := r3.decls
        let d4 ← if region.localWords then
            let r4 := Lrc.LocalWords.optimize region (natFns p) d3 lwMaps
            unless r4.ok do throw "rsx_lrc:local_words"
            pure r4.decls
          else pure d3
        let d5 := match region.natFold.add with
          | some add =>
            if !lay.narrow && !hasHostIO && W11.natLibrary.ops.contains (.add, add) then
              let added := p.decls.length
              let bridge := do
                let toWord ← p.natWordFn
                let (_, box) ← p.wordFns
                pure (toWord, box)
              par.mapList
                (fun d => if d.f >= added || ownCode p d.f then LimbLiteral.fold add d bridge else d) d4
            else d4
          | none => d4
        -- the calls on a short form's way for a number that is not small are cold (lib/lrc/Pipeline.rsd `limbWaysCold`)
        let d6 := if region.limbWaysCold then Lrc.limbWaysCold d5 else d5
        pure d6)
    let erasedTag := if p.firstWideApply < p.endWideApply then some Rsx.LowerLrc.natImmediateLimit else none
    let opts := lrcPipelineOptions lay
    let opts := if hasHostIO && opts / 4 % 2 == 0 then opts + 4 else opts
    let opts := if region.tailCalls && opts / 9007199254740992 % 2 == 0 then opts + 9007199254740992 else opts
    let opts := if !region.cellsInPlace && opts / Lrc.pipelineCells % 2 == 1 then opts - Lrc.pipelineCells else opts
    let decls ← pipelineWithRootsPar procPoolOpt shutdownProcPool workers clk opts n direct callerLimit [] erasedTag internTys
      (recordReads := !lay.narrow && !hasHostIO)
    let (decls, hasScope) ← timedIO clk "post.01_scoped_fuel" (fun r => r.1.length) do
      IO.ofExcept (← W11Par.nowPure fun _ => do
        let d1 := if lay.alloc && !lay.narrow && region.scopedRegions then Lrc.scopedPlace decls (some n) else decls
        let hs := Lrc.scMarkedDecls d1
        let d2 := if region.fuelOnCycles then Lrc.fuelOnCycles n d1 else d1
        let d3 := if region.fuelOnCycles && region.structuralCycleFuel then Lrc.structuralCycleFuel n d2 else d2
        let d4 := Lrc.inlinePackedApply1 n p.applyFn d3
        if Lrc.lwAnyR2 d4 then throw "rsx_lrc:not_first_order"
        unless Lrc.declsDense 0 d4 do throw "rsx_lrc:link_order"
        if !internTys.isEmpty then
          if let some msg := Lrc.checkInternNoWrite internTys d4 then throw msg
        pure (d4, hs))
    let sigs := arities.map (fun arity : Nat =>
      { params := List.replicate arity [Lrc.tyTObj], result := [Lrc.tyTObj],
        parameterWords := arity, passUnit := false : Lrc.EmitSig }) ++ W11.natSigs.drop arities.length
    let planWith := fun (compactFns : Bool) =>
      lrcModulePlan W11.runtime lay n pubs decls none callerLimit hasScope region.onceConsts
        (signedFuel := true) (constBlock := region.constBlock) (guardsGone := region.guardsGone)
        (compactFns := compactFns) (callQbe := region.callQbe) (hostIo := argvEntry)
        (tailCalls := region.tailCalls) (internTys := internTys) (hashFieldTys := hashFieldTys)
    let first ← timedIO clk "emit.01_plan" (fun pl => pl.plan.map (·.emitDecls.length) |>.getD 0) do
      W11Par.nowPure fun _ => planWith region.compactFns
    let (stepEm, refused) : Option EmitP × Bool := match first.plan with
      | some plan =>
        if plan.inl.fnAt.isEmpty then (none, false)
        else
          let em := m.emit (emitPackedDecls plan sigs) plan.emitDecls
          if em.ok && em.internals.length == plan.inl.fnCount then (some em, false) else (none, true)
      | none => (none, false)
    let planned := if refused then planWith false else first
    let some plan := planned.plan | throw (IO.userError s!"rsx_lrc:emission_function:{planned.fn}")
    if launch && !plan.ioTable then throw (IO.userError "rsx_lrc:io_entry_layout")
    let em := match stepEm with
      | some em => em
      | none => m.emit (emitPackedDecls plan sigs) plan.emitDecls
    if !em.ok then throw (IO.userError s!"rsx_lrc:emission_function:{em.fn}")
    if plan.heap != 0 && Lrc.declsUseStringRuntime plan.n plan.emitDecls then
      throw (IO.userError "rsx_lrc:emission_function:0")
    let ioSlot := if launch then some 0 else none
    timedIO clk "emit.03_encode_pack" (fun b => b.byteLen) do
      W11Par.nowPure fun _ =>
        let wasm := encodePacked (lrcModulePacked plan em.publics em.internals ioSlot) extendedIoTable
        (compile% packWasmWords) wasm 0 0 0 0 []
  finally
    if let some tp := threadPoolOpt then tp.shutdown

-- Keep ABI sections in the order read by the native host.
private def renderArgvAbi (fuel stringMk : Nat) (tags : BoundIoAbi) : String :=
  let payload := if tags.stringBytes then " string-bytes-v1" else ""
  let metadata := match tags.metadata with
    | none => ""
    | some ctors => " metadata-v1 " ++ String.intercalate " " (ctors.map toString)
  let realPath := tags.realPath.map (fun tag => s!" realpath-v1 {tag}") |>.getD ""
  let handle := match tags.sourceHandle with
    | none => ""
    | some ctors => " source-handle-v1 " ++ String.intercalate " " (ctors.map toString)
  let mkdir := match tags.outputMkdir with
    | none => ""
    | some ctors => " output-mkdir-v1 " ++ String.intercalate " " (ctors.map toString)
  let removeFile := match tags.removeFile with
    | none => ""
    | some ctors => " remove-file-v1 " ++ String.intercalate " " (ctors.map toString)
  let removeDir := match tags.removeDir with
    | none => ""
    | some ctors => " remove-dir-v1 " ++ String.intercalate " " (ctors.map toString)
  let rename := match tags.rename with
    | none => ""
    | some ctors => " rename-v1 " ++ String.intercalate " " (ctors.map toString)
  let write := match tags.outputHandle with
    | none => ""
    | some ctors => " output-handle-v1 " ++ String.intercalate " " (ctors.map toString)
  let stdio := match tags.stdio with
    | none => ""
    | some ctors => " stdio-stream-v1 " ++ String.intercalate " " (ctors.map toString)
  let flush := match tags.handleFlush with
    | none => ""
    | some ctors => " handle-flush-v1 " ++ String.intercalate " " (ctors.map toString)
  let line := if tags.sourceHandleLine then " source-line-v1" else ""
  let process := match tags.process with
    | none => ""
    | some ctors => " process-v1 " ++ String.intercalate " " (ctors.map toString)
  let readDir := match tags.sourceReadDir with
    | none => ""
    | some ctors => " source-read-dir-v1 " ++ String.intercalate " " (ctors.map toString)
  let appPath := tags.appPath.map (fun tag => s!" app-path-v1 {tag}") |>.getD ""
  let currentDir := match tags.currentDir with
    | none => ""
    | some ctors => " current-dir-v1 " ++ String.intercalate " " (ctors.map toString)
  let tryLock := match tags.outputHandleTryLock with
    | none => ""
    | some ctors => " output-handle-try-lock-v1 " ++ String.intercalate " " (ctors.map toString)
  let lock := match tags.outputHandleLock with
    | none => ""
    | some ctors => " output-handle-lock-v1 " ++ String.intercalate " " (ctors.map toString)
  let processPid := if tags.processPid then " process-pid-v1" else ""
  s!"{(tags.render fuel).trim} {stringMk}{payload}{metadata}{handle}{mkdir}{removeFile}{removeDir}{rename}{write}{realPath}{stdio}{flush}{line}{process}{readDir}{appPath}{currentDir}{tryLock}{lock}{processPid}\n"

/-- Full multi-core compilation entry used by `W11Run` when `workers > 1` or `--phases` is requested. -/
unsafe def compileImagePar (workers : Nat) (clk : Clock) (bundlePath bindingsPath : String)
    (fuel : Nat) (bundleRaw bindingsRaw : ByteArray) (internNames : List String)
    (rest : List String) (usage : String) : IO (PackedBytes × Option (String × String)) := do
  let isArgv := match rest with | [_, "--io-argv-abi"] => true | _ => false
  let allowProc := true
  let procPoolOpt ← if workers > 1 then
      some <$> ProcPool.spawn workers bundlePath bindingsPath fuel allowProc
    else pure none
  let poolClosedRef ← IO.mkRef false
  let shutdownPool : IO Unit := do
    if !(← poolClosedRef.get) then
      poolClosedRef.set true
      if let some pp := procPoolOpt then pp.shutdown
  try
    let mkArgvRefs : R2Env → Rsx.ResolvedEnv → (RsxName → Option Nat) → (Nat → Option RsxName) →
        PArray (Nat × Nat) → Except String (List Nat × Option (Nat × List String × Bool × ProcResultFamily)) :=
      if !isArgv then fun _ _ _ _ _ => pure ([], none)
      else fun _ env resolve nameOf roots => do
        let [(root, 2)] := roots.toList | throw "[w11_argv_arity]"
        let find := fun parts : List String =>
          match resolve (parts.foldl RsxName.str .anon) with
          | some ref => (.ok ref : Except String Nat)
          | none => .error s!"[w11_argv_member] {String.intercalate "." parts}"
        let list ← find ["List"]
        let string ← find ["String"]
        let io ← find ["IO"]
        let uint32 ← find ["UInt32"]
        let some member := env.members root | throw "[w11_argv_root]"
        let argType : Rsx.Expr Nat := .app (.const list [.zero]) (.const string [])
        let ioType : Rsx.Expr Nat := .app (.const io []) (.const uint32 [])
        unless decide (member.mtype = .pi argType ioType) do throw "[w11_argv_type]"
        let nil ← find ["List", "nil"]
        let cons ← find ["List", "cons"]
        let str ← (input% procStringLayout) env resolve
        let ioLayout ← (input% procResultLayout) env resolve nameOf true [] ioType (.const uint32 [])
        pure ([nil, cons, (input% ProcStringLayout.ctor) str, (input% ProcResultLayout.ok) ioLayout],
          some ((input% ProcStringLayout.ctor) str, (input% ProcStringLayout.name) str,
            (input% ProcStringLayout.bytes) str, (input% ProcResultLayout.family) ioLayout))
    let mapAdm := rest.isEmpty
    let (fe, argvInfo) ← lowerFrontendPar procPoolOpt shutdownPool clk fuel bundleRaw bindingsRaw allowProc mapAdm mkArgvRefs
    let internTys ← IO.ofExcept <|
      if internNames.isEmpty then pure []
      else resolveInternTypeIds fe.resolve fe.layout internNames
    match rest with
    | [] => do
      let image ← emitRsxWasmPar workers clk fe.program fe.arities false (some fe.facts)
        false false internTys procPoolOpt shutdownPool
      return (image, none)
    | [path] => do
      let tags ← IO.ofExcept ((input% BoundAbi.ofLayout) fe.resolve fe.layout)
      let image ← emitRsxWasmPar workers clk fe.program fe.arities false (some fe.facts)
        false false internTys procPoolOpt shutdownPool
      return (image, some (path, tags.render fuel))
    | [path, "--option-abi"] => do
      let tags ← IO.ofExcept ((input% BoundIoAbi.ofLayout) fe.resolve fe.layout)
      let some noneTag := tags.optionNone | throw (IO.userError "[w11_option_none]")
      let some someTag := tags.optionSome | throw (IO.userError "[w11_option_some]")
      let image ← emitRsxWasmPar workers clk fe.program fe.arities false (some fe.facts)
        false false internTys procPoolOpt shutdownPool
      return (image, some (path, s!"{noneTag} {someTag}\n"))
    | [path, "--io-abi"] => do
      let tags ← IO.ofExcept ((input% BoundIoAbi.ofLayout) fe.resolve fe.layout)
      let image ← emitRsxWasmPar workers clk fe.program fe.arities true none
        false false internTys procPoolOpt shutdownPool
      return (image, some (path, tags.render fuel))
    | [path, "--io-argv-abi"] => do
      let some (_, strName, strBytes, ioFam) := argvInfo | throw (IO.userError "[w11_argv_layout]")
      let abi0 ← IO.ofExcept ((input@ BoundIoAbi.ofLayout) fe.resolve fe.layout (some ioFam))
      let some tag ← IO.ofExcept ((input% boundAbiTag) fe.resolve fe.layout strName 1)
        | throw (IO.userError "[w11_argv_string_layout]")
      unless abi0.nil.isSome && abi0.cons.isSome && abi0.ioOk.isSome do
        throw (IO.userError "[w11_argv_layout]")
      let tags ← IO.ofExcept ((input% BoundIoAbi.withArgvOps) abi0 fe.program fe.layout fe.resolve strBytes)
      let config := renderArgvAbi fuel tag tags
      let image ← emitRsxWasmPar workers clk fe.program fe.arities false none
        true tags.outputHandleLock.isSome internTys procPoolOpt shutdownPool
      return (image, some (path, config))
    | _ => throw (IO.userError usage)
  finally
    shutdownPool

end W11Par
