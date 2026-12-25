-- provenance: ours (searched: hyper/semiring.rsd, lib/Hyper.rsd, hyper/Closure.rsd)
-- hyper/semiring.rsd
-- (max,+) stability on the pin roots, and the insert-only (∨,∧) delta.
-- Census line counts are area totals. This file does not invent a per-file w.
-- closure_claim = 0.
import Hyper
import Round2.Semiring
import Lean.Data.Json
import Std.Data.HashSet

open Lean
open Lib.Hyper
open Lib.OrderedMap

namespace Hyper.Semiring

def boolS : Semiring Bool :=
  { zero := false, one := true, plus := fun a b => a || b, times := fun a b => a && b }

/-- A missing path is absorbing. A reachable path may cost zero. -/
def maxPlus : Semiring (Option Nat) where
  zero := Round2.Weighted.maxPlus.zero
  one := Round2.Weighted.maxPlus.one
  plus := Round2.Weighted.maxPlus.add
  times := Round2.Weighted.maxPlus.mul

def sameB (a b : Bool) : Bool := a == b
def sameN (a b : Option Nat) : Bool := a == b

def pinKind : String := "module"

def pq (q : String) : NQ :=
  { kind := pinKind, q := q }

structure Pin where
  q : String
  edges : Array String

def loadPins (path : String) : IO (Array Pin) := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  let arr ← IO.ofExcept j.getArr?
  let mut out : Array Pin := #[]
  for n in arr do
    let q ← IO.ofExcept ((n.getObjVal? "node_q").bind Json.getStr?)
    let ej ← IO.ofExcept (n.getObjVal? "edges")
    let xs ← IO.ofExcept ej.getArr?
    let mut ts : Array String := #[]
    for e in xs do
      let t ← IO.ofExcept ((e.getObjVal? "target_q").bind Json.getStr?)
      ts := ts.push t
    out := out.push { q, edges := ts }
  return out

def roots : Array String := #[
  "apps/lts-faithful/lts.always.scm",
  "apps/crb-faithful/crb.modules.json",
  "apps/verified-computation-ledger/programs/codex1_to_record.modules.json",
  "conformance/lean_emitted/rcc/formal/induct_product_modules.json",
  "apps/account-truth-fold/programs/download_end_only_ok.modules.json",
  "apps/account-truth-fold/programs/mid_download_incomplete.modules.json",
  "apps/ack-as-event/programs/chain_broken_prev_q.modules.json",
  "apps/ack-as-event/programs/deliver_receipt_consume_ok.modules.json",
  "apps/admission-authz/admission_authz.scm",
  "apps/admission-authz/programs/admission_authz_case_00.modules.json",
  "apps/admission-durable-adapter/admission_durable_adapter.scm",
  "apps/admission-layer/admission_external_attestation.scm",
  "apps/admission-layer/admission_growth.scm",
  "apps/admission-orchestration/programs/admission_orchestration_mutant.diverge.modules.json",
  "apps/admission-orchestration/programs/admission_orchestration_ok.modules.json",
  "apps/admission-record-anchor/admission_record_anchor.scm",
  "apps/admission-record-anchor/programs/admission_record_anchor_mutant.diverge.modules.json",
  "apps/admission-report/admission_report.scm",
  "apps/admission-report/programs/admission_report_case_00.modules.json",
  "apps/admit-body/admit.modules.json"
]

def hyperEdges (pins : Array Pin) (drop : Std.HashSet String) : List (Edge Bool) :=
  pins.foldl (init := []) fun acc p =>
    p.edges.foldl (init := acc) fun acc t =>
      if drop.contains t then acc
      else { head := pq t, prem := [pq p.q], w := true } :: acc

def unitEdges (pins : Array Pin) : List (Edge (Option Nat)) :=
  pins.foldl (init := []) fun acc p =>
    p.edges.foldl (init := acc) fun acc t =>
      { head := pq t, prem := [pq p.q], w := some 1 } :: acc

/-- The shared weighted equation uses a finite index for each node in the
    root's forward cone. The incumbent worklist still supplies its ordered
    application count and its cycle/fuel refusal names. -/
def cycleCone (m : Mem (Option Nat)) (root : String) : List String :=
  let rec go (fuel : Nat) (seen : Std.HashSet String)
      (acc queue : List String) : List String :=
    match fuel, queue with
    | 0, _ => acc.reverse
    | _, [] => acc.reverse
    | fuel + 1, q :: qs =>
      if seen.contains q then go fuel seen acc qs
      else
        let next := (m.fetch.byPrem (pq q)).map (fun e => e.head.q)
        go fuel (seen.insert q) (q :: acc) (next ++ qs)
    termination_by fuel
  go (m.edges.length + 1) (Std.HashSet.empty 32) [] [root]

def cycleFindFin (nodes : List String) (q : String) : Option (Fin nodes.length) :=
  let rec go (i : Nat) (rest : List String) : Option (Fin nodes.length) :=
    match rest with
    | [] => none
    | x :: xs =>
      if x == q then
        if h : i < nodes.length then some ⟨i, h⟩ else none
      else go (i + 1) xs
    termination_by rest.length
  go 0 nodes

def cycleWeightedEdges (m : Mem (Option Nat)) (nodes : List String) :
    Option (List (Round2.Hypergraph.Edge nodes.length × Option Nat)) :=
  let raw := nodes.flatMap (fun q => m.fetch.byPrem (pq q))
  raw.foldl (init := some []) fun acc e =>
    match acc, e.prem, cycleFindFin nodes e.head.q with
    | some es, [owner], some h =>
      match cycleFindFin nodes owner.q with
      | some o => some (({ head := h, prem := [o] }, e.w) :: es)
      | none => none
    | _, _, _ => none

def cycleBase (nodes : List String) (root : String) : Fin nodes.length → Option Nat :=
  fun i => if nodes.get i == root then some 0 else none

structure CycleTable (n : Nat) where
  cells : Array (Option Nat)
  sized : cells.size = n

def CycleTable.read (t : CycleTable n) (v : Fin n) : Option Nat :=
  t.cells[v.val]'(t.sized.symm ▸ v.isLt)

def cycleStore (f : Fin n → Option Nat) : CycleTable n :=
  ⟨Array.ofFn f, by simp only [Array.size_ofFn]⟩

def cycleRounds (E : List (Round2.Hypergraph.Edge n × Option Nat))
    (b : Fin n → Option Nat) : Nat → CycleTable n
  | 0 => cycleStore (fun _ => none)
  | k + 1 => cycleStore (Round2.Weighted.wStep Round2.Weighted.maxPlus E b
      (cycleRounds E b k).read)

/-- A successful worklist row is accepted only when the shared max-plus
    table has stabilized and agrees at every node in that root's cone. -/
def cycleSharedAgrees (m : Mem (Option Nat)) (root : String)
    (p : Pack (Option Nat)) : Bool := Id.run do
  let nodes := cycleCone m root
  match cycleWeightedEdges m nodes with
  | none => return false
  | some E =>
    let b := cycleBase nodes root
    let t := cycleRounds E b (nodes.length + 1)
    let next := cycleStore (Round2.Weighted.wStep Round2.Weighted.maxPlus E b t.read)
    if next.cells != t.cells then return false
    return nodes.all fun q =>
      match cycleFindFin nodes q with
      | none => false
      | some i => t.read i == weightAt Round2.Weighted.maxPlus.zero p.value (nqKey (pq q))

def factB (q : String) : KV (Cell Bool) :=
  let n := pq q
  { k := nqKey n, v := { nq := n, w := true } }

def factN (q : String) : KV (Cell (Option Nat)) :=
  let n := pq q
  { k := nqKey n, v := { nq := n, w := some 0 } }

def trueQs (value : List (KV (Cell Bool))) : List String :=
  (value.foldl (init := []) fun acc row =>
    if row.v.w then acc ++ [row.v.nq.q] else acc).mergeSort (· < ·)

def appliedOf : Ans Bool → Int
  | Ans.ok p => p.applied
  | Ans.refuse _ p => p.applied

def logRefusal (root phase : String) : Ans Bool → IO Nat
  | Ans.ok _ => pure 0
  | Ans.refuse reason p => do
      IO.println s!"delta {root} phase={phase} refuse={reason} partial_n={(trueQs p.value).length} applied={p.applied}"
      pure 1

def runBool (m : Mem Bool) (start : Start) (base : List (KV (Cell Bool))) (fuel : Int) : Ans Bool :=
  fixpoint sameB boolS true m base start fuel

/-- `lines` sits on area totals. A module path with its own line count is absent. -/
def runCensus (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  let areasJ ← IO.ofExcept (j.getObjVal? "areas_by_bytes")
  let areas ← IO.ofExcept areasJ.getArr?
  let mut areaLines := false
  let mut pathLines := false
  for a in areas do
    match a.getObjVal? "lines" with
    | .ok _ => areaLines := true
    | .error _ => pure ()
    match a.getObjVal? "path" with
    | .ok _ => pathLines := true
    | .error _ => pure ()
  let topLines := match j.getObjVal? "top" with
    | .ok _ => true
    | .error _ => false
  IO.println s!"census area_lines={areaLines} area_path={pathLines} top={topLines}"
  IO.println "weight row uncovered missing=per-file lines"
  IO.println "closure_claim = 0"
  return if areaLines && !pathLines then 0 else 1

def runCycle (pinsPath : String) : IO UInt32 := do
  let pins ← loadPins pinsPath
  let edges := unitEdges pins
  let m := memOf (build edges)
  let mut refused := 0
  let mut okN := 0
  for r in roots do
    let ans := fixpoint sameN maxPlus false m [factN r] (Start.roots [pq r]) 256
    match ans with
    | Ans.refuse n _ =>
      IO.println s!"cycle {r} refuse={n}"
      if n == cycleName then refused := refused + 1
    | Ans.ok p =>
      if cycleSharedAgrees m r p then
        IO.println s!"cycle {r} terminate applied={p.applied}"
        okN := okN + 1
      else
        IO.println s!"cycle {r} refuse=[hyper_shared_mismatch]"
  IO.println s!"cycle roots={roots.size} terminate={okN} unstable={refused}"
  IO.println "28-node call component: SCM_CYCLES lists paths and not edges; pin edges inside the listed set are not that cycle"
  IO.println "critical path on the condensation was not run: no per-file line count"
  IO.println "closure_claim = 0"
  return if okN + refused == roots.size then 0 else 1

def loadMissing (path : String) : IO (Std.HashSet String × Nat × String) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rowsJ ← IO.ofExcept (j.getObjVal? "pin_bad_rows")
  let rows ← IO.ofExcept rowsJ.getArr?
  let mut s : Std.HashSet String := Std.HashSet.empty 64
  let mut first := ""
  for row in rows do
    let m ← IO.ofExcept ((row.getObjVal? "missing").bind Json.getStr?)
    if first == "" then first := m
    s := s.insert m
  return (s, rows.size, first)

def ownersOf (pins : Array Pin) (miss : Std.HashSet String) : List String :=
  pins.foldl (init := []) fun acc p =>
    if p.edges.any (fun t => miss.contains t) then acc ++ [p.q] else acc

def showS (xs : List String) : String :=
  String.intercalate "," xs

/-- Count the actual entries in the production premise index. Duplicate
    targets still cost one application each. -/
def boolBatchSize (es : List (Edge Bool)) : Nat :=
  ((build es).byPrem.map (fun row => row.v.length)).sum

/-- A sufficient roots budget for one root and this exact built graph. -/
def boolRootsFuel (es : List (Edge Bool)) : Nat :=
  1 + (memOf (build es)).seed.length +
    boolBatchSize es * (1 + es.length)

/-- A sufficient delta budget when at most `wakeMax` roots can be woken. -/
def boolDeltaFuel (es : List (Edge Bool)) (wakeMax : Nat) : Nat :=
  1 + boolBatchSize es * (wakeMax + es.length)

/-- One budget covers the full, bare, and subsequent filtered-owner delta
    calls, so their worklist results share the same initial fuel. -/
def boolRunFuel (full bare : List (Edge Bool)) (wakeMax : Nat) : Int :=
  Int.ofNat (max (boolRootsFuel full)
    (max (boolRootsFuel bare) (boolDeltaFuel full wakeMax)))

def runDelta (pinsPath invPath : String) : IO UInt32 := do
  let pins ← loadPins pinsPath
  let (miss, nbad, firstMiss) ← loadMissing invPath
  let owners := ownersOf pins miss
  let keepAll : Std.HashSet String := Std.HashSet.empty 0
  let fullEdges := hyperEdges pins keepAll
  let bareEdges := hyperEdges pins miss
  let fullM := memOf (build fullEdges)
  let bareM := memOf (build bareEdges)
  let fuel := boolRunFuel fullEdges bareEdges owners.length
  let mut fullApps : Int := 0
  let mut deltaApps : Int := 0
  let mut bad := 0
  let mut n := 0
  let mut refusedCalls : Nat := 0
  for r in roots do
    let base0 := [factB r]
    let fullAns := runBool fullM (Start.roots [pq r]) base0 fuel
    let bareAns := runBool bareM (Start.roots [pq r]) base0 fuel
    let reached :=
      match bareAns with
      | Ans.ok p => trueQs p.value
      | Ans.refuse _ p => trueQs p.value
    let wake := owners.filter (fun o => reached.contains o)
    let dAns :=
      match bareAns with
      | Ans.refuse _ _ => bareAns
      | Ans.ok p =>
        runBool fullM (Start.delta (wake.map pq)) p.value fuel
    refusedCalls := refusedCalls + (← logRefusal r "full" fullAns)
    refusedCalls := refusedCalls + (← logRefusal r "bare" bareAns)
    refusedCalls := refusedCalls + (← logRefusal r "delta" dAns)
    let fs := match fullAns with | Ans.ok p => trueQs p.value | Ans.refuse _ p => trueQs p.value
    let ds := match dAns with | Ans.ok p => trueQs p.value | Ans.refuse _ p => trueQs p.value
    let fa := appliedOf fullAns
    let da := appliedOf dAns
    fullApps := fullApps + fa
    deltaApps := deltaApps + da
    let eq := fs == ds
    if !eq then bad := bad + 1
    IO.println s!"delta {r} eq={eq} full_applied={fa} delta_applied={da} full_n={fs.length} delta_n={ds.length}"
    n := n + 1
  let ratio := if fullApps == 0 then 0 else deltaApps * 1000 / fullApps
  IO.println s!"delta roots={n} bad_rows={nbad} owners={owners.length} disagree={bad} refused_calls={refusedCalls} full_applied={fullApps} delta_applied={deltaApps} ratio_milli={ratio}"
  -- Deletion is a full recompute. No incremental deletion.
  let one := roots[1]!
  let mut oneMiss : Std.HashSet String := Std.HashSet.empty 4
  oneMiss := oneMiss.insert firstMiss
  let delEdges := hyperEdges pins oneMiss
  let delM := memOf (build delEdges)
  let del := runBool delM (Start.roots [pq one]) [factB one]
    (Int.ofNat (boolRootsFuel delEdges))
  IO.println s!"deletion root={one} full_recompute applied={appliedOf del} refuse={match del with | Ans.refuse n _ => n | Ans.ok _ => ""}"
  refusedCalls := refusedCalls + (← logRefusal one "deletion" del)
  IO.println "deletion: no incremental deletion claimed; open route is support counts or DRed"
  IO.println "closure_claim = 0"
  return if bad == 0 && refusedCalls == 0 && n == roots.size then 0 else 1

end Hyper.Semiring

def main (args : List String) : IO UInt32 := do
  match args with
  | ["census", path] => Hyper.Semiring.runCensus path
  | ["cycle", pins] => Hyper.Semiring.runCycle pins
  | ["delta", pins, inv] => Hyper.Semiring.runDelta pins inv
  | _ =>
    IO.eprintln "semiring census <inventory> | semiring cycle <pins> | semiring delta <pins> <inventory>"
    return 1
