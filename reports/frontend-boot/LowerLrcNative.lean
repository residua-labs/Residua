import Candidate
import Lean
import RsxLowerCompiler
open Lean

-- The native E4 assembly provides the checked parser and erasure arena.
-- Resolve their exact private names in this harness so the rest can link
-- against its existing olean without re-elaborating the SCM emitter.
local macro "reader%" id:ident : term => do
  let p := Name.num `_private.RsxLowerCompiler 0
  let n := p ++ `Rsx.LowerCode ++ id.getId
  return mkIdentFrom id n
set_option maxHeartbeats 0
namespace Rsx.LowerCode
open Rsx.Lower

/-- The part of a native selection read by the R2 byte-input admission phase.
    Backend layouts and builders are intentionally outside this interface. -/
structure R2NativeSelection where
  refs : List Nat := []

private def staysInline : RsxName → Bool
  | .str .anon s => s == "ite" || s == "dite" || s == "cond" || s.startsWith "match_"
  | .str _ s => s == "casesOn" || s.startsWith "match_"
  | _ => false

-- defs-8 from reports/rsx-lrc/census/E4Policy.part.rsd at cca62c1534.
-- Reuse the checked reader's list indices instead of unfolding Expr.
-- A global's body eta-expanded to the arity of its type, as Lean's compiler gives a declaration the arity of its
-- type (Lean 4.36 src/lean/Lean/Compiler/LCNF/ToDecl.lean:80, `Meta.etaExpand` under the value's lambdas). A body
-- `fun xs => b` whose type, after the xs, puts out more pis once its conclusion is in weak-head normal form
-- (ReaderT, StateT: definitions) becomes `fun xs ys => b ys`: its code then takes the context and the state as
-- parameters instead of returning a closure that waits for them. A body that computes before its lambda
-- (`let m := ..; fun k s => ..`) computes it at each application, as in Lean's compiled code. At most eight pis
-- are taken, and a conclusion is normalized with a fuel of 64 steps.
private def etaCountLams : Rsx.Expr Nat → Nat
  | .lam _ b => etaCountLams b + 1
  | _ => 0

private def etaDropPis : Nat → Rsx.Expr Nat → Option (Rsx.Expr Nat)
  | 0, t => some t
  | n + 1, .pi _ b => etaDropPis n b
  | _, _ => none

private def etaExposed (env : Rsx.ResolvedEnv) : Nat → Rsx.Expr Nat → List (Rsx.Expr Nat)
  | 0, _ => []
  | k + 1, .pi d b => d :: etaExposed env k b
  | k + 1, t =>
    match Rsx.whnfFuel env 64 t with
    | some (.pi d b) => d :: etaExposed env k b
    | _ => []

private def etaUnderLams : Nat → Rsx.Expr Nat → (Rsx.Expr Nat → Rsx.Expr Nat) → Rsx.Expr Nat
  | n + 1, .lam d b, f => .lam d (etaUnderLams n b f)
  | _, b, f => f b

private def etaApps (b : Rsx.Expr Nat) (k : Nat) : Rsx.Expr Nat :=
  (List.range k).foldl (fun acc i => .app acc (.bvar (k - 1 - i))) b

private def etaBody (env : Rsx.ResolvedEnv) (ty body : Rsx.Expr Nat) : Rsx.Expr Nat :=
  let n := etaCountLams body
  match etaDropPis n ty with
  | none => body
  | some rest =>
    let doms := etaExposed env 8 rest
    if doms.isEmpty then body
    else
      let k := doms.length
      etaUnderLams n body fun b => doms.foldr (fun d acc => .lam d acc) (etaApps (Rsx.lift 0 k b) k)

-- The functions inside a body in the same form, as Lean's compiler gives a local function the arity of its type
-- (Lean 4.36 src/lean/Lean/Compiler/LCNF/Simp/Main.lean, `FunDecl.etaExpand`): in `bind x (fun a => b)` at a
-- `ReaderT` over a `StateT`, `fun a => b` takes the context and the state too. A lambda's type is the one its place
-- asks for: the domain of the function it is an argument of (`etaFn`), the written type of a let, or the
-- codomain of the lambda around it. At most sixteen pis are taken. A place whose type is not known this way leaves
-- its lambda as it is, and an application of a theorem is a proof, whose code is none.
private def etaExposedIn (env : Rsx.ResolvedEnv) : Nat → Rsx.LCtx → Rsx.Expr Nat → List (Rsx.Expr Nat)
  | 0, _, _ => []
  | k + 1, ctx, t =>
    match whnfCtx env ctx 64 t with
    | .pi d b => d :: etaExposedIn env k (.assumption d :: ctx) b
    | _ => []

private def etaHead : Rsx.Expr Nat → Rsx.Expr Nat
  | .app f _ => etaHead f
  | e => e

private def etaTakesType : Rsx.Expr Nat → Bool
  | .lam _ _ => true
  | .letE _ _ b => etaTakesType b
  | _ => false

mutual
-- `want`: the type the place of the term asks for, where it is known
private def etaTerm (env : Rsx.ResolvedEnv) : Nat → Rsx.LCtx → Option (Rsx.Expr Nat) → Rsx.Expr Nat → Rsx.Expr Nat
  | 0, _, _, e => e
  | fuel + 1, ctx, want, .lam d b =>
    let cod : Option (Rsx.Expr Nat) := want.bind fun t =>
      match whnfCtx env ctx 64 t with
      | .pi _ c => some c
      | _ => none
    let inner := .assumption d :: ctx
    let b' := etaTerm env fuel inner cod b
    let doms := match b, cod with
      | .lam _ _, _ => []
      | _, some c => etaExposedIn env 16 inner c
      | _, none => []
    if doms.isEmpty then .lam d b'
    else
      let k := doms.length
      .lam d (doms.foldr (fun d acc => .lam d acc) (etaApps (Rsx.lift 0 k b') k))
  | fuel + 1, ctx, want, .letE t v b =>
    .letE t (etaTerm env fuel ctx (some t) v)
      (etaTerm env fuel (.letBinding t v :: ctx) (if etaTakesType b then want.map (Rsx.lift 0 1) else none) b)
  | fuel + 1, ctx, _, .app f a =>
    let proof : Bool := match etaHead f with
      | .const r _ => (env.members r).any fun m => match m.mclass with
        | .theoremM => true
        | _ => false
      | _ => false
    if proof then .app f a else (etaFn env fuel ctx (.app f a)).1
  | _ + 1, _, _, e => e

-- a term in function position, with its type where that is known
private def etaFn (env : Rsx.ResolvedEnv) : Nat → Rsx.LCtx → Rsx.Expr Nat →
    Rsx.Expr Nat × Thunk (Option (Rsx.Expr Nat))
  | 0, _, e => (e, Thunk.pure none)
  | fuel + 1, ctx, .app f a =>
    let (f', ty) := etaFn env fuel ctx f
    let pi : Thunk (Option (Rsx.Expr Nat × Rsx.Expr Nat)) := Thunk.mk fun _ =>
      ty.get.bind fun t => match whnfCtx env ctx 64 t with
        | .pi d c => some (d, c)
        | _ => none
    let a' := etaTerm env fuel ctx (if etaTakesType a then pi.get.map (·.1) else none) a
    (.app f' a', Thunk.mk fun _ => pi.get.map fun (_, c) => (reader% instantiateForErasureArena) a c 0)
  | _ + 1, ctx, .bvar i => (.bvar i, Thunk.mk fun _ => Rsx.lookupType ctx i)
  | _ + 1, _, .const r ls =>
    (.const r ls, Thunk.mk fun _ => (env.members r).map fun m => Rsx.instantiateLevels ls m.mtype)
  | fuel + 1, ctx, e => (etaTerm env fuel ctx none e, Thunk.pure none)
end

private def etaRows (env : Rsx.ResolvedEnv) (globals : BucketMap Nat Nat)
    (bodies : PArray (Nat × Rsx.Expr Nat)) : PArray (Nat × Rsx.Expr Nat) :=
  globals.buckets.foldl (fun acc bucket => bucket.foldl (fun acc (r, i) =>
    match env.members r, acc.get? i with
    | some m, some (lv, body) =>
      acc.setD i (lv, etaTerm env 65536 [] (some m.mtype) (etaBody env m.mtype body))
    | _, _ => acc) acc) bodies

private def pushChildLists (refs : PArray (reader% RsxbRef)) :
    Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | rem + 1, k, acc =>
      let acc1 := match refs.get? k with
        | some ((reader% RsxbRef.list) j) => j :: acc
        | _ => acc
      pushChildLists refs rem (k + 1) acc1

private def inspectBodyGo (d : (reader% RsxbDecoded)) (isRecursor : Nat → Bool)
    (owner : Nat) : Nat → List Nat → BucketMap Nat Unit → Bool → Bool → Bool × Bool × Nat
  | 0, _, seen, self, recursor => (self, recursor, seen.size)
  | _, [], seen, self, recursor => (self, recursor, seen.size)
  | fuel + 1, li :: rest, seen, self, recursor =>
      if (seen.find? li).isSome then
        inspectBodyGo d isRecursor owner fuel rest seen self recursor
      else match ((reader% RsxbDecoded.lists) d).get? li with
      | none => inspectBodyGo d isRecursor owner fuel rest seen self recursor
      | some refs =>
          let seen1 := seen.insert li ()
          let tag := (refs.get? 0).bind ((reader% RsxbDecoded.atomOf) d)
          if tag == some "const" then
            match (refs.get? 1).bind ((reader% RsxbDecoded.natOf) d) with
            | some r => inspectBodyGo d isRecursor owner fuel rest seen1 (self || r == owner) (recursor || isRecursor r)
            | none => inspectBodyGo d isRecursor owner fuel rest seen1 self recursor
          else if tag == some "app" || tag == some "lam" || tag == some "pi" || tag == some "letE" then
            let pending1 := if refs.size > 1 then pushChildLists refs (refs.size - 1) 1 rest else rest
            inspectBodyGo d isRecursor owner fuel pending1 seen1 self recursor
          else
            inspectBodyGo d isRecursor owner fuel rest seen1 self recursor

private def inspectBody (d : (reader% RsxbDecoded)) (isRecursor : Nat → Bool)
    (owner start : Nat) : Bool × Bool × Nat :=
  inspectBodyGo d isRecursor owner (((reader% RsxbDecoded.lists) d).size * 4 + 16) [start] {} false false

private def bodyFacts (d : (reader% RsxbDecoded)) (isRecursor : Nat → Bool) (owner : Nat)
    (member : (reader% RsxbRef)) : Bool × Bool × Nat :=
  match member with
  | (reader% RsxbRef.atom) _ => (false, false, 0)
  | (reader% RsxbRef.list) li =>
    match ((reader% RsxbDecoded.lists) d).get? li with
    | some refs =>
      -- The checked member has a body, which is its final reference.
      match refs.get? (refs.size - 1) with
      | some ((reader% RsxbRef.list) start) => inspectBody d isRecursor owner start
      | _ => (false, false, 1)
    | none => (false, false, 0)

abbrev NativeBuilder := Nat → LowerLrc.Layout → Except String (List Lrc.Decl × List (Nat × Nat))

structure NativeLayout where
  firstCtors : List Nat := []
  ctors : List Nat := []
  carrierCases : List Nat := []
  -- semantics/Rsx/LowerLrc.rsd `Layout.words`
  words : Bool := false
  -- semantics/Rsx/LowerLrc.rsd `Layout.ints`: (Int.ofNat, Int.negSucc)
  ints : Option (Nat × Nat) := none
  -- The families whose cells the runtime's layout, a native or a host reads or builds, each by its own member or by
  -- one of its constructors, beside those of `firstCtors` and of the ABI's constructors. Every other structure with
  -- one kept field is represented by that field (semantics/Rsx/LowerLrc.rsd `oneFieldFamilies`); `build` then links
  -- it. none: every structure has a cell.
  cells : Option (List Nat) := none
  -- structures that are represented by their one kept field whether or not a live `case` names them
  oneField : List LowerLrc.OneField := []
  -- semantics/Rsx/LowerLrc.rsd `Layout.textLiterals`, for a String in a form of its own
  textLiterals : Option LowerLrc.TextLiterals := none
  build : NativeBuilder := fun _ _ => pure ([], [])

/-- A String in a form of its own: the family and its constructor, Lean's functions of Strings that are natives under that
form, and `NativeSelection.prepare` with it. -/
structure TextSelection where
  string : Nat × Nat
  refs : List Nat
  prepare : List Nat → Except String NativeLayout

structure NativeSelection where
  refs : List Nat := []
  masks : List (Nat × List Bool) := []
  -- A selection may offer a fixed alternate mask for a Nat-indexed array
  -- declaration. The resolved telescope must still pass the full guard.
  natArrayMask : Nat → List (Rsx.Expr Nat) → Except String (Option (List Bool)) :=
    fun _ _ => pure none
  prepare : List Nat → Except String NativeLayout := fun _ => pure {}
  -- `forRoots` puts this form in, and with it what each root's entry converts (semantics/Rsx/LowerLrc.rsd `RootText`): the
  -- host writes and reads the cell of the constructor. The selection as it stands carries a String as that cell.
  text : Option TextSelection := none
  rootText : Option LowerLrc.RootText := none

/-- The selection for a program with these roots, each a member and its number of inputs. -/
def NativeSelection.forRoots (native : NativeSelection) (env : Rsx.ResolvedEnv) (r2 : R2Env)
    (roots : List (Nat × Nat)) : NativeSelection :=
  match native.text.bind fun text => (LowerLrc.rootText? env r2 text.string roots).map (text, ·) with
  | some (text, rootText) =>
    { native with refs := native.refs ++ text.refs, prepare := text.prepare, rootText := some rootText }
  | none => native

private abbrev RawGlobalRows := BucketMap Nat Nat × PArray (Nat × Rsx.Expr Nat)

private def extendRawGlobalAt (r2 : R2Env) (env : Rsx.ResolvedEnv)
    (kernelArr : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (d : (reader% RsxbDecoded)) (rootRefs : PArray (reader% RsxbRef))
    (isRecursor : Nat → Bool) (r : Nat) (rows : RawGlobalRows) : RawGlobalRows :=
  if let (some (some id, m), some member) := (kernelArr.get? r, rootRefs.get? (r + 1)) then
    if m.mclass == .definitionM && (rows.1.find? r).isNone && !staysInline id.name &&
        !r2.isRigidPrim r && !r2.isInlineRef r then
      if let some body := m.body then
        let (self, recursor, size) := bodyFacts d isRecursor r member
        if self || (size >= 8 && !recursor &&
            !irrelevantR2 env r2 m.arity [] (.const r ((List.range m.arity).map .param))) then
          (rows.1.insert r rows.2.size, rows.2.push (m.arity, body))
        else rows
      else rows
    else rows
  else rows

private def extendRawGlobals (r2 : R2Env) (env : Rsx.ResolvedEnv) (count : Nat)
    (kernelArr : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (binary : Option ((reader% RsxbDecoded) × PArray (reader% RsxbRef)))
    (bst : (reader% BindingsState)) : RawGlobalRows := Id.run do
  let mut rows := ((reader% BindingsState.globalOfRef) bst, (reader% BindingsState.rawGlobals) bst)
  if let some (d, rootRefs) := binary then
    let isRecursor := fun r => (env.members r).any (fun m => m.mclass == .recursorM)
    for r in [:count] do
      rows := extendRawGlobalAt r2 env kernelArr d rootRefs isRecursor r rows
  return rows

private abbrev NativeKernelRows :=
  Nat × PArray (Option RsxIdentity × Rsx.CheckedMember) × BucketMap RsxName Nat ×
    Option ((reader% RsxbDecoded) × PArray (reader% RsxbRef))

private def readNativeKernel (rsxArr : PArray Nat) (requireBinary : Bool) :
    Except String NativeKernelRows := do
  if (reader% hasRsxbMagic) rsxArr then do
    let d ← (reader% rsxbDecodeTable) rsxArr
    let (reader% RsxbRef.list) rootIdx := ((reader% RsxbDecoded.root) d) | .error "[rsx_env_shape]"
    let some rootRefs := ((reader% RsxbDecoded.lists) d).get? rootIdx | .error "[rsx_env_shape]"
    unless rootRefs.size ≥ 1 && (rootRefs.get? 0).bind ((reader% RsxbDecoded.atomOf) d) == some "env" do
      .error "[rsx_env_shape]"
    let mCount := rootRefs.size - 1
    let (kArr, seen) ← (reader% readRsxbKernelMembersGo) d rootRefs mCount 0 {} {}
    .ok (mCount, kArr, seen, some (d, rootRefs))
  else do
    if requireBinary then .error "[rsxb_header]"
    let envSx ← (reader% sxParseNatArray) rsxArr
    let .list (.atom "env" :: rawMembers) := envSx | .error "[rsx_env_shape]"
    let rawArr := PArray.ofList rawMembers
    let (kArr, seen) ← (reader% readSxKernelMembersGo) rawArr rawArr.size 0 {} {}
    .ok (rawArr.size, kArr, seen, none)

private def readNativeBindings (bindArr : PArray Nat) (count : Nat)
    (kernelArr : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (seenNames : BucketMap RsxName Nat) : Except String (reader% BindingsState) := do
  if (reader% hasRsxbMagic) bindArr then do
    let bd ← (reader% rsxbDecodeTable) bindArr
    let (reader% RsxbRef.list) bRootIdx := ((reader% RsxbDecoded.root) bd) | .error "[bindings_shape]"
    let some bRefs := ((reader% RsxbDecoded.lists) bd).get? bRootIdx | .error "[bindings_shape]"
    unless bRefs.size ≥ 1 && (bRefs.get? 0).bind ((reader% RsxbDecoded.atomOf) bd) == some "bindings" do
      .error "[bindings_shape]"
    (reader% foldRangeE) (bRefs.size - 1) ((reader% BindingsState.mk) seenNames {} {} {} none none [] [] {}) fun k acc => do
      let some itemRef := bRefs.get? (k + 1) | .error "[bindings_shape]"
      (reader% applyRsxbBindingItem) bd count kernelArr itemRef acc
  else do
    let bindSx ← (reader% sxParseNatArray) bindArr
    let .list (.atom "bindings" :: items) := bindSx | .error "[bindings_shape]"
    let itemArr := PArray.ofList items
    (reader% foldRangeE) itemArr.size ((reader% BindingsState.mk) seenNames {} {} {} none none [] [] {}) fun k acc => do
      let some item := itemArr.get? k | .error "[bindings_shape]"
      (reader% applySxBindingItem) count kernelArr item acc

/-- The decoded objects produced by the byte entry's execution-admission
    phase.  They are private implementation data; the byte entry exposes only
    its packed result or one of the public admission refusal names. -/
private structure CanonicalExecInput where
  count : Nat
  kernelArr : PArray (Option RsxIdentity × Rsx.CheckedMember)
  names : BucketMap RsxName Nat
  binary : Option ((reader% RsxbDecoded) × PArray (reader% RsxbRef))
  bindings : (reader% BindingsState)
  r2 : R2Env
  env : Rsx.ResolvedEnv
  native : R2NativeSelection
  globals : BucketMap Nat Nat
  rawGlobals : PArray (Nat × Rsx.Expr Nat)

/-- The non-process specialization of execution-input admission.  This is the
    route of `compileRsxWasm`; keeping it before the process-binding machinery
    lets the proof slice reason about exactly the byte entry it uses. -/
private def readCanonicalExecInputNoProc (rsxBytes bindingsBytes : PackedBytes)
    (select : (RsxName → Option Nat) → R2NativeSelection := fun _ => {}) :
    Except String CanonicalExecInput := do
  let loaded ← readNativeKernel rsxBytes.toNatArray true
  let (count, kernelArr, seenNames, binary) := loaded
  let bst ← readNativeBindings bindingsBytes.toNatArray count kernelArr seenNames

  let _ ← (if ((reader% BindingsState.roots) bst).isEmpty then
    .error "[bindings_no_roots]" else pure ())

  let env : Rsx.ResolvedEnv := ⟨fun r =>
    if r < count then (kernelArr.get? r).map Prod.snd
    else ((reader% BindingsState.extMembers) bst).find? r⟩
  let casesRules := extractCasesRules env ((reader% BindingsState.caseRecRefs) bst)
  let _ ← (if casesRules.length == ((reader% BindingsState.caseRecRefs) bst).length then
    pure () else .error "[binding_cases_extract]")
  let resolve := fun name => seenNames.find? name
  let native := select resolve
  let r2 : R2Env := {
    lit := ((reader% BindingsState.litOpt) bst),
    casesRules := casesRules,
    inlineRefs := ((reader% BindingsState.inlineRefs) bst),
    extern := ((reader% BindingsState.externOpt) bst),
    nativeRefs := native.refs }
  let (globals, bodies) := extendRawGlobals r2 env count kernelArr binary bst
  let bodies := etaRows env globals bodies
  let _ ← (reader% validateCanonicalExecRawBodies) bodies
  let _ ← (reader% validateCanonicalExecReferenceOrderOf) binary kernelArr (fun r => ((reader% BindingsState.globalOfRef) bst).find? r)
  pure ⟨count, kernelArr, seenNames, binary, bst, r2, env, native, globals, bodies⟩

def validateCanonicalExecInputNoProc (rsxBytes bindingsBytes : PackedBytes)
    (select : (RsxName → Option Nat) → R2NativeSelection := fun _ => {}) : Except String Unit :=
  (readCanonicalExecInputNoProc rsxBytes bindingsBytes select).map fun _ => ()

private inductive ProcOperation where
  | clock | clockMillis | getenv | sourceMetadata | sourceHandleOpen | sourceHandleRead | outputMkdir | realPath
  | outputHandleWrite | outputHandlePutStr | handleFlush | outputHandleTryLock | outputHandleUnlock | outputHandleLock
  | sourceHandleLine
  | stdioStdout | stdioStderr
  | removeFile | rename | removeDir
  | processSpawn | processWait | processTryWait | processKill | processTakeStdin
  | sourceReadDir
  | appPath | currentDir | processPid
  deriving BEq

private def ProcOperation.declName : ProcOperation → RsxName
  | .clock => .str (.str .anon "IO") "monoNanosNow"
  | .clockMillis => .str (.str .anon "IO") "monoMsNow"
  | .appPath => .str (.str .anon "IO") "appPath"
  | .currentDir => .str (.str .anon "IO") "currentDir"
  | .processPid => ["IO", "Process", "getPID"].foldl RsxName.str .anon
  | .getenv => .str (.str .anon "IO") "getEnv"
  | .sourceMetadata => ["System", "FilePath", "metadata"].foldl RsxName.str .anon
  | .sourceReadDir => ["System", "FilePath", "readDir"].foldl RsxName.str .anon
  | .sourceHandleOpen => ["IO", "FS", "Handle", "mk"].foldl RsxName.str .anon
  | .sourceHandleRead => ["IO", "FS", "Handle", "read"].foldl RsxName.str .anon
  | .sourceHandleLine => ["IO", "FS", "Handle", "getLine"].foldl RsxName.str .anon
  | .outputMkdir => ["IO", "FS", "createDir"].foldl RsxName.str .anon
  | .removeFile => ["IO", "FS", "removeFile"].foldl RsxName.str .anon
  | .rename => ["IO", "FS", "rename"].foldl RsxName.str .anon
  | .removeDir => ["IO", "FS", "removeDir"].foldl RsxName.str .anon
  | .realPath => ["IO", "FS", "realPath"].foldl RsxName.str .anon
  | .outputHandleWrite => ["IO", "FS", "Handle", "write"].foldl RsxName.str .anon
  | .outputHandlePutStr => ["IO", "FS", "Handle", "putStr"].foldl RsxName.str .anon
  | .handleFlush => ["IO", "FS", "Handle", "flush"].foldl RsxName.str .anon
  | .outputHandleTryLock => ["IO", "FS", "Handle", "tryLock"].foldl RsxName.str .anon
  | .outputHandleUnlock => ["IO", "FS", "Handle", "unlock"].foldl RsxName.str .anon
  | .outputHandleLock => ["IO", "FS", "Handle", "lock"].foldl RsxName.str .anon
  | .stdioStdout => ["IO", "getStdout"].foldl RsxName.str .anon
  | .stdioStderr => ["IO", "getStderr"].foldl RsxName.str .anon
  | .processSpawn => ["IO", "Process", "spawn"].foldl RsxName.str .anon
  | .processWait => ["IO", "Process", "Child", "wait"].foldl RsxName.str .anon
  | .processTryWait => ["IO", "Process", "Child", "tryWait"].foldl RsxName.str .anon
  | .processKill => ["IO", "Process", "Child", "kill"].foldl RsxName.str .anon
  | .processTakeStdin => ["IO", "Process", "Child", "takeStdin"].foldl RsxName.str .anon

private def ProcOperation.args : ProcOperation → List (List String)
  | .clock | .clockMillis | .appPath | .currentDir | .processPid => []
  | .getenv => [["String"]]
  | .sourceMetadata | .sourceReadDir | .outputMkdir | .realPath | .removeFile | .removeDir =>
    [["System", "FilePath"]]
  | .rename => [["System", "FilePath"], ["System", "FilePath"]]
  | .sourceHandleOpen => [["System", "FilePath"], ["IO", "FS", "Mode"]]
  | .sourceHandleRead => [["IO", "FS", "Handle"], ["USize"]]
  | .sourceHandleLine => [["IO", "FS", "Handle"]]
  | .outputHandleWrite => [["IO", "FS", "Handle"], ["ByteArray"]]
  | .outputHandlePutStr => [["IO", "FS", "Handle"], ["String"]]
  | .handleFlush | .outputHandleUnlock => [["IO", "FS", "Handle"]]
  | .outputHandleTryLock | .outputHandleLock => [["IO", "FS", "Handle"], ["Bool"]]
  | .stdioStdout | .stdioStderr => []
  | .processSpawn => [["IO", "Process", "SpawnArgs"]]
  | .processWait | .processTryWait | .processKill | .processTakeStdin =>
    [["IO", "Process", "StdioConfig"], ["IO", "Process", "Child"]]

private def ProcOperation.writesHandle (op : ProcOperation) : Bool :=
  op == .outputHandleWrite || op == .outputHandlePutStr

private def ProcOperation.isOutputLock (op : ProcOperation) : Bool :=
  op == .outputHandleTryLock || op == .outputHandleUnlock || op == .outputHandleLock

private def ProcOperation.isHandle (op : ProcOperation) : Bool :=
  op == .sourceHandleOpen || op == .sourceHandleRead || op == .sourceHandleLine ||
    op.writesHandle || op == .handleFlush || op.isOutputLock

private def ProcOperation.isProcess : ProcOperation → Bool
  | .processSpawn | .processWait | .processTryWait | .processKill | .processTakeStdin => true
  | _ => false

private def ProcOperation.pathUnit (op : ProcOperation) : Bool :=
  op == .outputMkdir || op == .removeFile || op == .rename || op == .removeDir

private def ProcOperation.usesFileError (op : ProcOperation) : Bool :=
  op == .sourceMetadata || op.isHandle || op == .realPath || op.pathUnit ||
    op == .sourceReadDir || op.isProcess

private def ProcOperation.returnsIO (op : ProcOperation) : Bool :=
  op.usesFileError || op == .appPath || op == .currentDir

private def ProcOperation.isStdio (op : ProcOperation) : Bool :=
  op == .stdioStdout || op == .stdioStderr

private def ProcOperation.fileSlot : ProcOperation → Int
  | .sourceMetadata => 7
  | .sourceHandleOpen => 8
  | .sourceHandleRead => 9
  | .sourceHandleLine => 19
  | .outputMkdir => 11
  | .outputHandleWrite => 12
  | .outputHandlePutStr => 13
  | .realPath => 15
  | .handleFlush => 16
  | .outputHandleTryLock => 23
  | .outputHandleUnlock => 30
  | .outputHandleLock => 32
  | .removeFile => 17
  | .rename => 20
  | .removeDir => 21
  | .processSpawn => 24
  | .processWait => 25
  | .processTryWait => 26
  | .processKill => 27
  | .processTakeStdin => 28
  | .sourceReadDir => 29
  | _ => 0

private def procTypeRef (resolve : RsxName → Option Nat) (name : List String) : Except String Nat :=
  match resolve (name.foldl RsxName.str .anon) with
  | some ref => .ok ref
  | none => .error "[binding_proc_type]"

private def ProcOperation.valueType (op : ProcOperation) (resolve : RsxName → Option Nat)
    (underWorld : Nat := 0) :
    Except String (Rsx.Expr Nat) := do
  match op with
  | .clock | .clockMillis =>
    let nat ← procTypeRef resolve ["Nat"]
    return .const nat []
  | .getenv =>
    let string ← procTypeRef resolve ["String"]
    let option ← procTypeRef resolve ["Option"]
    return .app (.const option [.zero]) (.const string [])
  | .sourceMetadata =>
    return .const (← procTypeRef resolve ["IO", "FS", "Metadata"]) []
  | .sourceReadDir =>
    let array ← procTypeRef resolve ["Array"]
    let entry ← procTypeRef resolve ["IO", "FS", "DirEntry"]
    return .app (.const array [.zero]) (.const entry [])
  | .realPath | .appPath | .currentDir =>
    return .const (← procTypeRef resolve ["System", "FilePath"]) []
  | .sourceHandleOpen =>
    return .const (← procTypeRef resolve ["IO", "FS", "Handle"]) []
  | .sourceHandleRead =>
    return .const (← procTypeRef resolve ["ByteArray"]) []
  | .sourceHandleLine =>
    return .const (← procTypeRef resolve ["String"]) []
  | .outputHandleTryLock =>
    return .const (← procTypeRef resolve ["Bool"]) []
  | .outputMkdir | .outputHandleWrite | .outputHandlePutStr | .handleFlush | .outputHandleUnlock
  | .outputHandleLock | .removeFile | .rename | .removeDir =>
    return .const (← procTypeRef resolve ["Unit"]) []
  | .stdioStdout | .stdioStderr =>
    return .const (← procTypeRef resolve ["IO", "FS", "Stream"]) []
  | .processSpawn => do
    let child ← procTypeRef resolve ["IO", "Process", "Child"]
    let config ← procTypeRef resolve ["IO", "Process", "SpawnArgs", "toStdioConfig"]
    return .app (.const child []) (.app (.const config []) (.bvar underWorld))
  | .processWait | .processPid =>
    return .const (← procTypeRef resolve ["UInt32"]) []
  | .processTryWait =>
    let code ← procTypeRef resolve ["UInt32"]
    let option ← procTypeRef resolve ["Option"]
    return .app (.const option [.zero]) (.const code [])
  | .processKill =>
    return .const (← procTypeRef resolve ["Unit"]) []
  | .processTakeStdin => do
    let cref (name : List String) : Except String (Rsx.Expr Nat) :=
      return .const (← procTypeRef resolve name) []
    let cfg : Rsx.Expr Nat := .bvar (underWorld + 1)
    let stdin := .app (← cref ["IO", "Process", "StdioConfig", "stdin"]) cfg
    let stdout := .app (← cref ["IO", "Process", "StdioConfig", "stdout"]) cfg
    let stderr := .app (← cref ["IO", "Process", "StdioConfig", "stderr"]) cfg
    let handle := .app (← cref ["IO", "Process", "Stdio", "toHandleType"]) stdin
    let noStdin := .app (.app (.app (← cref ["IO", "Process", "StdioConfig", "mk"])
      (← cref ["IO", "Process", "Stdio", "null"])) stdout) stderr
    let child := .app (← cref ["IO", "Process", "Child"]) noStdin
    let prod ← procTypeRef resolve ["Prod"]
    return .app (.app (.const prod [.zero, .zero]) handle) child

private def readProcRef (op : ProcOperation) (d : (reader% RsxbDecoded)) (item : (reader% RsxbRef))
    (kernel : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (names : BucketMap RsxName Nat) : Except String Nat := do
  let (ref, rowId, row, _) ← ((reader% RsxbDecoded.memberOf) d) item
  let some (some owner, member) := kernel.get? ref | throw "[binding_proc_identity]"
  unless decide (rowId = some owner) && owner.name == op.declName && names.find? op.declName == some ref do
    throw "[binding_proc_identity]"
  let io ← procTypeRef names.find? [if op.returnsIO then "IO" else "BaseIO"]
  let result : Rsx.Expr Nat := .app (.const io []) (← op.valueType names.find?)
  let args ← op.args.mapM fun key => do
    let arg : Rsx.Expr Nat := .const (← procTypeRef names.find? key) []
    if (op == .outputHandleTryLock || op == .outputHandleLock) && key == ["Bool"] then
      let defaultArg ← procTypeRef names.find? ["optParam"]
      let exclusive ← procTypeRef names.find? ["Bool", "true"]
      return .app (.app (.const defaultArg [.succ .zero]) arg) (.const exclusive [])
    return if key == ["IO", "Process", "Child"] then .app arg (.bvar 0) else arg
  let expected := args.foldr Rsx.Expr.pi result
  unless member.mclass == .opaqueM && row.mclass == .opaqueM && member.arity == 0 &&
      row.arity == 0 && owner.levelParams.isEmpty && row.body.isNone &&
      decide (row.mtype = member.mtype) && decide (member.mtype = expected) do
    throw "[binding_proc_type]"
  return ref

private def applyNativeProcBindingItem (d : (reader% RsxbDecoded)) (count : Nat)
    (kernel : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (names : BucketMap RsxName Nat) (item : (reader% RsxbRef))
    (input : (reader% BindingsState) × List (ProcOperation × Nat)) :
    Except String ((reader% BindingsState) × List (ProcOperation × Nat)) := do
  let (state, procRefs) := input
  let atom := (reader% RsxbDecoded.atomOf) d
  if let (reader% RsxbRef.list) i := item then
    if let some row := ((reader% RsxbDecoded.lists) d).get? i then
      if (row.get? 0).bind atom == some "exec_proc" then
        unless row.size == 3 do throw "[binding_proc_operation]"
        let op ← match (row.get? 1).bind atom with
          | some "clock_mono_nanos" => pure ProcOperation.clock
          | some "clock_mono_millis" => pure ProcOperation.clockMillis
          | some "app_path" => pure ProcOperation.appPath
          | some "current_dir" => pure ProcOperation.currentDir
          | some "process_get_pid" => pure ProcOperation.processPid
          | some "getenv" => pure ProcOperation.getenv
          | some "source_metadata" => pure ProcOperation.sourceMetadata
          | some "source_read_dir" => pure ProcOperation.sourceReadDir
          | some "realpath" => pure ProcOperation.realPath
          | some "source_handle_open" => pure ProcOperation.sourceHandleOpen
          | some "source_handle_read" => pure ProcOperation.sourceHandleRead
          | some "source_handle_line" => pure ProcOperation.sourceHandleLine
          | some "output_mkdir" => pure ProcOperation.outputMkdir
          | some "remove_file" => pure ProcOperation.removeFile
          | some "remove_dir" => pure ProcOperation.removeDir
          | some "rename" => pure ProcOperation.rename
          | some "output_handle_write" => pure ProcOperation.outputHandleWrite
          | some "output_handle_put_str" => pure ProcOperation.outputHandlePutStr
          | some "handle_flush" => pure ProcOperation.handleFlush
          | some "output_handle_try_lock" => pure ProcOperation.outputHandleTryLock
          | some "output_handle_unlock" => pure ProcOperation.outputHandleUnlock
          | some "output_handle_lock" => pure ProcOperation.outputHandleLock
          | some "stdio_stdout" => pure ProcOperation.stdioStdout
          | some "stdio_stderr" => pure ProcOperation.stdioStderr
          | some "process_spawn" => pure ProcOperation.processSpawn
          | some "process_wait" => pure ProcOperation.processWait
          | some "process_try_wait" => pure ProcOperation.processTryWait
          | some "process_kill" => pure ProcOperation.processKill
          | some "process_take_stdin" => pure ProcOperation.processTakeStdin
          | _ => throw "[binding_proc_operation]"
        if procRefs.any (·.1 == op) then throw "[binding_proc_duplicate]"
        let some member := row.get? 2 | throw "[binding_proc_identity]"
        return (state, (op, ← readProcRef op d member kernel names) :: procRefs)
  return (← (reader% applyRsxbBindingItem) d count kernel item state, procRefs)

private def readNativeProcBindings (bindArr : PArray Nat) (count : Nat)
    (kernel : PArray (Option RsxIdentity × Rsx.CheckedMember))
    (names : BucketMap RsxName Nat) :
    Except String ((reader% BindingsState) × List (ProcOperation × Nat)) := do
  let d ← (reader% rsxbDecodeTable) bindArr
  let (reader% RsxbRef.list) root := ((reader% RsxbDecoded.root) d) | throw "[bindings_shape]"
  let some refs := ((reader% RsxbDecoded.lists) d).get? root | throw "[bindings_shape]"
  let atom := (reader% RsxbDecoded.atomOf) d
  unless refs.size ≥ 1 && (refs.get? 0).bind atom == some "bindings" do throw "[bindings_shape]"
  let ordinary := (reader% BindingsState.mk) names {} {} {} none none [] [] {}
  (reader% foldRangeE) (refs.size - 1) (ordinary, []) fun k state => do
    let some item := refs.get? (k + 1) | .error "[bindings_shape]"
    applyNativeProcBindingItem d count kernel names item state

private def renderRsxName : RsxName → String
  | .anon => ""
  | .str .anon s => s
  | .str p s => renderRsxName p ++ "." ++ s
  | .num .anon n => toString n
  | .num p n => renderRsxName p ++ "." ++ toString n

-- BEGIN IO9 RESULT ABI
inductive ProcResultFamily where
  | estate
  | est
  | st
  deriving DecidableEq, Repr

def ProcResultFamily.name : ProcResultFamily → List String
  | .estate => ["EStateM", "Result"]
  | .est => ["EST", "Out"]
  | .st => ["ST", "Out"]

def ProcResultFamily.ctors (f : ProcResultFamily) : List String × Option (List String) :=
  match f with
  | .st => (f.name ++ ["mk"], none)
  | .estate | .est => (f.name ++ ["ok"], some (f.name ++ ["error"]))

def procFamilyOf (resolve : List String → Option Nat) (returnsIO : Bool) (family : Nat) :
    Option ProcResultFamily :=
  match resolve ProcResultFamily.estate.name == some family,
        resolve ProcResultFamily.est.name == some family,
        resolve ProcResultFamily.st.name == some family with
  | true, false, false => some .estate
  | false, true, false => if returnsIO then some .est else none
  | false, false, true => if returnsIO then none else some .st
  | _, _, _ => none
-- END IO9 RESULT ABI

private structure ProcResultLayout where
  family : ProcResultFamily
  ok : Nat

-- The head after reducing IO or BaseIO determines both constructor names.
-- An unrelated result with the same number of fields is not an IO result.
private def procResultLayout (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat)
    (nameOf : Nat → Option RsxName) (returnsIO : Bool) (ctx : Rsx.LCtx)
    (typ value : Rsx.Expr Nat) : Except String ProcResultLayout := do
  let pick := fun key : List String => resolve (key.foldl RsxName.str .anon)
  let .pi world result := whnfCtx env ctx 48 typ | throw "[binding_proc_result] expected world"
  let (.const family _, args) := Rsx.appsSpine (whnfCtx env (.assumption world :: ctx) 48 result)
    | throw "[binding_proc_result] expected result family"
  let some kind := procFamilyOf pick returnsIO family
    | throw s!"[binding_proc_result] {(nameOf family).map renderRsxName |>.getD (toString family)}"
  unless args.getLast?.any (fun arg => decide (arg = value)) do throw "[binding_proc_result] value"
  let some ok := pick kind.ctors.1 | throw "[binding_proc_result] success constructor"
  unless (env.members ok).any (·.mclass == .constructorM) do throw "[binding_proc_result] success type"
  return ⟨kind, ok⟩

private def procResultCtor (op : ProcOperation) (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat)
    (nameOf : Nat → Option RsxName) (ref : Nat) : Except String ProcResultLayout := do
  let some member := env.members ref | throw "[binding_proc_type]"
  let mut ctx : Rsx.LCtx := []
  let mut typ := member.mtype
  for _ in op.args do
    let .pi arg result := typ | throw "[binding_proc_type]"
    ctx := .assumption arg :: ctx
    typ := result
  procResultLayout env resolve nameOf op.returnsIO ctx typ (← op.valueType resolve 1)

private def procErrorCtor (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat)
    (family : ProcResultFamily) : Except String Nat := do
  let some name := family.ctors.2 | throw "[binding_proc_result] no error constructor"
  let ref ← procTypeRef resolve name
  unless (env.members ref).any (·.mclass == .constructorM) do throw "[binding_proc_result] error type"
  return ref

private structure ProcStringLayout where
  name : List String
  ctor : Nat
  bytes : Bool
  required : List (Nat × Nat)

-- String.ofByteArray takes a proof of valid UTF-8. Only the ByteArray survives erasure.
-- A definition named String.mk in the newer library is not a constructor.
private def procStringLayout (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat) :
    Except String ProcStringLayout := do
  let pick := fun parts : List String => resolve (parts.foldl RsxName.str .anon)
  let find := fun name => (procTypeRef resolve name).mapError (fun _ => "[binding_proc_string_type]")
  let string ← find ["String"]
  let name := ["String", "ofByteArray"]
  if let some ctor := pick name then
    let some mk := env.members ctor | throw "[binding_proc_string_type]"
    let bytes ← find ["ByteArray"]
    let valid ← find ["ByteArray", "IsValidUTF8"]
    let str : Rsx.Expr Nat := .pi (.const bytes [])
      (.pi (.app (.const valid []) (.bvar 0)) (.const string []))
    unless mk.mclass == .constructorM && decide (mk.mtype = str) do throw "[binding_proc_string_type] bytes"
    return ⟨name, ctor, true, [(ctor, 1)]⟩
  let name := ["String", "mk"]
  let ctor ← find name
  let list ← find ["List"]
  let char ← find ["Char"]
  let some mk := env.members ctor | throw "[binding_proc_string_type]"
  let str : Rsx.Expr Nat := .pi (.app (.const list [.zero]) (.const char [])) (.const string [])
  unless mk.mclass == .constructorM && decide (mk.mtype = str) do throw "[binding_proc_string_type] chars"
  return ⟨name, ctor, false, [(ctor, 1), (← find ["List", "nil"], 0), (← find ["List", "cons"], 2)]⟩

private def getenvLayout (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat) :
    Except String (List (Nat × Nat)) := do
  let string ← procStringLayout env resolve
  let find := fun name => (procTypeRef resolve name).mapError (fun _ => "[binding_proc_string_type]")
  return string.required ++ [(← find ["Option", "none"], 0), (← find ["Option", "some"], 1)]

private def sourceErrorCtors : List (List String × Nat) :=
  [("alreadyExists", 3), ("otherError", 2), ("resourceBusy", 2), ("resourceVanished", 2),
   ("unsupportedOperation", 2), ("hardwareFault", 2), ("unsatisfiedConstraints", 2),
   ("illegalOperation", 2), ("protocolError", 2), ("timeExpired", 2),
   ("interrupted", 3), ("noFileOrDirectory", 3), ("invalidArgument", 3),
   ("permissionDenied", 3), ("resourceExhausted", 3), ("inappropriateType", 3),
   ("noSuchThing", 3)].map fun (name, fields) => (["IO", "Error", name], fields)

private def sourcePathCtor : List String × Nat := (["System", "FilePath", "mk"], 1)

private def currentDirCtors : List (List String × Nat) :=
  [sourcePathCtor, (["IO", "Error", "userError"], 1)]

-- Constructor order follows the corresponding suffix in the wasm2c host ABI.
private def metadataCtors : List (List String × Nat) :=
  [sourcePathCtor, (["IO", "FS", "SystemTime", "mk"], 2),
   (["IO", "FS", "Metadata", "mk"], 4),
   (["IO", "FS", "FileType", "dir"], 0), (["IO", "FS", "FileType", "file"], 0),
   (["IO", "FS", "FileType", "symlink"], 0), (["IO", "FS", "FileType", "other"], 0),
   (["Int", "ofNat"], 1), (["Int", "negSucc"], 1)] ++ sourceErrorCtors

private def sourceHandleCtors : List (List String × Nat) :=
  sourcePathCtor :: sourceErrorCtors

private def dirEntryCtor : List String := ["IO", "FS", "DirEntry", "mk"]

private def sourceReadDirCtors : List (List String × Nat) :=
  (dirEntryCtor, 2) :: sourceHandleCtors

private def checkDirEntryCtor (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat) :
    Except String Unit := do
  let find := procTypeRef resolve
  let path ← find ["System", "FilePath"]
  let string ← find ["String"]
  let entry ← find ["IO", "FS", "DirEntry"]
  let ctor ← find dirEntryCtor
  let some member := env.members ctor | throw "[w11_read_dir_entry_type]"
  let expected : Rsx.Expr Nat := .pi (.const path []) (.pi (.const string []) (.const entry []))
  unless member.mclass == .constructorM && decide (member.mtype = expected) do
    throw "[w11_read_dir_entry_type]"

private def outputUnitCtors : List (List String × Nat) :=
  (["PUnit", "unit"], 0) :: sourceHandleCtors

private def processCtors : List (List String × Nat) :=
  [(["IO", "Process", "StdioConfig", "mk"], 3),
   (["IO", "Process", "SpawnArgs", "mk"], 6),
   (["IO", "Process", "Child", "mk"], 4),
   (["Prod", "mk"], 2),
   (["IO", "Process", "Stdio", "piped"], 0),
   (["IO", "Process", "Stdio", "inherit"], 0),
   (["IO", "Process", "Stdio", "null"], 0),
   (["Bool", "false"], 0), (["Bool", "true"], 0)] ++ outputUnitCtors

private def stdioStreamCtor : List String := ["IO", "FS", "Stream", "mk"]

private def fileUnitCtors : List (List String × Nat) :=
  (["PUnit", "unit"], 0) :: sourceErrorCtors

private def fileBoolCtors : List (List String × Nat) :=
  (["Bool", "false"], 0) :: (["Bool", "true"], 0) :: fileUnitCtors

private def stdioStreamRef (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat) :
    Except String Nat := do
  let find := procTypeRef resolve
  let stream ← find ["IO", "FS", "Stream"]
  let ctor ← find stdioStreamCtor
  let io ← find ["IO"]
  let baseIO ← find ["BaseIO"]
  let unit ← find ["Unit"]
  let bytes ← find ["ByteArray"]
  let usize ← find ["USize"]
  let string ← find ["String"]
  let bool ← find ["Bool"]
  let result (type : Nat) : Rsx.Expr Nat := .app (.const io []) (.const type [])
  let argument (type value : Nat) : Rsx.Expr Nat := .pi (.const type []) (result value)
  let fields := [result unit, argument usize bytes, argument bytes unit, result string,
    argument string unit, .app (.const baseIO []) (.const bool [])]
  let expected := fields.foldr Rsx.Expr.pi (.const stream [])
  let some member := env.members ctor | throw "[w11_stdio_stream_type]"
  unless decide (member.mtype = expected) do throw "[w11_stdio_stream_type]"
  return ctor

private def w11StdioDecls (fn : Nat) (error : Bool) (stream result : Lrc.CtorInfo) : List Lrc.Decl :=
  let params (n : Nat) (borrow : Bool) :=
    (Lrc.cindParams n).map fun p => { p with ty := Lrc.tyTObj, borrow := borrow }
  let method := Lrc.mkPrim Lrc.primIOHost 14 0
  let noPayload : Lrc.Decl :=
    { f := fn + 1, xs := params 2 true, rets := [Lrc.tyTObj], ext := false,
      body := Lrc.mkVDecl 3 Lrc.tyTObj (Lrc.mkLit 0)
        (Lrc.mkVDecl 4 Lrc.tyTObj (method [1, 3, 2]) (Lrc.mkRet [4])) }
  let payload : Lrc.Decl :=
    { f := fn + 2, xs := params 3 true, rets := [Lrc.tyTObj], ext := false,
      body := Lrc.mkVDecl 4 Lrc.tyTObj (method [1, 2, 3]) (Lrc.mkRet [4]) }
  let methods := List.range 6
  let fields := methods.map fun index => Int.ofNat (4 + 3 * index)
  let streamVar := 2 + 3 * methods.length
  let resultVar := streamVar + 1
  let returned := Lrc.mkVDecl streamVar Lrc.tyTObj (Lrc.mkCtor stream fields)
    (Lrc.mkVDecl resultVar Lrc.tyTObj (Lrc.mkCtor result [Int.ofNat streamVar, 1])
      (Lrc.mkRet [Int.ofNat resultVar]))
  let body := methods.foldr (fun index next =>
    let codeVar := 2 + 3 * index
    let selector := codeVar + 1
    let callee := if index == 1 || index == 2 || index == 4 then fn + 2 else fn + 1
    let code := if error then index + 6 else index
    Lrc.mkVDecl codeVar Lrc.tyI64 (Lrc.mkLit (Int.ofNat code))
      (Lrc.mkVDecl selector Lrc.tyTObj (Lrc.mkPrim Lrc.primBox 0 0 [Int.ofNat codeVar])
        (Lrc.mkVDecl (selector + 1) Lrc.tyTObj (Lrc.mkPap callee [Int.ofNat selector]) next))) returned
  [{ f := fn, xs := params 1 false, rets := [Lrc.tyTObj], ext := false, body },
    noPayload, payload]

private def withProcBinding (native : NativeSelection) (op : ProcOperation) (ref : Nat)
    (resultLayout : ProcResultLayout) (env : Rsx.ResolvedEnv) (resolve : RsxName → Option Nat)
    (nameOf : Nat → Option RsxName) : NativeSelection :=
  let resultCtor := resultLayout.ok
  { native with
    refs := ref :: native.refs
    masks := (ref, List.replicate op.args.length true) :: native.masks
    prepare := fun rigids => do
      let selected ← native.prepare rigids
      if !rigids.contains ref then return selected
      let carrier : List (Nat × Nat) ← match op with
        | .clock | .clockMillis | .processPid => pure []
        | .getenv => getenvLayout env resolve
        | .appPath => do
          let string ← procStringLayout env resolve
          let path ← procTypeRef resolve ["System", "FilePath", "mk"]
          pure ((path, 1) :: string.required)
        | .currentDir => do
          let string ← getenvLayout env resolve
          let error ← procErrorCtor env resolve resultLayout.family
          let ctors ← currentDirCtors.mapM fun (name, fields) => do
            return (← procTypeRef resolve name, fields)
          pure ((error, 2) :: (string ++ ctors))
        | .stdioStdout | .stdioStderr => do
          let stream ← stdioStreamRef env resolve
          let string ← getenvLayout env resolve
          -- The accessors return BaseIO, but the stream's fallible methods return IO.
          let unit : Rsx.Expr Nat := .const (← procTypeRef resolve ["Unit"]) []
          let io : Rsx.Expr Nat := .app (.const (← procTypeRef resolve ["IO"]) []) unit
          let methods ← procResultLayout env resolve nameOf true [] io unit
          let error ← procErrorCtor env resolve methods.family
          let ctors ← fileBoolCtors.mapM fun (name, fields) => do
            return (← procTypeRef resolve name, fields)
          pure ((stream, 6) :: (error, 2) :: (string ++ ctors))
        | .sourceMetadata | .sourceHandleOpen | .sourceHandleRead | .sourceHandleLine | .outputMkdir
        | .outputHandleWrite | .outputHandlePutStr | .handleFlush | .outputHandleTryLock | .outputHandleUnlock
        | .outputHandleLock
        | .removeFile | .rename | .removeDir | .sourceReadDir => do
          if op == .sourceReadDir then checkDirEntryCtor env resolve
          let string ← getenvLayout env resolve
          let error ← procErrorCtor env resolve resultLayout.family
          let ctors :=
            if op == .sourceMetadata then metadataCtors
            else if op == .sourceReadDir then sourceReadDirCtors
            else if op.pathUnit || op.writesHandle then outputUnitCtors
            else if op == .handleFlush then fileUnitCtors
            else if op.isOutputLock then fileBoolCtors
            else sourceHandleCtors
          let ctors := if op == .sourceHandleOpen then
            (["IO", "FS", "Mode", "read"], 0) :: (["IO", "FS", "Mode", "write"], 0) :: ctors
            else ctors
          let checked ← ctors.mapM fun (name, fields) => do
            return (← procTypeRef resolve name, fields)
          pure ((error, 2) :: (string ++ checked))
        | .realPath => do
          let string ← getenvLayout env resolve
          let error ← procErrorCtor env resolve resultLayout.family
          let missing ← procTypeRef resolve ["IO", "Error", "noFileOrDirectory"]
          let path ← procTypeRef resolve ["System", "FilePath", "mk"]
          pure (string ++ [(error, 2), (missing, 3), (path, 1)])
        | .processSpawn | .processWait | .processTryWait | .processKill | .processTakeStdin => do
          let string ← getenvLayout env resolve
          let error ← procErrorCtor env resolve resultLayout.family
          let ctors ← processCtors.mapM fun (name, fields) => do
            return (← procTypeRef resolve name, fields)
          pure ((error, 2) :: (string ++ ctors))
      let required := (resultCtor, 2) :: carrier
      return { selected with ctors := required.map Prod.fst ++ selected.ctors, build := fun first layout => do
        let (decls, links) ← selected.build first layout
        for (r, n) in required do
          let some c := layout.ctors.find? (·.ref == r) | throw "[binding_proc_result_layout]"
          unless c.cache.isNone && (c.keep.filter id).length == n && c.tag < 244 do
            throw "[binding_proc_result_layout]"
        let some c := layout.ctors.find? (·.ref == resultCtor) | throw "[binding_proc_result_layout]"
        let result : Lrc.CtorInfo := { cidx := c.tag, size := 2, ssize := 0, tid := c.family + 16 }
        let fn := first + decls.length
        if op.isStdio then
          unless layout.words do throw "[w11_stdio_layout]"
          let streamRef ← stdioStreamRef env resolve
          let some stream := layout.ctors.find? (·.ref == streamRef) | throw "[w11_stdio_layout]"
          let info : Lrc.CtorInfo :=
            { cidx := stream.tag, size := 6, ssize := 0, tid := stream.family + 16 }
          return (decls ++ w11StdioDecls fn (op == .stdioStderr) info result, links ++ [(ref, fn)])
        let world := op.args.length + 1
        let borrow := op.isHandle || op.pathUnit || op == .sourceReadDir || op.isProcess || op == .currentDir
        let params := (Lrc.cindParams world).map fun p =>
          { p with ty := Lrc.tyTObj, borrow := borrow }
        if op == .currentDir then
          unless layout.words do throw "[w11_current_dir_layout]"
          -- The two-argument host call receives a zero selector and the borrowed world.
          let body := Lrc.mkVDecl 2 Lrc.tyTObj (Lrc.mkLit 0)
            (Lrc.mkVDecl 3 Lrc.tyTObj (Lrc.mkPrim Lrc.primIOHost 22 0 [2, 1]) (Lrc.mkRet [3]))
          let shim : Lrc.Decl := { f := fn, xs := params, rets := [Lrc.tyTObj], ext := false, body }
          return (decls ++ [shim], links ++ [(ref, fn)])
        if op.usesFileError then
          unless layout.words && (op != .sourceMetadata || layout.ints.isSome) do
            throw "[binding_proc_file_layout]"
          let args := (List.range world).map fun i => Int.ofNat (i + 1)
          let body := Lrc.mkVDecl (world + 1) Lrc.tyTObj (Lrc.mkPrim Lrc.primIOHost op.fileSlot 0 args)
            (Lrc.mkRet [Int.ofNat (world + 1)])
          let shim : Lrc.Decl := { f := fn, xs := params, rets := [Lrc.tyTObj], ext := false, body }
          return (decls ++ [shim], links ++ [(ref, fn)])
        if op == .processPid && !layout.words then throw "[w11_process_pid_layout]"
        let control := world + 1
        let value := control + 1
        let boxed := value + 1
        let (slot, input) : Int × Int := match op with
          | .clock | .clockMillis => (4, control)
          | .appPath => (31, control)
          | .processPid => (18, control)
          | _ => (6, 1)
        -- Select the projection of the same checked nanosecond record.
        let projection := if op == .clockMillis then 1 else 0
        let shim : Lrc.Decl :=
          { f := fn, xs := params, rets := [Lrc.tyTObj], ext := false,
            body := Lrc.mkVDecl control Lrc.tyTObj (Lrc.mkLit projection)
              (Lrc.mkVDecl value Lrc.tyTObj (Lrc.mkPrim Lrc.primIOHost slot 0 [input, control])
                (Lrc.mkVDecl boxed Lrc.tyTObj (Lrc.mkCtor result [value, world]) (Lrc.mkRet [boxed]))) }
        return (decls ++ [shim], links ++ [(ref, fn)]) } }

/-- Run the byte entry's decoding and execution-admission phase without
    entering the lowering continuation.  `compileRsxWasm` runs this phase
    before lowering; a failure here is a CanonicalExec input refusal, while a
    later failure belongs to the lowering proper. -/
private def readCanonicalExecInput (rsxBytes bindingsBytes : PackedBytes)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (allowProc : Bool := false) : Except String CanonicalExecInput := do
  if allowProc then do
    let loaded ← readNativeKernel rsxBytes.toNatArray true
    let (count, kernelArr, seenNames, binary) := loaded
    let (bst, procRefs) ← readNativeProcBindings bindingsBytes.toNatArray count kernelArr seenNames

    if ((reader% BindingsState.roots) bst).isEmpty then .error "[bindings_no_roots]"

    let env : Rsx.ResolvedEnv := ⟨fun r =>
      if r < count then (kernelArr.get? r).map Prod.snd
      else ((reader% BindingsState.extMembers) bst).find? r⟩
    let casesRules := extractCasesRules env ((reader% BindingsState.caseRecRefs) bst)
    unless casesRules.length == ((reader% BindingsState.caseRecRefs) bst).length do .error "[binding_cases_extract]"
    let resolve := fun name => seenNames.find? name
    let procNativeRefs := procRefs.filterMap fun (op, ref) =>
      if op.isHandle || op.isProcess then some ref else none
    let nativeResolve := if procNativeRefs.isEmpty then resolve
      else fun name => (resolve name).filter fun ref => !procNativeRefs.contains ref
    let mut native := select nativeResolve
    for (op, ref) in procRefs.reverse do
      if (((reader% BindingsState.globalOfRef) bst).find? ref).isSome ||
          ((reader% BindingsState.inlineRefs) bst).contains ref || native.refs.contains ref then
        throw "[binding_proc_conflict]"
      let nameOf := fun r => ((kernelArr.get? r).bind Prod.fst).map RsxIdentity.name
      native := withProcBinding native op ref (← procResultCtor op env resolve nameOf ref) env resolve nameOf
    let r2 : R2Env := {
      lit := ((reader% BindingsState.litOpt) bst),
      casesRules := casesRules,
      inlineRefs := ((reader% BindingsState.inlineRefs) bst),
      extern := ((reader% BindingsState.externOpt) bst),
      nativeRefs := native.refs }
    let (globals, bodies) := extendRawGlobals r2 env count kernelArr binary bst
    let bodies := etaRows env globals bodies
    let _ ← (reader% validateCanonicalExecRawBodies) bodies
    let _ ← (reader% validateCanonicalExecReferenceOrderOf) binary kernelArr (fun r => ((reader% BindingsState.globalOfRef) bst).find? r)
    pure ⟨count, kernelArr, seenNames, binary, bst, r2, env, ⟨native.refs⟩, globals, bodies⟩
  else
    readCanonicalExecInputNoProc rsxBytes bindingsBytes
      (fun resolve => ⟨(select resolve).refs⟩)

/-- The byte entry's public admission check.  Its decoded witness remains
    private to the implementation; callers see only success or a refusal. -/
def validateCanonicalExecInput (rsxBytes bindingsBytes : PackedBytes)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (allowProc : Bool := false) : Except String Unit :=
  if allowProc then
    (readCanonicalExecInput rsxBytes bindingsBytes select true).map fun _ => ()
  else
    validateCanonicalExecInputNoProc rsxBytes bindingsBytes
      (fun resolve => ⟨(select resolve).refs⟩)

private def withRsxBindings {α : Type} (rsxBytes bindingsBytes : PackedBytes)
    (finish : R2Env → Rsx.ResolvedEnv → (Nat → Option Nat) → (RsxName → Option Nat) →
      (Nat → Option RsxIdentity) → PArray (Nat × Rsx.Expr Nat) → PArray (Nat × Nat) →
      NativeSelection → Nat → Except String α)
    (requireBinary : Bool := false)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (allowProc : Bool := false) : Except String α := do
  let loaded ← readNativeKernel rsxBytes.toNatArray requireBinary
  let (count, kernelArr, seenNames, binary) := loaded
  let (bst, procRefs) ← if allowProc then
      readNativeProcBindings bindingsBytes.toNatArray count kernelArr seenNames
    else
      pure (← readNativeBindings bindingsBytes.toNatArray count kernelArr seenNames, [])

  if ((reader% BindingsState.roots) bst).isEmpty then .error "[bindings_no_roots]"

  let env : Rsx.ResolvedEnv := ⟨fun r =>
    if r < count then (kernelArr.get? r).map Prod.snd
    else ((reader% BindingsState.extMembers) bst).find? r⟩
  let casesRules := extractCasesRules env ((reader% BindingsState.caseRecRefs) bst)
  unless casesRules.length == ((reader% BindingsState.caseRecRefs) bst).length do .error "[binding_cases_extract]"
  let resolve := fun name => seenNames.find? name
  let procNativeRefs := procRefs.filterMap fun (op, ref) =>
    if op.isHandle || op.isProcess then some ref else none
  let nativeResolve := if procNativeRefs.isEmpty then resolve
    else fun name => (resolve name).filter fun ref => !procNativeRefs.contains ref
  let mut native := select nativeResolve
  -- the natives of the process rows take and give a String as the cell of its constructor
  if procRefs.isEmpty then
    native := native.forRoots env
      { lit := ((reader% BindingsState.litOpt) bst), casesRules, extern := ((reader% BindingsState.externOpt) bst) }
      ((reader% BindingsState.roots) bst).toList
  for (op, ref) in procRefs.reverse do
    if (((reader% BindingsState.globalOfRef) bst).find? ref).isSome ||
        ((reader% BindingsState.inlineRefs) bst).contains ref || native.refs.contains ref then
      throw "[binding_proc_conflict]"
    let nameOf := fun r => ((kernelArr.get? r).bind Prod.fst).map RsxIdentity.name
    native := withProcBinding native op ref (← procResultCtor op env resolve nameOf ref) env resolve nameOf
  let r2 : R2Env := {
    lit := ((reader% BindingsState.litOpt) bst),
    casesRules := casesRules,
    inlineRefs := ((reader% BindingsState.inlineRefs) bst),
    extern := ((reader% BindingsState.externOpt) bst),
    nativeRefs := native.refs }
  let (globals, bodies) := extendRawGlobals r2 env count kernelArr binary bst
  let bodies := etaRows env globals bodies
  let _ ← (reader% validateCanonicalExecRawBodies) bodies
  let _ ← (reader% validateCanonicalExecReferenceOrderOf) binary kernelArr (fun r => ((reader% BindingsState.globalOfRef) bst).find? r)
  finish r2 env (fun r => globals.find? r) resolve
    (fun r => (kernelArr.get? r).bind Prod.fst)
    bodies ((reader% BindingsState.roots) bst) native count

-- Convert the shared arena nodes in topological order.

private def directNode (terms : Array DExpr) (nd : (reader% DNode)) : Except String DExpr := do
  let lookup := fun i => match terms[i]? with
    | some t => .ok t
    | none => .error s!"rsx_lrc:dag_order:{i}"
  match nd with
  | (reader% DNode.var) i => pure (.var i)
  | (reader% DNode.box) => pure .box
  | (reader% DNode.lit) n => pure (.lit n)
  | (reader% DNode.ctor) r => pure (.ctor r)
  | (reader% DNode.rigid) r => pure (.rigid r)
  | (reader% DNode.glob) g => pure (.glob g)
  | (reader% DNode.clo) f slots => pure (.clo f slots)
  | (reader% DNode.apply) f a => pure (.apply (← lookup f) (← lookup a))
  | (reader% DNode.letE) v b => pure (.letE (← lookup v) (← lookup b))

private def buildDirectTermsGo :
    List (reader% DNode) → Array DExpr → List Nat → List Nat → Nat →
    Except String (Array DExpr × List Nat × List Nat × Nat)
  | [], terms, refs, rigids, globals => .ok (terms, refs, rigids, globals)
  | n :: ns, terms, refs, rigids, globals =>
      let (refs1, rigids1, globals1) := match n with
        | (reader% DNode.ctor) r => (r :: refs, rigids, globals)
        | (reader% DNode.rigid) r => (refs, r :: rigids, globals)
        | (reader% DNode.glob) g => (refs, rigids, max globals (g + 1))
        | _ => (refs, rigids, globals)
      match directNode terms n with
      | .error e => .error e
      | .ok t => buildDirectTermsGo ns (terms.push t) refs1 rigids1 globals1

private def directCodeRows (terms : Array DExpr) (rows : List (reader% DCodeKey)) : Except String (List Code) :=
  rows.mapM fun c =>
    let i := (reader% DCodeKey.body) c
    match terms[i]? with
    | some body => .ok { ncap := (reader% DCodeKey.ncap) c, body }
    | none => .error s!"rsx_lrc:dag_index:{i}"

-- Erasure alone also accepts type parameters. A new trailing slot must
-- specifically be a proof, checked in the context of all preceding binders.
private def nativeProofSuffix (env : Rsx.ResolvedEnv) (r2 : R2Env) (levels start : Nat)
    (doms : List (Rsx.Expr Nat)) : Bool := Id.run do
  let mut ctx : Rsx.LCtx := []
  for (i, dom) in doms.enum do
    if start ≤ i then
      let some ty := inferTR2 env (r2.lit.map (·.natRef)) 48 128 levels ctx dom | return false
      let .sort u := whnfCtx env ctx 48 ty | return false
      unless levelAlwaysZero u do return false
    ctx := .assumption dom :: ctx
  return true

private def checkedNativeMasks (env : Rsx.ResolvedEnv) (r2 : R2Env)
    (rigids : List Nat) (native : NativeSelection) : Except String (List (Nat × List Bool)) := do
  if rigids.isEmpty then return []
  let mut variants := []
  for (ref, mask) in native.masks do
    if rigids.contains ref then
      let some m := env.members ref | throw s!"rsx_lrc:native_ref:{ref}"
      let (doms, _) := peelAllPis m.mtype
      let variant ← native.natArrayMask ref doms
      if variant.isSome && !nativeProofSuffix env r2 m.arity mask.length doms then
        throw s!"rsx_lrc:native_argument_mask:{ref}"
      let mask := variant.getD mask
      unless LowerLrc.parameterMask env r2 m.arity [] doms == mask do
        throw s!"rsx_lrc:native_argument_mask:{ref}"
      if variant.isSome then variants := (ref, mask) :: variants
  return variants

/-- Clause 5 of execution admission, checked on the erased execution graph.
    A proof-only occurrence of an axiom is a `.box` here and is not an execution
    dependency.  Every rigid survivor must already have the execution route the
    emitter can use: a native/literal/extern implementation, a case-tagged
    application worker, or the raw recursor row of a validated case rule.
    Constructors and transparent definitions do not survive as rigid leaves;
    an axiom, opaque constant or theorem without such a row is refused. -/
private def canonicalExecRigidComputable (r2 : R2Env) (env : Rsx.ResolvedEnv) (r : Nat) : Bool :=
  r2.isRigidPrim r || (r2.findCases r).isSome || (r2.findCases (casesOnTag r)).isSome

private def validateCanonicalExecComputableNodes (r2 : R2Env) (env : Rsx.ResolvedEnv) :
    List (reader% DNode) → Except String Unit
  | [] => .ok ()
  | (reader% DNode.rigid) r :: rest =>
      if canonicalExecRigidComputable r2 env r then
        validateCanonicalExecComputableNodes r2 env rest
      else
        .error "[canonical_exec_computable]"
  | _ :: rest => validateCanonicalExecComputableNodes r2 env rest

/-- The root itself is on the execution route.  An axiom or opaque root whose
    implementation row did not make it rigid-native or global is a clause-5
    failure before its kernel body is even considered.  Missing members stay
    canonicality failures, and recursor/constructor/inductive roots stay outside
    clause 5. -/
private def canonicalExecRootComputable (r2 : R2Env) (env : Rsx.ResolvedEnv)
    (globalFn : Nat → Option Nat) (r : Nat) : Bool :=
  r2.isRigidPrim r || (globalFn r).isSome ||
    match env.members r with
    | none => true
    | some m =>
        match m.mclass with
        | .axiomM | .opaqueM => false
        | .definitionM | .theoremM => m.body.isSome
        | .inductiveM | .constructorM | .recursorM => true

private def canonicalExecRootsComputable (r2 : R2Env) (env : Rsx.ResolvedEnv)
    (globalFn : Nat → Option Nat) (roots : PArray (Nat × Nat)) : Bool :=
  roots.toList.all fun (r, _) => canonicalExecRootComputable r2 env globalFn r

private def directRoot (eraseFuel : Nat) (nat : Option LowerLrc.NatLibrary) (abiRefs : List Nat)
    (r2 : R2Env) (env : Rsx.ResolvedEnv) (globalFn : Nat → Option Nat)
    (rawGlobals : PArray (Nat × Expr Nat)) (roots : PArray (Nat × Nat))
    (shapes : Option (Nat → Option LowerLrc.CtorShape) := none)
    (liveCasesOnly : Bool := false) (native : NativeSelection := {})
    (groupedApps : Bool := false) : Except String (LowerLrc.Program × LowerLrc.Layout) := do
  let _ ← (if canonicalExecRootsComputable r2 env globalFn roots then
    pure () else .error "[canonical_exec_computable]")
  let (st, did, rest, _) ← (reader% lowerEnvRootsCore) r2 env globalFn rawGlobals eraseFuel roots
  let (_, inputs) :: moreRoots := roots.toList | throw "rsx_lrc:entry_index"
  unless rest.length == moreRoots.length do throw "rsx_lrc:entry_count"
  let _ ← validateCanonicalExecComputableNodes r2 env ((reader% ConvState.nodes) st).toList
  let (terms, refs, rigids, globals) ←
    buildDirectTermsGo ((reader% ConvState.nodes) st).toList #[] [] [] 0
  let get := fun i => match terms[i]? with
    | some t => .ok t
    | none => .error s!"rsx_lrc:dag_index:{i}"
  let natArrayMasks ← checkedNativeMasks env r2 rigids native
  let nativeLayout ← native.prepare rigids
  let layout ← LowerLrc.layoutOf env r2
    (nativeLayout.firstCtors ++ refs.reverse ++ abiRefs ++ nativeLayout.ctors)
    rigids shapes liveCasesOnly nativeLayout.ints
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
  -- under a form of its own a String's hash is a native, and the list's worker is not built
  let layout := if native.rootText.isSome then
      { layout with rootText := native.rootText, stringHash := none, textLiterals := nativeLayout.textLiterals }
    else layout
  let oneField := LowerLrc.oneFieldFamilies layout
    (nativeLayout.cells.map (nativeLayout.firstCtors ++ abiRefs ++ ·))
  let oneField := oneField ++ nativeLayout.oneField.filter fun s => !oneField.any (·.family == s.family)
  let layout := { layout with oneField, carrierCases := layout.carrierCases ++ oneField.map (·.family) }
  let code ← directCodeRows terms ((reader% ConvState.code) st).toList
  let entries ← (moreRoots.zip rest).mapM fun ((_, arity), d) => do pure (arity, ← get d)
  let rootTerm ← get did
  let p ← LowerLrc.lowerEntries globals code inputs rootTerm entries layout nat nativeLayout.build groupedApps true
  return (p, layout)

def compileRsxLrc (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : Option LowerLrc.NatLibrary := none) : Except String LowerLrc.Program :=
  withRsxBindings rsxBytes bindingsBytes fun r2 env globalFn _ _ globals roots _ _ => do
    return (← directRoot eraseFuel nat [] r2 env globalFn globals roots).1

private def nameRigidError (env : Rsx.ResolvedEnv) (nameOf : Nat → Option RsxName)
    (err : String) : String := Id.run do
  let label := "rsx_lrc:rigid:"
  unless err.startsWith label do return err
  let some ref := (err.drop label.length).toNat? | return err
  let some name := nameOf ref | return err
  let kind := if (env.members ref).any (fun m => m.mclass == .opaqueM || m.mclass == .axiomM)
    then "missing_native" else "unbound_rigid"
  return s!"rsx_lrc:{kind}:{renderRsxName name}"

private def withRsxLrcBound {α : Type} (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool) (finish : LowerLrc.Program → List Nat → LowerLrc.Layout →
      (RsxName → Option Nat) → (Nat → Option RsxIdentity) → Except String α)
    (allowProc : Bool := false) : Except String α :=
  withRsxBindings rsxBytes bindingsBytes (fun r2 env globalFn resolve identity globals roots native _ => do
    let nameOf := fun r => (identity r).map RsxIdentity.name
    let result := directRoot eraseFuel (some nat) [] r2 env globalFn globals roots
      (liveCasesOnly := true) (native := native) (groupedApps := groupedApps)
    let (p, layout) ← result.mapError (nameRigidError env nameOf)
    finish p (roots.toList.map Prod.snd) layout resolve identity) true select allowProc

def compileRsxLrcBound (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) : Except String (LowerLrc.Program × List Nat) :=
  withRsxLrcBound eraseFuel rsxBytes bindingsBytes nat select groupedApps fun p arities _ _ _ =>
    pure (p, arities)

/-- `withRsxLrcBound` with one more thing handed to `finish`: what lib/lrc/TotalCases.rsd reads of the layout
    and the roots (semantics/Rsx/LowerLrc.rsd `Layout.caseFacts`: the layout's constructors as pairs of type id
    and tag, and for each root the kinds of its parameters, read off the root's type in this environment). The
    lowering is `withRsxLrcBound`'s line for line: the same reader, the same `directRoot`, the same error names.
    It is a second function and not a change of that one, whose body proofs unfold
    (semantics/Rsx/LowerW11EntryLayout.rsd). -/
private def withRsxLrcBoundCases {α : Type} (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool) (finish : LowerLrc.Program → List Nat → LowerLrc.Layout →
      (RsxName → Option Nat) → LowerLrc.CaseFacts → Except String α)
    (allowProc : Bool := false) : Except String α :=
  withRsxBindings rsxBytes bindingsBytes (fun r2 env globalFn resolve identity globals roots native _ => do
    let nameOf := fun r => (identity r).map RsxIdentity.name
    let result := directRoot eraseFuel (some nat) [] r2 env globalFn globals roots
      (liveCasesOnly := true) (native := native) (groupedApps := groupedApps)
    let (p, layout) ← result.mapError (nameRigidError env nameOf)
    finish p (roots.toList.map Prod.snd) layout resolve (layout.caseFacts env r2 roots.toList)) true select allowProc

/-- `compileRsxLrcBound` with those facts. The program and the arities are `compileRsxLrcBound`'s. -/
def compileRsxLrcBoundCases (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × LowerLrc.CaseFacts) :=
  withRsxLrcBoundCases eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities _ _ facts => pure (p, arities, facts)) allowProc

/-- Parse a dotted Lean declaration name (e.g. `Lean.Name`, `RcicL1d.L4LSpec.Stored`) into an `RsxName`. -/
def parseInternName (raw : String) : Option RsxName :=
  let parts := raw.splitOn "."
  if raw.isEmpty || parts.isEmpty || parts.any String.isEmpty then none
  else some (parts.foldl (fun p s => match s.toNat? with
    | some n => .num p n
    | none => .str p s) .anon)

/-- Map one requested family name to its physical family index in `layout`.
    A type `P` with computed fields lowers its live constructors under `P._impl`, while an ordinary inductive
    lowers under `P`; a cached constructor carries its physical family in `c.cache`. Every name must resolve to
    one lowered family in `layout.ctors`, or it is refused by name. -/
def resolveInternFamily (resolve : RsxName → Option Nat) (layout : LowerLrc.Layout)
    (raw : String) : Except String Nat := do
  let some name := parseInternName raw | throw s!"intern:unknown_family {raw}"
  let isImpl := match name with | .str _ "_impl" => true | _ => false
  let candidates := [resolve name,
    if isImpl then none else resolve (.str name "_impl")].filterMap id
  let families := (layout.ctors.filterMap fun c =>
    let phys := (c.cache.map (·.family)).getD c.family
    if candidates.contains c.family || candidates.contains phys then some phys
    else none).eraseDups
  match families with
  | [fam] => return fam
  | [] => throw s!"intern:unknown_family {raw}"
  | _ => throw s!"intern:ambiguous_family {raw}"

/-- Map the requested interned family names to the emitter's constructor type ids (`family + 16`). -/
def resolveInternTypeIds (resolve : RsxName → Option Nat) (layout : LowerLrc.Layout)
    (names : List String) : Except String (List Nat) := do
  if names.isEmpty then return []
  return ((← names.mapM (resolveInternFamily resolve layout)).map (· + 16)).eraseDups

/-- Report the routes selected by erasure for the roots in the actual binding
    table. Types, proofs, and globals never reached from the roots are absent. -/
def auditRsxRoutes (eraseFuel : Nat) (bundle bindings : PackedBytes)
    (select : (RsxName → Option Nat) → NativeSelection) :
    Except String (List (RsxName × String)) :=
  withRsxBindings bundle bindings (fun r2 env globalFn _ identity globals roots _ count => do
    let nameOf := fun r => (identity r).map RsxIdentity.name
    let (st, _, _, _) ← (reader% lowerEnvRootsCore) r2 env globalFn globals eraseFuel roots true
    let some (inlined, reached) := (reader% ConvState.bodyAudit) st | throw "rsx_lrc:no_body_audit"
    let globals := (List.range count).filter fun r => ((globalFn r).bind reached.find?).isSome
    let native := ((reader% ConvState.nodes) st).toList.filterMap fun
      | (reader% DNode.rigid) r => if r2.isRigidPrim r then some r else none
      | _ => none
    let rows := fun (refs : List Nat) (route : String) =>
      refs.filterMap fun r => (nameOf r).map fun name => (name, route)
    return rows inlined "inline_body" ++ rows globals "global_body" ++ rows native "native") true select

-- The host uses the constructor tags produced by this lowering, not the
-- RSX reference numbers used by the SCM value codec.
structure DirectAbi where
  packed : Nat
  nil : Nat
  cons : Nat
  ok : Nat
  error : Nat
  deriving Repr

def DirectAbi.render (abi : DirectAbi) (eraseFuel : Nat) : String :=
  s!"{eraseFuel} {abi.packed} {abi.nil} {abi.cons} {abi.ok} {abi.error}\n"

private def DirectAbi.resolve (resolve : RsxName → Option Nat) : Except String DirectAbi := do
  let ctor := fun name : List String =>
    match resolve (name.foldl RsxName.str .anon) with
    | some ref => .ok ref
    | none => .error s!"rsx_lrc:image_ctor:{String.intercalate "." name}"
  return { packed := ← ctor ["Rsx", "LowerCode", "PackedBytes", "mk"],
           nil := ← ctor ["List", "nil"], cons := ← ctor ["List", "cons"],
           ok := ← ctor ["Except", "ok"], error := ← ctor ["Except", "error"] }

private def DirectAbi.tags (refs : DirectAbi) (layout : LowerLrc.Layout) : Except String DirectAbi := do
  let tag := fun ref fields => do
    let some c := layout.ctors.find? (·.ref == ref) | throw s!"rsx_lrc:image_layout:{ref}"
    unless (c.keep.filter id).length == fields do throw s!"rsx_lrc:image_fields:{ref}"
    pure c.tag
  return { packed := ← tag refs.packed 2, nil := ← tag refs.nil 0, cons := ← tag refs.cons 2,
           ok := ← tag refs.ok 1, error := ← tag refs.error 1 }

/-- The boundary constructors of a bound image: each of `DirectAbi`'s five that the image's environment
    has and its layout numbers; `none` for one it lacks. The bound route compiles any root of any
    environment, so it assumes none of the compiler image's types and no arity: a host that needs an
    absent constructor refuses the image (SeedWasmtime.c `direct-entry` reads only numbers). The compiler
    image has all five, and its line is `DirectAbi.render`'s. -/
structure BoundAbi where
  packed : Option Nat
  nil : Option Nat
  cons : Option Nat
  ok : Option Nat
  error : Option Nat
  deriving Repr

private def boundAbiWord : Option Nat → String
  | some tag => toString tag
  | none => "-"

def BoundAbi.render (abi : BoundAbi) (eraseFuel : Nat) : String :=
  String.intercalate " " (toString eraseFuel ::
    [abi.packed, abi.nil, abi.cons, abi.ok, abi.error].map boundAbiWord) ++ "\n"

private def boundAbiTag (resolve : RsxName → Option Nat) (layout : LowerLrc.Layout)
    (name : List String) (fields : Nat) : Except String (Option Nat) := do
  let some ref := resolve (name.foldl RsxName.str .anon) | pure none
  let some c := layout.ctors.find? (·.ref == ref) | pure none
  unless (c.keep.filter id).length == fields do
    throw s!"rsx_lrc:image_fields:{String.intercalate "." name}:{ref}"
  pure (some c.tag)

private def BoundAbi.ofLayout (resolve : RsxName → Option Nat) (layout : LowerLrc.Layout) :
    Except String BoundAbi := do
  let tag := boundAbiTag resolve layout
  return { packed := ← tag ["Rsx", "LowerCode", "PackedBytes", "mk"] 2, nil := ← tag ["List", "nil"] 0,
           cons := ← tag ["List", "cons"] 2, ok := ← tag ["Except", "ok"] 1,
           error := ← tag ["Except", "error"] 1 }

def compileRsxLrcBoundAbi (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) : Except String (LowerLrc.Program × List Nat × BoundAbi) :=
  withRsxLrcBound eraseFuel rsxBytes bindingsBytes nat select groupedApps fun p arities layout resolve _ => do
    return (p, arities, ← BoundAbi.ofLayout resolve layout)

/-- `withRsxLrcBoundCases` with one more thing handed to `finish`: the members' names (the identity the reader
    gives each member), which lib/lrc/ScalarFields.rsd's table needs of a family. The lowering is
    `withRsxLrcBound`'s line for line. It is a third function and not a change of the second, whose unfolding a
    proof states (semantics/Rsx/LowerW11CtorShapeLookup.rsd). -/
private def withRsxLrcBoundNamed {α : Type} (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool) (finish : LowerLrc.Program → List Nat → LowerLrc.Layout →
      (RsxName → Option Nat) → (Nat → Option RsxName) → LowerLrc.CaseFacts → Except String α)
    (allowProc : Bool := false) : Except String α :=
  withRsxBindings rsxBytes bindingsBytes (fun r2 env globalFn resolve identity globals roots native _ => do
    let nameOf := fun r => (identity r).map RsxIdentity.name
    let result := directRoot eraseFuel (some nat) [] r2 env globalFn globals roots
      (liveCasesOnly := true) (native := native) (groupedApps := groupedApps)
    let (p, layout) ← result.mapError (nameRigidError env nameOf)
    finish p (roots.toList.map Prod.snd) layout resolve nameOf (layout.caseFacts env r2 roots.toList)) true select allowProc

/-- The fixed-width families whose value can need a cell of its own under the word layout
    (semantics/Rsx/LowerLrc.rsd `Layout.words`: a word with its top bit set), with the bytes of a field of the
    type. A field of a narrower family (UInt8, UInt16, UInt32, Char) holds a box at every value and stays an
    object field here. -/
private def scalarFamilyNames : List (List String × Nat) :=
  [(["UInt64"], 8), (["USize"], 8)]

/-- Constructors of the families whose cells a host builds or takes apart by the tags and places of the ABI lines
    (`BoundAbi`, `BoundIoAbi`, the Proc rows above): their layout is the host's too, so none of them gets a scalar
    area, and a structure among them keeps its cell (`NativeLayout.cells`). One constructor names its family. -/
private def hostBuiltCtors : List (List String) :=
  [["Rsx", "LowerCode", "PackedBytes", "mk"], ["List", "cons"], ["Except", "ok"], ["Option", "some"],
   ["Prod", "mk"], ["String", "mk"], ["String", "ofByteArray"],
   ProcResultFamily.estate.ctors.1, ProcResultFamily.est.ctors.1, ProcResultFamily.st.ctors.1,
   ["System", "FilePath", "mk"], ["IO", "Error", "otherError"], ["IO", "FS", "Metadata", "mk"],
   ["IO", "FS", "SystemTime", "mk"], ["IO", "FS", "DirEntry", "mk"], ["IO", "FS", "Stream", "mk"],
   ["IO", "FS", "Handle", "mk"], ["IO", "Process", "Child", "mk"], ["IO", "Process", "SpawnArgs", "mk"],
   ["IO", "Process", "StdioConfig", "mk"]]

/-- Lean writes a type P with computed fields (`@[computed_field]`: an expression's data, a name's hash) as an
    implementation type `P._impl`, whose constructors take P's fields and the computed values; P's constructors
    and `casesOn` run as functions over it, and a value of it is used as a P. -/
private def implTypeName : RsxName → Bool
  | .str _ last => last == "_impl"
  | _ => false

/-- The lowering's facts with what lib/lrc/ScalarFields.rsd needs of the names: the bytes of each fixed-width
    family the environment has; no row of a family whose cells a host builds; and the families that are
    implementation types of types with computed fields. The fields of such a constructor have P at their head,
    not the implementation type, so nothing but its name says that it is the node of P's trees. -/
def scalarFacts (resolve : RsxName → Option Nat) (nameOf : Nat → Option RsxName)
    (facts : LowerLrc.CaseFacts) : LowerLrc.CaseFacts :=
  let name := fun (parts : List String) => resolve (parts.foldl RsxName.str .anon)
  let hostRefs := hostBuiltCtors.filterMap name
  let hostFamilies := facts.fields.filterMap fun row => if hostRefs.contains row.ref then some row.family else none
  let fields := facts.fields.filter fun row => !hostFamilies.contains row.family
  { facts with
    fields := fields
    scalarBytes := scalarFamilyNames.filterMap fun (parts, bytes) => (name parts).map fun ref => (ref, bytes)
    nodeFamilies := (fields.filterMap fun row =>
      if (nameOf row.family).any implTypeName then some row.family else none).eraseDups }

/-- `compileRsxLrcBoundAbi` with the facts of `compileRsxLrcBoundCases`. -/
def compileRsxLrcBoundAbiCases (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundAbi × LowerLrc.CaseFacts) :=
  withRsxLrcBoundNamed eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve nameOf facts => do
      return (p, arities, ← BoundAbi.ofLayout resolve layout, scalarFacts resolve nameOf facts)) allowProc

/-- `compileRsxLrcBoundAbiCases` with the type ids of the requested interned families. -/
def compileRsxLrcBoundAbiCasesIntern (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (internNames : List String)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundAbi × LowerLrc.CaseFacts × List Nat) :=
  withRsxLrcBoundNamed eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve nameOf facts => do
      let internTys ← resolveInternTypeIds resolve layout internNames
      return (p, arities, ← BoundAbi.ofLayout resolve layout, scalarFacts resolve nameOf facts, internTys)) allowProc

/-- `compileRsxLrcBoundCases` with the type ids of the requested interned families (and `scalarFacts`). -/
def compileRsxLrcBoundCasesIntern (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (internNames : List String)
    (select : (RsxName → Option Nat) → NativeSelection := fun _ => {})
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × LowerLrc.CaseFacts × List Nat) :=
  withRsxLrcBoundNamed eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve nameOf facts => do
      return (p, arities, scalarFacts resolve nameOf facts, ← resolveInternTypeIds resolve layout internNames)) allowProc

/-- Report the resolved name, RSX reference and LRC function for each native target
    in the program returned by the ordinary ABI lowering. -/
def compileRsxLrcBoundNativeAudit (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundAbi × List (RsxName × Nat × Nat)) :=
  withRsxLrcBound eraseFuel rsxBytes bindingsBytes nat select groupedApps fun p arities layout resolve identity => do
    let targets ← (p.rigidTargets.toList.mergeSort fun a b => a.1 <= b.1).mapM fun (ref, fn) => do
      let some source := identity ref | throw s!"rsx_lrc:native_audit_name:{ref}"
      return (source.name, ref, fn)
    return (p, arities, ← BoundAbi.ofLayout resolve layout, targets)

/-- Constructor tags from the IO image's own layout. The generic direct-entry
ABI keeps its six-word format. -/
structure BoundIoAbi extends BoundAbi where
  ioOk : Option Nat
  ioError : Option Nat
  optionNone : Option Nat
  optionSome : Option Nat
  ioAlreadyExists : Option Nat
  ioNoFileOrDirectory : Option Nat
  ioOtherError : Option Nat
  ioInvalidArgument : Option Nat
  boolFalse : Option Nat
  boolTrue : Option Nat
  stdioPiped : Option Nat
  stdioInherit : Option Nat
  stdioNull : Option Nat
  fsModeRead : Option Nat
  fsModeWrite : Option Nat
  fsModeWriteNew : Option Nat
  fsModeReadWrite : Option Nat
  fsModeAppend : Option Nat
  metadata : Option (List Nat) := none
  realPath : Option Nat := none
  removeFile : Option (List Nat) := none
  removeDir : Option (List Nat) := none
  rename : Option (List Nat) := none
  sourceHandle : Option (List Nat) := none
  sourceHandleLine : Bool := false
  outputMkdir : Option (List Nat) := none
  outputHandle : Option (List Nat) := none
  stdio : Option (List Nat) := none
  handleFlush : Option (List Nat) := none
  outputHandleTryLock : Option (List Nat) := none
  process : Option (List Nat) := none
  sourceReadDir : Option (List Nat) := none
  appPath : Option Nat := none
  currentDir : Option (List Nat) := none
  outputHandleLock : Option (List Nat) := none
  processPid : Bool := false
  stringBytes : Bool := false


def BoundIoAbi.render (abi : BoundIoAbi) (eraseFuel : Nat) : String :=
  let ioTags := [abi.ioOk, abi.ioError, abi.optionNone, abi.optionSome,
      abi.ioAlreadyExists, abi.ioNoFileOrDirectory, abi.ioOtherError, abi.ioInvalidArgument,
      abi.boolFalse, abi.boolTrue, abi.stdioPiped, abi.stdioInherit, abi.stdioNull,
      abi.fsModeRead, abi.fsModeWrite, abi.fsModeWriteNew, abi.fsModeReadWrite, abi.fsModeAppend]
  (abi.toBoundAbi.render eraseFuel).trim ++ " " ++
    String.intercalate " " (ioTags.map boundAbiWord) ++ "\n"

private def BoundIoAbi.ofLayout (resolve : RsxName → Option Nat) (layout : LowerLrc.Layout)
    (family : Option ProcResultFamily := none) : Except String BoundIoAbi := do
  let tag := boundAbiTag resolve layout
  -- Generic, non-argv entries may have no IO root. Read each pair together.
  let families := family.map (fun f => [f]) |>.getD [.estate, .est]
  let mut ioOk : Option Nat := none
  let mut ioError : Option Nat := none
  for kind in families do
    let (ok, err) := kind.ctors
    let o ← tag ok 2
    let e ← match err with
      | none => pure none
      | some name => tag name 2
    if o.isSome || e.isSome then
      if ioOk.isSome || ioError.isSome then throw "[binding_proc_result] ambiguous layout"
      ioOk := o
      ioError := e
  return { toBoundAbi := ← BoundAbi.ofLayout resolve layout,
           ioOk, ioError,
           optionNone := ← tag ["Option", "none"] 0,
           optionSome := ← tag ["Option", "some"] 1,
           ioAlreadyExists := ← tag ["IO", "Error", "alreadyExists"] 3,
           ioNoFileOrDirectory := ← tag ["IO", "Error", "noFileOrDirectory"] 3,
           ioOtherError := ← tag ["IO", "Error", "otherError"] 2,
           ioInvalidArgument := ← tag ["IO", "Error", "invalidArgument"] 3,
           boolFalse := ← tag ["Bool", "false"] 0,
           boolTrue := ← tag ["Bool", "true"] 0,
           stdioPiped := ← tag ["IO", "Process", "Stdio", "piped"] 0,
           stdioInherit := ← tag ["IO", "Process", "Stdio", "inherit"] 0,
           stdioNull := ← tag ["IO", "Process", "Stdio", "null"] 0,
           fsModeRead := ← tag ["IO", "FS", "Mode", "read"] 0,
           fsModeWrite := ← tag ["IO", "FS", "Mode", "write"] 0,
           fsModeWriteNew := ← tag ["IO", "FS", "Mode", "writeNew"] 0,
           fsModeReadWrite := ← tag ["IO", "FS", "Mode", "readWrite"] 0,
           fsModeAppend := ← tag ["IO", "FS", "Mode", "append"] 0 }

def compileRsxLrcBoundIoAbi (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi) :=
  withRsxLrcBound eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve _ => do
      return (p, arities, ← BoundIoAbi.ofLayout resolve layout)) allowProc

/-- `compileRsxLrcBoundIoAbi` with the type ids of the requested interned families. -/
def compileRsxLrcBoundIoAbiIntern (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (internNames : List String)
    (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi × List Nat) :=
  withRsxLrcBound eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve _ => do
      let internTys ← resolveInternTypeIds resolve layout internNames
      return (p, arities, ← BoundIoAbi.ofLayout resolve layout, internTys)) allowProc

-- Each optional set of tags is computed independently from the same layout.
-- Keep a single record update even when several operations are live.
private def BoundIoAbi.withArgvOps (abi : BoundIoAbi) (p : LowerLrc.Program)
    (layout : LowerLrc.Layout) (resolve : RsxName → Option Nat) (bytes : Bool) :
    Except String BoundIoAbi := do
  let live := fun op : ProcOperation => (resolve op.declName).any (fun ref => p.rigidTargets.contains ref)
  let tags (enabled : Bool) (ctors : List (List String × Nat)) (err : String) :
      Except String (Option (List Nat)) := do
    unless enabled do return none
    let values ← ctors.mapM fun (name, fields) => do
      let some tag ← boundAbiTag resolve layout name fields | throw err
      return tag
    return some values
  let path (op : ProcOperation) (err : String) : Except String (Option Nat) := do
    unless live op do return none
    let some tag ← boundAbiTag resolve layout sourcePathCtor.1 sourcePathCtor.2 | throw err
    return some tag
  let sourceHandleLine := live .sourceHandleLine
  return { abi with
    stringBytes := bytes
    metadata := ← tags (live .sourceMetadata) metadataCtors "[w11_metadata_ctor_layout]"
    sourceHandleLine
    sourceHandle := ← tags (sourceHandleLine || live .sourceHandleOpen || live .sourceHandleRead)
      sourceHandleCtors "[w11_source_handle_ctor_layout]"
    outputMkdir := ← tags (live .outputMkdir) outputUnitCtors "[w11_output_mkdir_ctor_layout]"
    removeFile := ← tags (live .removeFile) outputUnitCtors "[w11_remove_file_ctor_layout]"
    removeDir := ← tags (live .removeDir) outputUnitCtors "[w11_remove_dir_ctor_layout]"
    rename := ← tags (live .rename) outputUnitCtors "[w11_rename_ctor_layout]"
    outputHandle := ← tags (live .outputHandleWrite || live .outputHandlePutStr)
      outputUnitCtors "[w11_output_handle_ctor_layout]"
    realPath := ← path .realPath "[w11_realpath_ctor_layout]"
    stdio := ← tags (live .stdioStdout || live .stdioStderr) fileUnitCtors "[w11_stdio_ctor_layout]"
    handleFlush := ← tags (live .handleFlush) fileUnitCtors "[w11_handle_flush_ctor_layout]"
    outputHandleTryLock := ← tags (live .outputHandleTryLock || live .outputHandleUnlock)
      fileUnitCtors "[w11_output_handle_try_lock_ctor_layout]"
    process := ← tags ([ProcOperation.processSpawn, .processWait, .processTryWait,
      .processKill, .processTakeStdin].any live) processCtors "[w11_process_ctor_layout]"
    sourceReadDir := ← tags (live .sourceReadDir) sourceReadDirCtors "[w11_read_dir_ctor_layout]"
    appPath := ← path .appPath "[w11_app_path_ctor_layout]"
    currentDir := ← tags (live .currentDir) currentDirCtors "[w11_current_dir_ctor_layout]"
    outputHandleLock := ← tags (live .outputHandleLock) fileUnitCtors "[w11_output_handle_lock_ctor_layout]"
    processPid := live .processPid }

private def withRsxLrcBoundArgvAbiLayout {α : Type} (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool)
    (finish : LowerLrc.Program → List Nat → BoundIoAbi → Nat → LowerLrc.Layout → (RsxName → Option Nat) →
      Except String α) : Except String α :=
  withRsxBindings rsxBytes bindingsBytes (fun r2 env globalFn resolve identity globals roots native _ => do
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
    let str ← procStringLayout env resolve
    let nameOf := fun r => (identity r).map RsxIdentity.name
    let ioLayout ← procResultLayout env resolve nameOf true [] ioType (.const uint32 [])
    let result := directRoot eraseFuel (some nat) [nil, cons, str.ctor, ioLayout.ok] r2 env globalFn globals roots
      (liveCasesOnly := true) (native := native) (groupedApps := groupedApps)
    let (p, layout) ← result.mapError (nameRigidError env nameOf)
    let abi ← BoundIoAbi.ofLayout resolve layout (some ioLayout.family)
    let some tag ← boundAbiTag resolve layout str.name 1 | throw "[w11_argv_string_layout]"
    unless abi.nil.isSome && abi.cons.isSome && abi.ioOk.isSome do throw "[w11_argv_layout]"
    finish p [2] (← abi.withArgvOps p layout resolve str.bytes) tag layout resolve) true select true

-- The launcher supplies one owned List String and the erased world. The
-- String constructor tag and payload belong to this image's checked kernel layout.
def compileRsxLrcBoundArgvAbi (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi × Nat) :=
  withRsxLrcBoundArgvAbiLayout eraseFuel rsxBytes bindingsBytes nat select groupedApps
    fun p arities abi tag _ _ => pure (p, arities, abi, tag)

/-- `compileRsxLrcBoundArgvAbi` with the type ids of the requested interned families. -/
def compileRsxLrcBoundArgvAbiIntern (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (internNames : List String)
    (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi × Nat × List Nat) :=
  withRsxLrcBoundArgvAbiLayout eraseFuel rsxBytes bindingsBytes nat select groupedApps
    fun p arities abi tag layout resolve => do
      return (p, arities, abi, tag, ← resolveInternTypeIds resolve layout internNames)

/-- `compileRsxLrcBoundIoAbi` with the facts of `compileRsxLrcBoundCases`, for an image that is entered at its
    root with arguments (an image entered as an IO action keeps `compileRsxLrcBoundIoAbi`). -/
def compileRsxLrcBoundIoAbiCases (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi × LowerLrc.CaseFacts) :=
  withRsxLrcBoundNamed eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve nameOf facts => do
      return (p, arities, ← BoundIoAbi.ofLayout resolve layout, scalarFacts resolve nameOf facts)) allowProc

/-- `compileRsxLrcBoundIoAbiCases` with the type ids of the requested interned families. -/
def compileRsxLrcBoundIoAbiCasesIntern (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (internNames : List String)
    (select : (RsxName → Option Nat) → NativeSelection)
    (groupedApps : Bool := false) (allowProc : Bool := false) :
    Except String (LowerLrc.Program × List Nat × BoundIoAbi × LowerLrc.CaseFacts × List Nat) :=
  withRsxLrcBoundNamed eraseFuel rsxBytes bindingsBytes nat select groupedApps
    (fun p arities layout resolve nameOf facts => do
      let internTys ← resolveInternTypeIds resolve layout internNames
      return (p, arities, ← BoundIoAbi.ofLayout resolve layout, scalarFacts resolve nameOf facts, internTys)) allowProc

structure ExportCtor where
  identity : RsxIdentity
  family : RsxName
  params : Nat
  fields : Nat

def readExportCtors (source : String) : Except String (Std.HashMap RsxName ExportCtor) := do
  let .list (.atom "constructor-shapes" :: rows) ← sxParseBytes source.toUTF8.toList
    | throw "rsx_lrc:constructor_shape_table"
  let mut result : Std.HashMap RsxName ExportCtor := {}
  for row in rows do
    let .list [identity, family, params, fields] := row
      | throw "rsx_lrc:constructor_shape_row"
    let id ← (reader% sxReadIdentity) identity
    let header : ExportCtor := {
      identity := id, family := ← sxReadName family,
      params := ← (reader% sxReadNat) params, fields := ← (reader% sxReadNat) fields }
    if result.contains id.name then throw "rsx_lrc:duplicate_constructor_shape"
    result := result.insert id.name header
  return result

def compileRsxLrcImage (eraseFuel : Nat) (rsxBytes bindingsBytes : PackedBytes)
    (nat : LowerLrc.NatLibrary) (exportCtors : Option (Std.HashMap RsxName ExportCtor) := none) :
    Except String (LowerLrc.Program × DirectAbi) :=
  withRsxBindings rsxBytes bindingsBytes fun r2 env globalFn resolve identity globals roots _ _ => do
    let shapes := exportCtors.map fun headers ref => do
      let id ← identity ref
      let header ← headers[id.name]?
      if id != header.identity then none else do
        let family ← resolve header.family
        pure ({ family, params := header.params, fields := header.fields } : LowerLrc.CtorShape)
    unless roots.toList.map Prod.snd == [3] do throw "rsx_lrc:image_arity"
    let refs ← DirectAbi.resolve resolve
    let (p, layout) ← directRoot eraseFuel (some nat)
      [refs.packed, refs.nil, refs.cons, refs.ok, refs.error]
      r2 env globalFn globals roots shapes
    return (p, ← refs.tags layout)

end Rsx.LowerCode
