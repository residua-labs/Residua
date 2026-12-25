-- Native build glue. Graph/header parsing and closure ordering are Rsd's;
-- the IO assembler is shared with RefQRun, not another graph walk.
-- Build after OrderedMap, Hyper, rsd/graph, AvlMap, rsd/refq,
-- and rsd/Closure (strip their import lines; no Lean-frontend import —
-- the SCC is Lib.Hyper.sccIter, checked against Lean.SCC.scc in
-- lib/rsd/SccCheckRun.lean).
-- This host tool is not included in the self-compiled compiler source.
namespace RscSourceBundle

open Lib.Rsd.RefQRun
open System

def hash (bytes : String) : IO String := do
  let child ← IO.Process.spawn {
    cmd := "shasum", args := #["-a", "256"], stdin := .piped,
    stdout := .piped, stderr := .piped }
  let child ← do
    let (input, child) ← child.takeStdin
    input.putStr bytes
    input.flush
    pure child
  let output ← child.stdout.readToEnd
  let errors ← child.stderr.readToEnd
  if (← child.wait) != 0 then throw (IO.userError s!"bundle_hash: {errors}")
  let q := (output.splitOn " ").headD ""
  if q.length != 64 then throw (IO.userError "bundle_hash_invalid")
  return q

-- Reuse the header parser's remaining characters; byte offsets must not be
-- guessed from String.length when comments contain non-ASCII characters.
def header (src : String) : IO (List String × String) := do
  let cs := src.toList
  let parsed : Except String (List String × String) := do
    let cs ← Lib.Rsd.Graph.ws (cs.length * 2 + 4) cs
    match Lib.Rsd.Graph.prelude cs [] with
    | .go cs imps =>
      match Lib.Rsd.Graph.many (cs.length + 2) cs imps with
      | .go rest imps =>
        return (imps.filterMap (fun i => if i.name == "Init" then none else some i.name),
          String.mk rest)
      | _ => throw "bundle_header_invalid"
    | _ => throw "bundle_header_invalid"
  match parsed with
  | .ok x => return x
  | .error e => throw (IO.userError e)

structure Member where
  id : Int
  path : FilePath
  rawQ : String
  imports : List String
  body : String
  deriving Inhabited

-- Lean's namespace/section/open state belongs to a source file. A section
-- preserves exported declaration names while restoring the local scope.
-- The fresh closer cannot close an unterminated user namespace or section:
-- its name is absent from that file's body, and rsdc checks named closers.
def scopedBody (m : Member) : String := Id.run do
  let mut name := "RscSourceModule_" ++ m.rawQ
  while (m.body.splitOn name).length > 1 do name := name ++ "_"
  return "section " ++ name ++ "\n" ++ m.body ++ "\nend " ++ name ++ "\n"

def numberModule (stem : String) : String := "Runtime" ++ stem ++ "Bundle"

def numberPath (lib : FilePath) (stem : String) : FilePath :=
  (lib / "rt" / (stem ++ ".rsd")).normalize

def runtimeWireBody (stem : String) (bytes : List Int) : String :=
  let count := (bytes.length + 127) / 128
  let parts := (List.range count).map fun i =>
    let values := String.intercalate ", " ((bytes.drop (i * 128)).take 128 |>.map toString)
    "def " ++ stem ++ "Part" ++ toString i ++ " : List Int := [" ++ values ++ "]\n"
  let names := (List.range count).map fun i => stem ++ "Part" ++ toString i
  String.join parts ++ "def " ++ stem ++ "Wire : List Int := " ++ String.intercalate " ++ " names ++ "\n"

def numberMember (lib : FilePath) (stem raw : String) : IO (List String × String) := do
  let root := lib.parent.getD "."
  let _ ← rtCheckedPath root ⟨"lib/rt/" ++ stem ++ ".rsd"⟩
  if stem != "LeanNumber" then
    return ([], "")
  let otherNames := rtNumberSourceNames.takeWhile (fun n => n != stem)
  let source ← IO.FS.readFile (← rtCheckedPath root "lib/rt/V1.rsd")
  let reuse ← IO.FS.readFile (← rtCheckedPath root "lib/rt/Reuse.rsd")
  let otherSources ← otherNames.mapM (fun name => do
    IO.FS.readFile (← rtCheckedPath root ⟨"lib/rt/" ++ name ++ ".rsd"⟩))
  let wire := rtNumberWire source reuse (otherSources ++ [raw])
  if wire.isEmpty then throw (IO.userError "runtime_number_wire")
  return ("RuntimeReuseBundle" :: otherNames.map numberModule, runtimeWireBody "runtimeNumberSource" wire)

def modulePath (lib : FilePath) (name : String) : IO FilePath := do
  -- The native host imports the pure compiler. This source module lives
  -- beside the host entry, rather than under lib/.
  if name == "RscCore" || name == "LrcAssembly" then
    let path := lib.parent.getD "." / "rsc" / (name ++ ".rsd")
    if ← path.pathExists then return path.normalize
    throw (IO.userError ("bundle_module_missing: " ++ name))
  if name == "Rsc" then
    let path := lib.parent.getD "." / "rsc" / "rsc.rsd"
    if ← path.pathExists then return path.normalize
    throw (IO.userError "bundle_module_missing: Rsc")
  if name == "RuntimeBundle" then
    return (lib / "rt" / "V1.rsd").normalize
  if name == "RuntimeReuseBundle" then
    return (lib / "rt" / "Reuse.rsd").normalize
  if name == "RuntimeAllocBundle" then
    return (lib / "rt" / "AllocFast.rsd").normalize
  if name == "RuntimeStringBundle" then
    return (lib / "rt" / "String.rsd").normalize
  if name == "RuntimeStringSetBundle" then
    return (lib / "rt" / "StringSet.rsd").normalize
  for stem in rtNumberSourceNames do
    if name == numberModule stem then return numberPath lib stem
  if name == "RuntimeFront" then
    return (lib.parent.getD "." / "rsdc" / "RuntimeFront.rsd").normalize
  let parts := name.splitOn "."
  let parts := if parts.headD "" == "Lib" then parts.drop 1 else parts
  if parts.isEmpty || parts.any (fun p => p == "" || p.contains '/' || p.contains '\\') then
    throw (IO.userError s!"bundle_module_invalid: {name}")
  let dirs := parts.take (parts.length - 1)
  let leaf := parts.getLast!
  let base := dirs.foldl (fun p d => p / d.toLower) lib
  for candidate in [base / (leaf ++ ".rsd"), base / (leaf.toLower ++ ".rsd")] do
    if ← candidate.pathExists then return candidate.normalize
  throw (IO.userError s!"bundle_module_missing: {name}")

-- Loading discovers files only. rqResolve inside resolveClosureVia is the
-- only dependency-ordering implementation; every member is read once.
partial def loadWithResolver (resolve : String → IO FilePath) (lib : FilePath) :
    List FilePath → Array Member → IO (Array Member)
  | [], members => pure members
  | path :: todo, members => do
    if members.any (fun m => m.path == path) then loadWithResolver resolve lib todo members
    else
      let raw ← IO.FS.readFile path
      let isRuntime := path.normalize == (lib / "rt" / "V1.rsd").normalize
      let isReuse := path.normalize == (lib / "rt" / "Reuse.rsd").normalize
      let isAlloc := path.normalize == (lib / "rt" / "AllocFast.rsd").normalize
      let isString := path.normalize == (lib / "rt" / "String.rsd").normalize
      let isStringSet := path.normalize == (lib / "rt" / "StringSet.rsd").normalize
      let number := rtNumberSourceNames.find? (fun stem => path.normalize == numberPath lib stem)
      let (imports, body) ← if let some stem := number then numberMember lib stem raw
        else if isRuntime || isReuse || isAlloc || isString || isStringSet then do
          let relative := if isReuse then "lib/rt/Reuse.rsd"
            else if isAlloc then "lib/rt/AllocFast.rsd"
            else if isString then "lib/rt/String.rsd"
            else if isStringSet then "lib/rt/StringSet.rsd" else "lib/rt/V1.rsd"
          let _ ← rtCheckedPath (lib.parent.getD ".") relative
          let prefixFns ← if isReuse || isString || isStringSet then do
            let p := rtParseSource (← IO.FS.readFile (lib / "rt" / "V1.rsd"))
            if p.error != 0 then throw (IO.userError (rtFrontRefusal p.error))
            if isReuse then pure p.functions
            else
              let reusePath ← rtCheckedPath (lib.parent.getD ".") "lib/rt/Reuse.rsd"
              let r := rtParseExtension p.functions (← IO.FS.readFile reusePath)
              if r.error != 0 then throw (IO.userError (rtFrontRefusal r.error))
              let base := p.functions ++ r.functions
              if !isStringSet then pure base
              else
                let stringPath ← rtCheckedPath (lib.parent.getD ".") "lib/rt/String.rsd"
                let s := rtParseExtension base (← IO.FS.readFile stringPath)
                if s.error != 0 then throw (IO.userError (rtFrontRefusal s.error))
                pure (base ++ s.functions)
          else pure []
          let parsed := rtParseExtension prefixFns raw
          if parsed.error != 0 then
            throw (IO.userError s!"{rtFrontRefusal parsed.error}@token:{parsed.position}")
          let stem := if isReuse then "runtimeReuseSource"
            else if isAlloc then "runtimeAllocSource"
            else if isString then "runtimeStringSource"
            else if isStringSet then "runtimeStringSetSource" else "runtimeSource"
          -- The closure contains the raw runtime and its front-end/IR source.
          -- This generated member is typed IR, not cached target instructions.
          let deps := if isReuse then ["RuntimeBundle", "RuntimeFront"]
            else if isString then ["RuntimeReuseBundle", "RuntimeFront"]
            else if isStringSet then ["RuntimeStringBundle", "RuntimeFront"] else ["RuntimeFront"]
          pure (deps, runtimeWireBody stem (rtModuleWire parsed.functions))
        else header raw
      let paths ← imports.mapM resolve
      let rawQ ← hash raw
      let m : Member := {
        id := Int.ofNat members.size + 1, path := path,
        rawQ := rawQ, imports := imports, body := body }
      loadWithResolver resolve lib (paths ++ todo) (members.push m)

def load (lib : FilePath) : List FilePath → Array Member → IO (Array Member) :=
  loadWithResolver (modulePath lib) lib

def readChecked (objects : List (String × String)) (q : String) : IO ReadResult := do
  match objects.find? (fun o => o.1 == q) with
  | none => return { ok := false, residue := "does_not_exist", bytes := ByteArray.empty }
  | some (_, text) =>
    if (← hash text) != q then
      return { ok := false, residue := "hash_mismatch", bytes := ByteArray.empty }
    return { ok := true, residue := "", bytes := text.toUTF8 }

-- Root selection is supplied by the caller; discovery and dependency ordering
-- retain the same source graph and checked-object resolver.
def bundleWithResolver (resolve : String → IO FilePath) (root lib dest : FilePath) :
    IO (String × FilePath) := do
  let raw ← IO.FS.readFile root
  let (imports, _) ← header raw
  -- Preserve the original bytes, path, cache key and native build recipe.
  if imports.isEmpty then return (← hash raw, root)
  let members ← loadWithResolver resolve lib [root.normalize] #[]
  let mut objects := []
  let mut manifest : List ManifestEntry := []
  for m in members do
    let paths ← m.imports.mapM resolve
    let deps ← paths.mapM fun p => do
      match members.find? (fun x => x.path == p) with
      | none => throw (IO.userError s!"bundle_member_missing: {p}")
      | some x => pure x.id
    let body := scopedBody m
    let srcQ ← hash body
    let depQs := deps.map fun id =>
      ((members.find? (fun x => x.id == id)).getD default).rawQ
    let node := "source " ++ m.rawQ ++ "\ndeps " ++ String.intercalate "," depQs ++ "\n"
    let nodeQ ← hash node
    -- Store raw members too: the resolver verifies every dependency read.
    objects := (m.rawQ, ← IO.FS.readFile m.path) :: (nodeQ, node) :: (srcQ, body) :: objects
    manifest := manifest ++ [{
      id := m.id, modName := m.path.toString,
      declName := "source", unisonQ := nodeQ, srcQ := srcQ, depIds := deps }]
  let resolved ← resolveClosureVia (readChecked objects) manifest [1]
  if !resolved.ok then throw (IO.userError s!"bundle_{resolved.residue}: {resolved.failedDecl}")
  let mut seen : List Int := []
  let mut ordered : List String := []
  let mut rows := ""
  for nodeQ in resolved.orderedUnisonQs do
    let entry := (manifest.find? (fun e => e.unisonQ == nodeQ)).get!
    -- Import cycles cannot be assembled as Lean source. REF-Q also accepts
    -- declaration SCCs, so this source-module restriction belongs here.
    if !entry.depIds.all seen.contains then throw (IO.userError "bundle_import_cycle")
    seen := entry.id :: seen
    let m := (members.find? (fun m => m.id == entry.id)).get!
    ordered := ordered ++ [m.rawQ]
    rows := rows ++ m.rawQ ++ "\t" ++ m.path.toString ++ "\n"
  let q ← hash (String.join (ordered.map (· ++ "\n")))
  IO.FS.createDirAll dest
  let source := dest / ("rsc-closure-" ++ q ++ ".rsd")
  IO.FS.writeFile source resolved.assembledSource
  IO.FS.writeFile (dest / ("rsc-closure-" ++ q ++ ".members")) rows
  return (q, source)

def bundle (root lib dest : FilePath) : IO (String × FilePath) :=
  bundleWithResolver (modulePath lib) root lib dest

-- Pure callers keep bundle's import closure. Stock native callers use the
-- host entry in the oracle tree or an adjacent host in a historical checkout.
def bundleNative (root lib dest : FilePath) : IO (String × FilePath) := do
  let dir := root.parent.getD "."
  if root.fileName == some "rsc.rsd" then
    let adjacent := dir / "RscHost.lean"
    if dir.fileName == some "rsc" then
      let oracle := dir.parent.getD "." / "oracle" / "rsc" / "RscHost.lean"
      if ← oracle.pathExists then return ← bundle oracle lib dest
    if ← adjacent.pathExists then return ← bundle adjacent lib dest
  bundle root lib dest

end RscSourceBundle

def main (args : List String) : IO UInt32 := do
  match args with
  | [root, lib, dest] =>
    try
      let (q, source) ← RscSourceBundle.bundleNative root lib dest
      IO.println (q ++ "\t" ++ source.toString)
      return (0 : UInt32)
    catch e =>
      (← IO.getStderr).putStrLn e.toString
      return (1 : UInt32)
  | _ =>
    (← IO.getStderr).putStrLn "usage: source-bundle <root.rsd> <lib-dir> <cache-dir>"
    return (2 : UInt32)
