import rsd.BuildAssembly
-- BuildRsdc.lean: builds the command-line compiler from the sources of this version.
-- The order of the sources and the modules they are elaborated in are taken from the build tool of the same commit.
-- closure_claim = 0.

def rsdcMods : List String := [
  "lib/Session.rsd", "lib/Word32.rsd", "lib/Word64.rsd", "lib/Sha256.rsd",
  "lib/rsd/store.rsd", "lib/rsd/DirStoreData.rsd", "lib/rsd/DirEntry.rsd", "lib/rsd/DirStore.rsd", "lib/OrderedMap.rsd", "lib/Hyper.rsd",
  "lib/rsd/graph.rsd", "lib/AvlMap.rsd", "lib/rsd/refq.rsd",
  "lib/rsd/Closure.rsd",
  "lib/Tarjan.rsd", "lib/ObjectLayout.rsd", "lib/RuntimeIR.rsd", "rsdc/RuntimeFront.rsd", "oracle/rsdc/RuntimeScope.lean",
  "oracle/rsc/SourceBundle.lean",
  "lib/Fuel.rsd",
  "lib/ownership/Borrow.rsd",
  "lib/RscBase.rsd", "lib/WasmDecode.rsd", "lib/ObjectStorage.rsd", "lib/ShortCutFusion.rsd", "lib/TypeFacts.rsd",
  "lib/RuntimeLower.rsd", "lib/RuntimeInline.rsd", "lib/RuntimeAlloc.rsd",
  "lib/rt/V1.rsd", "lib/rt/Reuse.rsd", "lib/rt/AllocFast.rsd", "lib/rt/String.rsd", "lib/rt/StringSet.rsd"] ++
  (Rsd.BuildAssembly.numberSourceStems.map Rsd.BuildAssembly.numberSourcePath) ++ [
  "lib/StaticGround.rsd",
  "lib/lrc/Ir.rsd", "lib/lrc/Set.rsd", "lib/lrc/CallGraph.rsd", "lib/lrc/FreeVars.rsd", "lib/lrc/LiveVars.rsd", "lib/lrc/NormIds.rsd", "lib/lrc/AlphaEqv.rsd", "lib/lrc/Prim.rsd",
  "lib/lrc/Classes.rsd", "lib/lrc/Boundary.rsd", "lib/lrc/FromWire.rsd", "lib/lrc/Inline.rsd", "lib/lrc/Cse.rsd", "lib/lrc/GuardElim.rsd", "lib/lrc/ElimDeadBranches.rsd", "lib/lrc/PushProj.rsd", "lib/lrc/ElimDead.rsd",
  "lib/lrc/SimpCase.rsd", "lib/lrc/Borrow.rsd", "lib/lrc/RC.rsd", "lib/lrc/ResetReuse.rsd", "lib/lrc/ExpandResetReuse.rsd", "lib/lrc/DropSpec.rsd", "lib/lrc/Trmc.rsd", "lib/lrc/Pack.rsd",
  "lib/lrc/SinkProj.rsd", "lib/lrc/SinkInc.rsd", "lib/lrc/Closed.rsd", "lib/lrc/Range.rsd", "lib/lrc/JoinOnce.rsd", "lib/lrc/Loops.rsd", "lib/lrc/Sink.rsd", "lib/lrc/Closures.rsd", "lib/lrc/Pipeline.rsd", "lib/lrc/Emit.rsd", "lib/lrc/EmitC.rsd",
  "rsc/RscCore.rsd", "rsc/LrcAssembly.rsd", "rsc/rsc.rsd",
  "lib/ArrayWireNF.rsd", "rsdc/Compile.rsd", "rsdc/DirectLrc.rsd", "rsdc/EmitLrc.rsd",
  "lib/fnnf/Memo.rsd", "lib/FnNF.rsd", "rsdc/RsdcNF.rsd",
  "lib/incr/LrcGroups.rsd", "lib/incr/LrcEmit.rsd", "lib/incr/QbeSeam.rsd", "hyper/rhizome/store/Hex.rsd", "lib/rsd/ninep.rsd",
  "lib/rsd/NinepIO.rsd", "lib/rsd/RefQRun.rsd",
  "rsd/sha" ++ "256.rsd", "rsd/common.rsd", "rsd/rsdc.rsd",
  "rsd/NatResource.rsd", "rsd/suite.rsd"]
structure RsdcModule where
  name : String
  imports : List String := []
  sources : List String := []
  prelude : String := ""
  suffix : String := ""
  sections : List String := []
  endBefore : Option String := none
  renameMain : Bool := false
  rsdContext : List String := []

def RsdcModule.sourceFile (m : RsdcModule) : String := m.name ++ ".lean"

def rsdcHeader (imports : List String) : String :=
  String.join (imports.map fun name => s!"import {name}\n") ++ "set_option maxHeartbeats 1600000"

private def rsdcLrcDirectDeps (mod : String) : List String :=
  match mod with
  | "Ir" => []
  | "Set" => []
  | "CallGraph" => ["Set", "Ir"]
  | "FreeVars" => ["Set", "Ir"]
  | "LiveVars" => ["FreeVars"]
  | "NormIds" => ["FreeVars"]
  | "AlphaEqv" => ["NormIds"]
  | "Prim" => ["Ir"]
  | "Classes" => ["Prim", "Set", "FreeVars"]
  | "Boundary" => ["FreeVars", "Prim", "Classes", "NormIds"]
  | "FromWire" => ["FreeVars", "Prim", "Classes", "NormIds", "Boundary"]
  | "Inline" => ["NormIds", "CallGraph"]
  | "Cse" => ["NormIds", "Prim", "CallGraph"]
  | "GuardElim" => ["Ir", "Set", "Prim"]
  | "ElimDeadBranches" => ["Ir", "CallGraph"]
  | "PushProj" => ["NormIds"]
  | "ElimDead" => ["AlphaEqv", "Prim"]
  | "SimpCase" => ["AlphaEqv"]
  | "Borrow" => ["NormIds", "CallGraph", "Prim"]
  | "RC" => ["LiveVars", "Borrow"]
  | "ResetReuse" => ["LiveVars", "AlphaEqv"]
  | "ExpandResetReuse" => ["NormIds", "Prim"]
  | "DropSpec" => ["ExpandResetReuse", "Cse"]
  | "Trmc" => ["FreeVars", "NormIds", "Prim", "Inline"]
  | "Pack" => ["FreeVars", "Prim"]
  | "SinkProj" => ["Prim", "PushProj", "ResetReuse"]
  | "SinkInc" => ["PushProj", "Prim"]
  | "Closed" => ["FreeVars", "ElimDead"]
  | "Range" => ["Set", "FreeVars", "Prim", "Inline"]
  | "JoinOnce" => ["NormIds", "Prim"]
  | "Loops" => ["JoinOnce", "FreeVars", "ElimDead", "NormIds", "CallGraph", "Inline"]
  | "Sink" => ["CallGraph", "FreeVars", "Prim"]
  | "Closures" => ["FreeVars", "Prim"]
  | "Pipeline" => [
      "Closures", "Inline", "Cse", "GuardElim", "ElimDeadBranches", "PushProj", "ElimDead",
      "SimpCase", "NormIds", "Borrow", "RC", "ResetReuse", "ExpandResetReuse", "DropSpec",
      "Trmc", "Pack", "SinkProj", "SinkInc", "Closed", "Range", "JoinOnce", "Loops", "Sink",
      "FromWire"]
  | "Emit" => ["Boundary", "NormIds"]
  | "EmitC" => ["Boundary", "LiveVars", "Emit"]
  | _ => []

private def pathSlash : String :=
  "/"

private def rsdcLrcModStem (path : String) : String :=
  ((path.drop ("lib" ++ pathSlash ++ "lrc" ++ pathSlash).length).dropRight ".rsd".length)

def rsdcPlan : List RsdcModule :=
  let (preLrc, lrcStart) := rsdcMods.span (· != "lib/lrc/Ir.rsd")
  let (preLrcFoundation, preLrcRsc) := preLrc.span (· != "lib/RscBase.rsd")
  let (lrcPaths, coreStart) := lrcStart.span (· != "rsc/RscCore.rsd")
  let (core, wireStart) := coreStart.span (· != "lib/ArrayWireNF.rsd")
  let (coreRscCore, coreRest) := core.span (· != "rsc/LrcAssembly.rsd")
  let (coreAsm, coreRsc) := coreRest.span (· != "rsc/rsc.rsd")
  let (wire, directStart) := wireStart.span (· != "rsdc/DirectLrc.rsd")
  let (wireArray, wireCompile) := wire.span (· != "rsdc/Compile.rsd")
  let (directLrc, emitLrcStart) := directStart.span (· != "rsdc/EmitLrc.rsd")
  let (emitLrc, fnnfStart) := emitLrcStart.span (· != "lib/fnnf/Memo.rsd")
  let (fnnfPart1, lrcGroupsStart) := fnnfStart.span (· != "lib/incr/LrcGroups.rsd")
  let (lrcGroups, incrLrcStart) := lrcGroupsStart.span (· != "lib/incr/LrcEmit.rsd")
  let (incrLrc, fnnfPart2Start) := incrLrcStart.span (· != "lib/incr/QbeSeam.rsd")
  let (fnnfPart2, commonStart) := fnnfPart2Start.span (· != ("rsd/sha" ++ "256.rsd"))
  let (commonPart, cliPart) := commonStart.span (· != "rsd/rsdc.rsd")
  let (cliEntry, cliRest) := cliPart.span (· != "rsd/NatResource.rsd")
  let (cliNatRes, cliSuite) := cliRest.span (· != "rsd/suite.rsd")
  let lrcModules : List RsdcModule := lrcPaths.map fun path =>
    let stem := rsdcLrcModStem path
    let deps := (rsdcLrcDirectDeps stem).map ("RsdcLrc_" ++ ·)
    { name := "RsdcLrc_" ++ stem
      imports := "RsdcPreLrc" :: deps
      sources := [path]
      prelude := "\nnamespace Rsc"
      suffix := "end Rsc\n" }
  [{ name := "RsdcPreLrc_Foundation", sources := preLrcFoundation },
   { name := "RsdcPreLrc", imports := ["RsdcPreLrc_Foundation"], sources := preLrcRsc, suffix := "end Rsc\n" }] ++
  lrcModules ++
  [{ name := "RsdcCore_RscCore",
     imports := ["RsdcPreLrc", "RsdcLrc_Pipeline", "RsdcLrc_Emit"],
     sources := coreRscCore, prelude := "\nnamespace Rsc", suffix := "end Rsc\n" },
   { name := "RsdcCore_Assembly",
     imports := ["RsdcPreLrc", "RsdcLrc_Pipeline", "RsdcLrc_Emit", "RsdcCore_RscCore"],
     sources := coreAsm, prelude := "\nnamespace Rsc", suffix := "end Rsc\n" },
   { name := "RsdcCore",
     imports := ["RsdcPreLrc", "RsdcLrc_Pipeline", "RsdcLrc_Emit", "RsdcCore_RscCore", "RsdcCore_Assembly"],
     sources := coreRsc, prelude := "\nnamespace Rsc" },
   { name := "RsdcArrayWireNF",
     imports := ["RsdcPreLrc"],
     sources := wireArray },
   { name := "RsdcCompile",
     imports := ["RsdcPreLrc", "RsdcArrayWireNF"],
     sources := wireCompile },
   { name := "RsdcDirectLrc",
     imports := ["RsdcArrayWireNF", "RsdcCompile", "RsdcLrc_FromWire", "RsdcLrc_CallGraph", "RsdcLrc_Emit"],
     sources := directLrc },
   { name := "RsdcEmitLrc",
     imports := ["RsdcCore", "RsdcDirectLrc", "RsdcLrc_EmitC", "RsdcLrc_AlphaEqv"],
     sources := emitLrc },
   { name := "RsdcFnNF",
     imports := ["RsdcArrayWireNF", "RsdcCompile"],
     sources := fnnfPart1 ++ fnnfPart2 },
   { name := "RsdcLrcGroups",
     imports := ["RsdcFnNF", "RsdcLrc_CallGraph", "RsdcLrc_NormIds"],
     sources := lrcGroups },
   { name := "RsdcIncrLrc",
     imports := ["RsdcLrcGroups", "RsdcEmitLrc"],
     sources := incrLrc },
   { name := "RsdcCommon",
     imports := ["RsdcPreLrc"],
     sources := commonPart },
   { name := "RsdcCli_Entry",
     imports := ["RsdcCommon", "RsdcIncrLrc"],
     sources := cliEntry },
   { name := "RsdcCli_NatResource",
     imports := ["RsdcCommon", "RsdcIncrLrc", "RsdcCli_Entry"],
     sources := cliNatRes },
   { name := "RsdcCli",
     imports := ["RsdcCommon", "RsdcIncrLrc", "RsdcCli_Entry", "RsdcCli_NatResource"],
     sources := cliSuite }]


/-- The folder of the sources that stand beside: this version keeps the published `rsd/` and `lib/rsd/`, and the compiler
    was built with a later text of these files. The rest is read at its own place. -/
def beside := "tests/basic-data-wasm/compiler/"

def sourceText (path : String) : IO String := do
  let text ← IO.FS.readFile (if ← System.FilePath.pathExists (beside ++ path) then beside ++ path else path)
  if text.startsWith "#!rsd" then throw (IO.userError s!"{path} is written in the newer surface")
  return text

def moduleText (m : RsdcModule) : IO String := do
  let imports := if m.imports.isEmpty then ["Lean.Data.HashMap"] else m.imports
  let mut body := rsdcHeader imports ++ m.prelude ++ "\n"
  for path in m.sources do
    if path == "lib/rt/Reuse.rsd" then body := body ++ "\n"; continue
    let reuse ← if path == "lib/rt/V1.rsd" then sourceText "lib/rt/Reuse.rsd" else pure ""
    let lines := Rsd.BuildAssembly.assemble { modulePath := path, source := ← sourceText path, reuseSource := reuse }
    body := body ++ String.intercalate "\n" lines ++ "\n"
  return body ++ m.suffix

def runIn (dir cmd : String) (args : Array String) : IO Unit := do
  let r ← IO.Process.output { cmd, args, cwd := some dir, env := #[("LEAN_PATH", some "."), ("ELAN_TOOLCHAIN", some "leanprover/lean4:v4.14.0")] ++
    (if System.Platform.isOSX then #[("LEAN_CC", some "/usr/bin/clang")] else #[]) }
  if r.exitCode != 0 then throw (IO.userError s!"{cmd} {args.back?.getD ""} failed\n{r.stdout}\n{r.stderr}")

/-- Elaborate every module after its imports, at most `jobs` at a time. -/
partial def elaborate (dir : String) (jobs : Nat) (waiting : List RsdcModule) (done : List String)
    (running : List (RsdcModule × Task (Except IO.Error Unit))) : IO Unit := do
  let (over, still) ← running.foldlM (init := ([], [])) fun (over, still) row => do
    if ← IO.hasFinished row.2 then return (row :: over, still) else return (over, row :: still)
  let mut done := done
  for (m, task) in over do
    IO.ofExcept task.get
    IO.println s!"module {m.name}"
    done := m.name :: done
  let ready := (waiting.filter fun m => m.imports.all done.contains).take (jobs - still.length)
  let mut running := still
  for m in ready do
    running := (m, ← IO.asTask (runIn dir "lean" #["-M", "6144", "-c", m.name ++ ".c", "-o", m.name ++ ".olean", m.sourceFile]) .dedicated) :: running
  let rest := waiting.filter fun m => !(ready.any (·.name == m.name))
  if running.isEmpty then
    unless rest.isEmpty do throw (IO.userError "the plan has a cycle")
    return
  if over.isEmpty && ready.isEmpty then IO.sleep 200
  elaborate dir jobs rest done running

/-- `lean --run tests/basic-data-wasm/BuildRsdc.lean OUT [JOBS]`, from the root of the archive, with Lean 4.14.0 on the
    path and the headers and the library of the pinned Wasmtime in WASMTIME_INC and WASMTIME_LIB. Writes OUT/rsdc, and
    OUT/rsd-host, which runs the compiled programs. -/
def main (args : List String) : IO UInt32 := do
  let out :: more := args | IO.eprintln "usage: BuildRsdc.lean OUT [JOBS]"; return 2
  let jobs := (more.head? >>= String.toNat?).getD 2
  let some inc ← IO.getEnv "WASMTIME_INC" | IO.eprintln "WASMTIME_INC is not set"; return 2
  let some lib ← IO.getEnv "WASMTIME_LIB" | IO.eprintln "WASMTIME_LIB is not set"; return 2
  unless Lean.versionString == "4.14.0" do IO.eprintln s!"Lean {Lean.versionString} is not 4.14.0"; return 2
  let dir := out ++ "/modules"
  IO.FS.createDirAll dir
  for m in rsdcPlan do IO.FS.writeFile s!"{dir}/{m.sourceFile}" (← moduleText m)
  elaborate dir jobs rsdcPlan [] []
  let mac := System.Platform.isOSX
  let strip := if mac then #["-Wl,-dead_strip"] else #["-Wl,--gc-sections"]
  runIn dir "leanc" (#["-O3", "-DNDEBUG"] ++ strip ++ (rsdcPlan.map fun m => m.name ++ ".c").toArray ++ #["-o", "rsdc"])
  IO.FS.rename s!"{dir}/rsdc" s!"{out}/rsdc"
  let system := if mac then #[] else #["-ldl"]
  runIn "." "cc" (#["-O2", "-I" ++ inc, "rsd/rsd-host.c", lib ++ "/libwasmtime.a", "-lm", "-lpthread"] ++ system ++ #["-o", out ++ "/rsd-host"])
  IO.println s!"built {out}/rsdc {out}/rsd-host"
  return 0
