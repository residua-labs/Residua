-- provenance: ours (searched: reports/frontend-boot: the E2 runner packages wire inputs and does not execute the direct W11 compiler)
import RsxCompileWasm
import W11Par
import W11Receipt
import Lean.Data.Json

open Rsx.LowerCode

private def nameParts : RsxName → Array Lean.Json
  | .anon => #[]
  | .str parent s => (nameParts parent).push (Lean.toJson s)
  | .num parent n => (nameParts parent).push (Lean.toJson n)

private def packed (bytes : ByteArray) : PackedBytes :=
  W11Par.packedOfByteArray bytes

private def readCheckedRaw (receiptPath bundlePath bindingsPath : String) :
    IO (ByteArray × ByteArray) := do
  let receipt ← W11Receipt.read receiptPath
  let bundle ← IO.FS.readBinFile bundlePath
  let bindings ← IO.FS.readBinFile bindingsPath
  IO.ofExcept (W11Receipt.verify receipt bundle bindings)
  return (bundle, bindings)

private def readChecked (receiptPath bundlePath bindingsPath : String) :
    IO (PackedBytes × PackedBytes) := do
  let (bundle, bindings) ← readCheckedRaw receiptPath bundlePath bindingsPath
  return (packed bundle, packed bindings)

-- Like BuiltinNativeReceipt, retain every IR node field and parameter's ABI.
private partial def nodeJson (n : Lrc.N) : Lean.Json :=
  .arr #[Lean.toJson n.op, Lean.toJson n.a, Lean.toJson n.b, Lean.toJson n.c, Lean.toJson n.d,
    Lean.toJson n.ys, Lean.toJson n.s, .arr (n.kids.map nodeJson).toArray]

private def writeNativeAudit (dir : System.FilePath) (fuel : Nat) (bundle bindings : PackedBytes) : IO Unit := do
  let lib := W11.natLibrary
  let (p, arities, abi, targets) ← IO.ofExcept <|
    compileRsxLrcBoundNativeAudit fuel bundle bindings lib (w11NativeSelection lib) (groupedApps := true)
  let image ← IO.ofExcept (emitRsxWasm p arities)
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "image.wasm") ⟨image.toBytes.toArray⟩
  IO.FS.writeFile (dir / "image.abi") (abi.render fuel)
  IO.FS.withFile (dir / "targets.tsv") .write fun handle => do
    handle.putStrLn "name_key\trsx_ref\tlrc_fn"
    for (name, ref, fn) in targets do
      handle.putStrLn s!"{(Lean.Json.arr (nameParts name)).compress}\t{ref}\t{fn}"
  IO.FS.withFile (dir / "declarations.jsonl") .write fun handle => do
    for d in p.decls do
      let row := Lean.Json.arr #[Lean.toJson d.f, Lean.toJson (Lrc.paramsTo d.xs),
        Lean.toJson d.rets, Lean.toJson d.ext, Lean.toJson d.cloSlot, Lean.toJson d.fuelFree, nodeJson d.body]
      handle.putStrLn row.compress

-- `--workers N` (threads, default 1), `--phases FILE` (the time of each map `emitRsxWasm` ran),
-- `--intern NAME,NAME,...` (families whose constructors share one value in the intern table) and
-- `--str-eq-lane` (set `strEqLaneBit` on the compile's option word; off when absent) come before the operands.
private def driverOptions (usage : String) :
    List String → Nat → Option String → List String →
      Except String (Nat × Option String × List String × List String)
  | "--workers" :: n :: rest, _, phases, intern =>
      match n.toNat? with
      | some w => driverOptions usage rest w phases intern
      | none => throw "w11:invalid_workers"
  | "--workers" :: [], _, _, _ => throw "w11:invalid_workers"
  | "--phases" :: path :: rest, w, _, intern => driverOptions usage rest w (some path) intern
  | "--phases" :: [], _, _, _ => throw usage
  | "--intern" :: spec :: rest, w, phases, intern =>
      driverOptions usage rest w phases (intern ++ spec.splitOn ",")
  | "--intern" :: [], _, _, _ => throw usage
  | rest, w, phases, intern => pure (w, phases, intern, rest)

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

private def compileImage (maps : EmitMaps) (fuel : Nat) (bundle bindings : PackedBytes)
    (internNames : List String) (strEqLane : Bool) (rest : List String) (usage : String) :
    Except String (PackedBytes × Option (String × String)) :=
  match rest with
  | [] => do
    return (← compileRsxWasmBy maps fuel bundle bindings (allowProc := true) (internNames := internNames)
      (strEqLane := strEqLane), none)
  | [path] => do
    let lib := W11.natLibrary
    if internNames.isEmpty then
      let (p, arities, tags, cases) ← compileRsxLrcBoundAbiCases fuel bundle bindings lib (w11NativeSelection lib)
        (groupedApps := true) (allowProc := true)
      return (← emitRsxWasm p arities (maps := maps) (cases := some cases) (strEqLane := strEqLane),
        some (path, tags.render fuel))
    else
      let (p, arities, tags, cases, internTys) ← compileRsxLrcBoundAbiCasesIntern fuel bundle bindings lib internNames
        (w11NativeSelection lib) (groupedApps := true) (allowProc := true)
      return (← emitRsxWasm p arities (maps := maps) (cases := some cases) (internTys := internTys)
        (strEqLane := strEqLane), some (path, tags.render fuel))
  | [path, "--option-abi"] => do
    let lib := W11.natLibrary
    if internNames.isEmpty then
      let (p, arities, tags, cases) ← compileRsxLrcBoundIoAbiCases fuel bundle bindings lib (w11NativeSelection lib)
        (groupedApps := true) (allowProc := true)
      let some noneTag := tags.optionNone | throw "[w11_option_none]"
      let some someTag := tags.optionSome | throw "[w11_option_some]"
      return (← emitRsxWasm p arities (maps := maps) (cases := some cases) (strEqLane := strEqLane),
        some (path, s!"{noneTag} {someTag}\n"))
    else
      let (p, arities, tags, cases, internTys) ← compileRsxLrcBoundIoAbiCasesIntern fuel bundle bindings lib internNames
        (w11NativeSelection lib) (groupedApps := true) (allowProc := true)
      let some noneTag := tags.optionNone | throw "[w11_option_none]"
      let some someTag := tags.optionSome | throw "[w11_option_some]"
      return (← emitRsxWasm p arities (maps := maps) (cases := some cases) (internTys := internTys)
        (strEqLane := strEqLane), some (path, s!"{noneTag} {someTag}\n"))
  | [path, "--io-abi"] => do
    let lib := W11.natLibrary
    if internNames.isEmpty then
      let (p, arities, tags) ← compileRsxLrcBoundIoAbi fuel bundle bindings lib (w11NativeSelection lib)
        (groupedApps := true) (allowProc := true)
      return (← emitRsxWasm p arities (ioEntry := true) (maps := maps) (strEqLane := strEqLane),
        some (path, tags.render fuel))
    else
      let (p, arities, tags, internTys) ← compileRsxLrcBoundIoAbiIntern fuel bundle bindings lib internNames
        (w11NativeSelection lib) (groupedApps := true) (allowProc := true)
      return (← emitRsxWasm p arities (ioEntry := true) (maps := maps) (internTys := internTys)
        (strEqLane := strEqLane), some (path, tags.render fuel))
  | [path, "--io-argv-abi"] => do
    let lib := W11.natLibrary
    if internNames.isEmpty then
      let (p, arities, tags, stringMk) ← compileRsxLrcBoundArgvAbi fuel bundle bindings lib (w11NativeSelection lib)
        (groupedApps := true)
      let config := renderArgvAbi fuel stringMk tags
      let image ← emitRsxWasm p arities (argvEntry := true) (maps := maps)
        (extendedIoTable := tags.outputHandleLock.isSome) (strEqLane := strEqLane)
      return (image, some (path, config))
    else
      let (p, arities, tags, stringMk, internTys) ← compileRsxLrcBoundArgvAbiIntern fuel bundle bindings lib internNames
        (w11NativeSelection lib) (groupedApps := true)
      let config := renderArgvAbi fuel stringMk tags
      let image ← emitRsxWasm p arities (argvEntry := true) (maps := maps)
        (extendedIoTable := tags.outputHandleLock.isSome) (internTys := internTys) (strEqLane := strEqLane)
      return (image, some (path, config))
  | _ => throw usage

-- `unsafe`: the maps of several threads take their times inside `emitRsxWasm` (reports/rsx-lrc/W11Par.lean `timed`).
unsafe def main (args : List String) : IO Unit := do
  if let "--w11-worker" :: workerArgs := args then
    return ← W11Par.workerMain workerArgs
  let usage := "usage: W11Run --checked-receipt RECEIPT [--workers N] [--phases FILE] [--intern NAME,NAME,...] [--str-eq-lane] BUNDLE BINDINGS FUEL OUTPUT [ABI_OUTPUT [--io-abi|--io-argv-abi|--option-abi]]"
  let "--checked-receipt" :: receipt :: args := args
    | throw (IO.userError "[w11_receipt_missing]")
  if let ["--audit-native-targets", bundle, bindings, fuel, dir] := args then
    let some fuel := fuel.toNat? | throw (IO.userError "w11:invalid_fuel")
    let (bundle, bindings) ← readChecked receipt bundle bindings
    return ← writeNativeAudit dir fuel bundle bindings
  if let ["--audit-routes", bundle, bindings, fuel, output] := args then
    let some fuel := fuel.toNat? | throw (IO.userError "w11:invalid_fuel")
    let lib := W11.natLibrary
    let (bundle, bindings) ← readChecked receipt bundle bindings
    let rows ← IO.ofExcept <| auditRsxRoutes fuel bundle bindings (w11NativeSelection lib)
    IO.FS.withFile output .write fun handle => do
      handle.putStrLn "name_key\troute"
      for (name, route) in rows do
        handle.putStrLn s!"{(Lean.Json.arr (nameParts name)).compress}\t{route}"
    return ()
  let lane := args.any fun s => s == "--str-eq-lane"
  let args := args.filter fun s => s != "--str-eq-lane"
  let (workers, phases, internNames, args) ← IO.ofExcept <| driverOptions usage args 1 none []
  let bundlePath :: bindingsPath :: fuel :: output :: rest := args
    | throw (IO.userError usage)
  let some fuel := fuel.toNat? | throw (IO.userError "w11:invalid_fuel")
  let start ← IO.monoMsNow
  let startNanos ← IO.monoNanosNow
  let (bundleRaw, bindingsRaw) ← readCheckedRaw receipt bundlePath bindingsPath
  let clk ← W11Par.newClock
  let (result, abi) ←
    -- The parallel driver does not take the lane bit. With the bit set, compile on one thread.
    if (workers > 1 || phases.isSome) && !lane then
      W11Par.compileImagePar workers clk bundlePath bindingsPath fuel bundleRaw bindingsRaw internNames rest usage
    else
      IO.ofExcept <| compileImage {} fuel (packed bundleRaw) (packed bindingsRaw) internNames lane rest usage
  let outBytes := W11Par.byteArrayOfPacked result
  IO.FS.writeBinFile output outBytes
  if let some (path, cfg) := abi then
    IO.FS.writeFile path cfg
  if let some path := phases then W11Par.writeClock clk ((← IO.monoNanosNow) - startNanos) path
  IO.println s!"wasm_bytes={outBytes.size} compile_ms={(← IO.monoMsNow) - start}"
