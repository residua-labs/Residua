import CarbonLrcImage
import LowerLrcNative
import LowerLrcNatLibrary
import KnownApply

open Rsx.Lower Rsx.LowerLrc Rsx.LowerCode

private def runtime (root : System.FilePath) : IO (List WFn) := do
  let src ← rtCheckedPath root "lib/rt/V1.rsd"
  let old := rtParseSource (← IO.FS.readFile src)
  unless old.error == 0 do throw (IO.userError s!"runtime:source:{old.error}")
  let src ← rtCheckedPath root "lib/rt/Reuse.rsd"
  let reuse := rtParseExtension old.functions (← IO.FS.readFile src)
  unless reuse.error == 0 do throw (IO.userError s!"runtime:reuse:{reuse.error}")
  let loaded := rtDecodeModule (rtModuleWire (old.functions ++ reuse.functions))
  unless loaded.error == 0 && loaded.functions.length == 17 do
    throw (IO.userError s!"runtime:decode:{loaded.error}")
  let compiled := rtCompileFns (rtPrimRows 16 rtPrimitives) true
    (rtSignaturesOf loaded.functions) loaded.functions 0 []
  unless compiled.error == 0 do throw (IO.userError s!"runtime:compile:{compiled.error}")
  return compiled.fns

def emitImage (repo : System.FilePath) (lib : LinkedNatLibrary) (p : Rsx.LowerLrc.Program) (inputs : Nat) (outPath : System.FilePath) : IO Unit := do
  unless p.imageFns > 0 && (p.decls.enum.all fun (i, d) => i == d.f) do
    throw (IO.userError "rsx_lrc:image_order")
  let lay := (layersFromBits 14274).getD layersOff
  unless lrcOn lay && lay.alloc && lay.facts && !lay.addr64 && !lay.narrow do
    throw (IO.userError "rsx_lrc:image_layers")
  let opts := (if lay.cte then 1 else if lay.fuse then 0 else Lrc.pipelineDefault) +
    (if lay.qbe then 4 else 0) + (if lay.tail then 8 else 0) + (if lay.static then 16 else 0) +
    (if lay.borrow then 0 else 32) + (if lay.dropSpec then 0 else 256)
  let sigs := (Int.ofNat inputs :: List.replicate (inputs + 1) 2) ::
    lib.sigs.drop 1
  let rt ← runtime repo
  let t0 ← IO.monoMsNow
  let region : Lrc.KnownApply.Region := {
    first := p.directBase, applyFn := p.applyFn, imageFns := p.imageFns,
    firstCase := p.firstCase, endCase := p.endCase,
    roots := some (0 :: p.entry :: lib.pubs.map Int.toNat), inlineLimit := some 4096 }
  let reduced := Lrc.KnownApply.optimize region p.decls
  let ts ← IO.monoMsNow
  IO.println s!"rsx_lrc:simplifier rounds={reduced.rounds} visits={reduced.visits} ms={ts - t0}"
  (← IO.getStdout).flush
  let lowered := Lrc.lowerR2Grouped reduced.decls
  let dispatchFirst := runtimeCountWithLayers lay + p.imageFns + reduced.decls.length
  let dispatchCount := lowered.length - reduced.decls.length
  let ds := Lrc.pipelineWith opts p.imageFns lowered
  unless !Lrc.lwAnyR2 ds do throw (IO.userError "rsx_lrc:not_first_order")
  let t1 ← IO.monoMsNow
  IO.println s!"rsx_lrc:pipeline declarations={ds.length} dispatch_first={dispatchFirst} dispatch_count={dispatchCount} ms={t1 - ts}"
  (← IO.getStdout).flush
  let out := lrcModuleWithRt rt lay dgNone sigs p.imageFns (0 :: Int.ofNat p.entry :: lib.pubs) ds
  unless out.ok == profile.cOk do throw (IO.userError s!"rsx_lrc:emission:{out.ok}")
  let bs : ByteArray := ⟨out.bytes.toArray.map fun b => b.toNat.toUInt8⟩
  IO.FS.writeBinFile outPath bs
  IO.println s!"rsx_lrc:emitted declarations={ds.length} bytes={bs.size} ms={(← IO.monoMsNow) - t1}"

private def fromFile (path : System.FilePath) : IO PackedBytes := do
  return PackedBytes.ofBytes (← IO.FS.readBinFile path).data.toList

private def packedSmoke (repo : System.FilePath) (lib : LinkedNatLibrary) (out abiPath : System.FilePath)
    (success grouped : Bool) : IO Unit := do
  let abi : DirectAbi := { packed := 7, nil := 3, cons := 9, ok := 5, error := 4 }
  let ctors := [{ ref := 0, family := 0, tag := if success then abi.ok else abi.error,
                  keep := [false, false, true] }]
  let output := if grouped then DExpr.letE (.clo 128 []) (.apply (.var 0) (.var 2)) else .var 1
  let result := DExpr.apply (.apply (.apply (.ctor 0) .box) .box) output
  let code : List Code := if grouped then
    let anchor := (List.range 129).foldl (fun body f => DExpr.letE (.clo f []) body) .box
    List.replicate 129 { ncap := 0, body := .var 0 } ++ [{ ncap := 0, body := anchor }]
    else []
  let p ← IO.ofExcept (lower 0 code 3 result { ctors } (some lib.lib))
  if grouped then
    let scan := Lrc.lwScanDecls p.decls [] 0
    unless scan.cfs.length >= 129 && scan.cw > 0 do throw (IO.userError "rsx_lrc:dispatch_smoke")
  emitImage repo lib p 3 out
  IO.FS.writeFile abiPath (abi.render 65536)

def main (argv : List String) : IO Unit := do
  match argv with
  | [repo, limbs, out] =>
    let lib ← IO.ofExcept (readNatLibrary (← IO.FS.readBinFile limbs))
    let p ← IO.ofExcept (lower 0 [{ ncap := 0, body := .var 0 }] 1 (.apply (.clo 0 []) (.var 0)) {} (some lib.lib))
    emitImage repo lib p 1 out
  | [repo, limbs, out, abi, "packed-ok"] =>
    let lib ← IO.ofExcept (readNatLibrary (← IO.FS.readBinFile limbs))
    packedSmoke repo lib out abi true false
  | [repo, limbs, out, abi, "packed-error"] =>
    let lib ← IO.ofExcept (readNatLibrary (← IO.FS.readBinFile limbs))
    packedSmoke repo lib out abi false false
  | [repo, limbs, out, abi, "packed-grouped"] =>
    let lib ← IO.ofExcept (readNatLibrary (← IO.FS.readBinFile limbs))
    packedSmoke repo lib out abi true true
  | repo :: limbs :: out :: abi :: rsx :: bindings :: options =>
    let (shapes, options) ← match options with
      | first :: rest =>
        if first.startsWith "ctor-shapes=" then
          let path := first.drop "ctor-shapes=".length
          let headers ← IO.ofExcept (readExportCtors (← IO.FS.readFile path))
          IO.println s!"rsx_lrc:constructor_headers={headers.size}"
          pure (some headers, rest)
        else pure (none, options)
      | _ => pure (none, options)
    let links ← IO.ofExcept (options.mapM parseNatLink)
    let lib ← IO.ofExcept (readNatLibrary (← IO.FS.readBinFile limbs) links)
    let t0 ← IO.monoMsNow
    let (p, tags) ← IO.ofExcept (compileRsxLrcImage 65536 (← fromFile rsx) (← fromFile bindings) lib.lib shapes)
    IO.println s!"rsx_lrc:admitted declarations={p.decls.length} globals={p.globalFns} ms={(← IO.monoMsNow) - t0}"
    (← IO.getStdout).flush
    emitImage repo lib p 3 out
    IO.FS.writeFile abi (tags.render 65536)
  | _ => throw (IO.userError "usage: repo limbs out [abi (packed-ok | packed-error | packed-grouped | rsx bindings [ctor-shapes=path] [op=slot ...])]")
