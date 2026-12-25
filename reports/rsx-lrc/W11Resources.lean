-- provenance: ours (searched: lib/rt and semantics/Rsx: the runtime and Nat workers are available as definitions and require rendering into a static W11 resource)
import CarbonLrcImage
import Candidate

-- Bootstrap the fixed runtime and Nat workers once. The compiler and its
-- own export use the typed declarations rendered here.
private def renderFn (f : WFn) : String :=
  "{ " ++ s!"params := {repr f.params}, results := {repr f.results}, locals := {repr f.locals}, code := {repr f.code}" ++ " }"

private partial def renderNode (n : Lrc.N) : String :=
  let kids := String.intercalate ", " (n.kids.map renderNode)
  "{ " ++ s!"op := {n.op}, a := ({n.a}), b := ({n.b}), c := ({n.c}), d := ({n.d}), ys := {repr n.ys}, s := {repr n.s}, kids := [{kids}]" ++ " }"

private def renderParam (p : Lrc.Param) : String :=
  "{ " ++ s!"x := {p.x}, borrow := {p.borrow}, ty := ({p.ty})" ++ " }"

private def renderDecl (d : Lrc.Decl) : String :=
  let xs := String.intercalate ", " (d.xs.map renderParam)
  "{ " ++ s!"f := {d.f}, xs := [{xs}], rets := {repr d.rets}, ext := {d.ext}, body := {renderNode d.body}" ++ " }"

private def renderSig (s : List Int) : String :=
  let sg := Lrc.fwSigB dgNone s
  let words := if sg.ok then Lrc.flatWords sg.params else sigCount s
  let refuse := Lrc.sigHasSumWord dgNone (sigCount s) (sigParams s)
  "{ " ++ s!"params := {repr sg.params}, result := {repr sg.result}, parameterWords := {words}, refuse := {refuse}" ++ " }"

private def renderTable {α : Type} (name type : String) (render : α → String)
    (rows : List α) : IO Unit := do
  for (i, row) in rows.enum do
    IO.println s!"private def {name}{i} : {type} := {(render row).replace "\n" " "}"
  let refs := String.intercalate ", " (rows.enum.map fun (i, _) => s!"{name}{i}")
  IO.println s!"def {name} : List {type} := [{refs}]"

def main (args : List String) : IO Unit := do
  let [rows] := args | throw (IO.userError "usage: W11Resources direct-nat-rows.lean")
  let natRows ← IO.FS.readFile rows
  let rt ← runtime "."
  IO.println "import WasmLrcBackend\nimport RsxWasmLower\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace W11"
  renderTable "runtime" "WFn" renderFn rt
  IO.print natRows
  IO.println "def natLibrary : Rsx.LowerLrc.NatLibrary := {"
  IO.println "  decls := natDecls, imageFns := natImageFns, wordDigits := some (Lrc.hDigitsGo natImageFns)"
  IO.println "  ops := [(.add, 0), (.div, 1), (.mod, 4), (.mul, 5), (.sub, 6), (.gcd, 8), (.xor, 15), (.pow, 16)]"
  IO.println "  preds := [(.beq, 2), (.ble, 3)] }"
  IO.println "end W11"
