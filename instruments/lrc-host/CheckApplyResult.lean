-- provenance: ours (searched: NfRec.W9ArrowAllBudgets, instruments/lrc-host/Multi.rsd)
import NfRec.W9ArrowAllBudgets
import Lib.Lrc.ApplyResult

/-- Replay the actual source and production lowering, including readback of
    the function number. A disabled residual-arity check admits their mismatch. -/
def main : IO UInt32 := do
  let ds := NfRec.W9ArrowImage.source
  let source := Lrc.Sem.runEntry ds 0 [] 3 32 .counted 0
  let image := Lrc.Sem.runEntry (Lrc.lowerR2 ds) 0 [] 3 32 .counted 0
  let admission := match Lrc.ApplyResult.validate {} ds with
    | .ok _ => "admitted"
    | .error reason => reason
  let expected := source == .value NfRec.W9ArrowImage.fromSource &&
    image == .value NfRec.W9ArrowImage.fromTarget && source != image &&
    admission == "rsx_lrc:apply_result" && (Lrc.ApplyResult.lower {} ds).isNone
  IO.println s!"W9Arrow source={repr source} image={repr image} admission={admission} pass={expected}"
  return if expected then 0 else 1
