import Candidate
import CarbonLrcWire

open Rsx.Lower Rsx.LowerLrc

structure LinkedNatLibrary where
  lib : NatLibrary
  sigs : List (List Int)
  pubs : List Int

def parseNatLink (text : String) : Except String (NatBinOp × Nat) := do
  let [name, ordinal] := text.splitOn "=" | throw s!"nat_library:link:{text}"
  let some slot := ordinal.toNat? | throw s!"nat_library:link:{text}"
  let op ← match name with
    | "pow" => pure NatBinOp.pow
    | "gcd" => pure NatBinOp.gcd
    | "xor" => pure NatBinOp.xor
    | _ => throw s!"nat_library:operation:{name}"
  return (op, slot)

def readNatLibrary (bytes : ByteArray) (links : List (NatBinOp × Nat) := []) :
    Except String LinkedNatLibrary := do
  let h := eatAll [82, 83, 67, 77, 1] (bytes.data.toList.map fun b => Int.ofNat b.toNat)
  unless h.ok == profile.cOk do throw "nat_library:header"
  let n := readLeb h.rest
  unless n.ok == profile.cOk && n.n >= 7 do throw "nat_library:count"
  let sg := readSigs dgNone n.n.toNat [] n.rest
  unless sg.ok == profile.cOk do throw "nat_library:sigs"
  let im := Lrc.fromWire dgNone (List.replicate n.n.toNat 0) sg.ss n.n.toNat sg.rest
  unless im.ok do throw ((im.err.map Lrc.residueName).getD "nat_library:admission")
  for (op, slot) in links do
    unless slot >= 7 && slot < im.n do throw s!"nat_library:link_slot:{slot}"
    unless (links.filter (fun (other, otherSlot) => op == other || slot == otherSlot)).length == 1 do
      throw s!"nat_library:link_duplicate:{slot}"
  return { lib := { decls := im.decls, imageFns := im.n
                    ops := [(.add, 0), (.div, 1), (.mod, 4), (.mul, 5), (.sub, 6)] ++ links
                    preds := [(.beq, 2), (.ble, 3)], wordDigits := some (Lrc.hDigitsGo im.n) }, sigs := sg.ss, pubs := im.pubs }
