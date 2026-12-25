import Residua.Bootstrap.R2.SCM
import Residua.Bootstrap.IR

/-!
# EVAL-LEAN-0 r2 (S4 revision 2, UINT64-0): typed RSCM decoder (tags 64 to 77 added)

The file `RscmDecode.lean` over `Residua.Bootstrap.R2.SCM`; the only change is the fourteen width-64 tags
(docs/EMITTER.md "RSCM revision UINT64-0 (W row)").

# EVAL-LEAN-0: typed RSCM decoder (Array-byte, O(n); EVALLEAN-DECODE-0 / R012)

Decodes the bytes of `SCMSourceWire.encode` back into a checked
`SCMPrograms S S`, so the everyday engine (`evallean`) loads any emitted
program without re-elaborating Lean per program.  The wire grammar is the
frozen format of `SCMSourceWire`/`BootTypeWire` (tag-first, shortest LEB
lengths, `Bundle` leaves).  BootTy/Ctx/SigTable are plain data and every wire
node carries its static types, so the decoder rebuilds the intrinsically typed
`SCMExpr` by decoding those types and casting along decidable equality.

Every failure is a named refusal: `[rscm_truncated]`, `[rscm_bad_tag]`,
`[rscm_bad_leb]`, `[rscm_bad_header]`, `[rscm_bad_leaf]`, `[rscm_fuel]`,
`[rscm_index_out_of_range]`, `[rscm_type_mismatch]`,
`[rscm_field_name_mismatch]`, `[rscm_trailing_bytes]`.

## Buffer representation (R012 fix)

`B := Array UInt8` (was `List UInt8`): `get8` is an O(1) index instead of
`bs.length`+`bs[i]` list traversal per byte, and `rscmD` reads offset 5
directly instead of copying `bs.drop 5` — decode is one forward pass over the
input, O(n) instead of O(n²) (R012: 530 KB took ~18–20 min).  Structural
recursion on `Nat` fuel / `List` (`lebD.go`, `bytesLoop`, `asciiChars?`,
`typesDLoop`/`fieldsDLoop`/`bootTyD`, `argsDLoop`/`branchesDLoop`/`exprD`)
replaces `mutual … termination_by` and `ByteArray.mk` inside decode, so the
same code also reduces in the kernel by `rfl` for the cert stack.  The wire
grammar and every decoder rule are unchanged from the `List UInt8` decoder.

## Byte-identity invariant (SOURCE-CERT-0 r5, item 6)

`lean/rsd-cert/Residua/EvalLean/RscmDecode.lean` is a byte-identical copy of
this file — the cert stack's tracked upstream copy; keep them equal on every
edit.  `lean/rsd-cert/Residua/EvalLean/RscmDecodeArr.lean` is the companion
cert variant (pinned SHA-256 `aa32be46…059b0` in reports/SOURCE-CERT-0.r5B.md);
this file's code now matches it modulo the module docstring.
-/

namespace Residua.EvalLean.R2

open Residua.Bootstrap.IR Residua.Bootstrap.R2.SCM

/-! ## Decidable equality on BootTy (neither IR nor SCM derives one) -/

mutual
  def bootTyEqDec : (a b : BootTy) → Decidable (a = b)
    | .i64, .i64 => isTrue rfl
    | .i64, .bool => isFalse (fun c => nomatch c)
    | .i64, .str => isFalse (fun c => nomatch c)
    | .i64, .bytes => isFalse (fun c => nomatch c)
    | .i64, .list _ => isFalse (fun c => nomatch c)
    | .i64, .pair _ _ => isFalse (fun c => nomatch c)
    | .i64, .sum _ => isFalse (fun c => nomatch c)
    | .i64, .record _ => isFalse (fun c => nomatch c)
    | .i64, .option _ => isFalse (fun c => nomatch c)
    | .i64, .residue _ => isFalse (fun c => nomatch c)
    | .bool, .bool => isTrue rfl
    | .bool, .i64 => isFalse (fun c => nomatch c)
    | .bool, .str => isFalse (fun c => nomatch c)
    | .bool, .bytes => isFalse (fun c => nomatch c)
    | .bool, .list _ => isFalse (fun c => nomatch c)
    | .bool, .pair _ _ => isFalse (fun c => nomatch c)
    | .bool, .sum _ => isFalse (fun c => nomatch c)
    | .bool, .record _ => isFalse (fun c => nomatch c)
    | .bool, .option _ => isFalse (fun c => nomatch c)
    | .bool, .residue _ => isFalse (fun c => nomatch c)
    | .str, .str => isTrue rfl
    | .str, .i64 => isFalse (fun c => nomatch c)
    | .str, .bool => isFalse (fun c => nomatch c)
    | .str, .bytes => isFalse (fun c => nomatch c)
    | .str, .list _ => isFalse (fun c => nomatch c)
    | .str, .pair _ _ => isFalse (fun c => nomatch c)
    | .str, .sum _ => isFalse (fun c => nomatch c)
    | .str, .record _ => isFalse (fun c => nomatch c)
    | .str, .option _ => isFalse (fun c => nomatch c)
    | .str, .residue _ => isFalse (fun c => nomatch c)
    | .bytes, .bytes => isTrue rfl
    | .bytes, .i64 => isFalse (fun c => nomatch c)
    | .bytes, .bool => isFalse (fun c => nomatch c)
    | .bytes, .str => isFalse (fun c => nomatch c)
    | .bytes, .list _ => isFalse (fun c => nomatch c)
    | .bytes, .pair _ _ => isFalse (fun c => nomatch c)
    | .bytes, .sum _ => isFalse (fun c => nomatch c)
    | .bytes, .record _ => isFalse (fun c => nomatch c)
    | .bytes, .option _ => isFalse (fun c => nomatch c)
    | .bytes, .residue _ => isFalse (fun c => nomatch c)
    | .list a, .list b =>
      match bootTyEqDec a b with
      | isTrue h => isTrue (congrArg BootTy.list h)
      | isFalse h => isFalse (fun c => h (BootTy.list.inj c))
    | .list _, .i64 => isFalse (fun c => nomatch c)
    | .list _, .bool => isFalse (fun c => nomatch c)
    | .list _, .str => isFalse (fun c => nomatch c)
    | .list _, .bytes => isFalse (fun c => nomatch c)
    | .list _, .pair _ _ => isFalse (fun c => nomatch c)
    | .list _, .sum _ => isFalse (fun c => nomatch c)
    | .list _, .record _ => isFalse (fun c => nomatch c)
    | .list _, .option _ => isFalse (fun c => nomatch c)
    | .list _, .residue _ => isFalse (fun c => nomatch c)
    | .pair a₁ a₂, .pair b₁ b₂ =>
      match bootTyEqDec a₁ b₁, bootTyEqDec a₂ b₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun c => h₁ (by cases c; simp_all))
      | _, isFalse h₂ => isFalse (fun c => h₂ (by cases c; simp_all))
    | .pair _ _, .i64 => isFalse (fun c => nomatch c)
    | .pair _ _, .bool => isFalse (fun c => nomatch c)
    | .pair _ _, .str => isFalse (fun c => nomatch c)
    | .pair _ _, .bytes => isFalse (fun c => nomatch c)
    | .pair _ _, .list _ => isFalse (fun c => nomatch c)
    | .pair _ _, .sum _ => isFalse (fun c => nomatch c)
    | .pair _ _, .record _ => isFalse (fun c => nomatch c)
    | .pair _ _, .option _ => isFalse (fun c => nomatch c)
    | .pair _ _, .residue _ => isFalse (fun c => nomatch c)
    | .sum as, .sum bs =>
      match tyListEqDec as bs with
      | isTrue h => isTrue (congrArg BootTy.sum h)
      | isFalse h => isFalse (fun c => h (BootTy.sum.inj c))
    | .sum _, .i64 => isFalse (fun c => nomatch c)
    | .sum _, .bool => isFalse (fun c => nomatch c)
    | .sum _, .str => isFalse (fun c => nomatch c)
    | .sum _, .bytes => isFalse (fun c => nomatch c)
    | .sum _, .list _ => isFalse (fun c => nomatch c)
    | .sum _, .pair _ _ => isFalse (fun c => nomatch c)
    | .sum _, .record _ => isFalse (fun c => nomatch c)
    | .sum _, .option _ => isFalse (fun c => nomatch c)
    | .sum _, .residue _ => isFalse (fun c => nomatch c)
    | .record fs, .record gs =>
      match fieldsEqDec fs gs with
      | isTrue h => isTrue (congrArg BootTy.record h)
      | isFalse h => isFalse (fun c => h (BootTy.record.inj c))
    | .record _, .i64 => isFalse (fun c => nomatch c)
    | .record _, .bool => isFalse (fun c => nomatch c)
    | .record _, .str => isFalse (fun c => nomatch c)
    | .record _, .bytes => isFalse (fun c => nomatch c)
    | .record _, .list _ => isFalse (fun c => nomatch c)
    | .record _, .pair _ _ => isFalse (fun c => nomatch c)
    | .record _, .sum _ => isFalse (fun c => nomatch c)
    | .record _, .option _ => isFalse (fun c => nomatch c)
    | .record _, .residue _ => isFalse (fun c => nomatch c)
    | .option a, .option b =>
      match bootTyEqDec a b with
      | isTrue h => isTrue (congrArg BootTy.option h)
      | isFalse h => isFalse (fun c => h (BootTy.option.inj c))
    | .option _, .i64 => isFalse (fun c => nomatch c)
    | .option _, .bool => isFalse (fun c => nomatch c)
    | .option _, .str => isFalse (fun c => nomatch c)
    | .option _, .bytes => isFalse (fun c => nomatch c)
    | .option _, .list _ => isFalse (fun c => nomatch c)
    | .option _, .pair _ _ => isFalse (fun c => nomatch c)
    | .option _, .sum _ => isFalse (fun c => nomatch c)
    | .option _, .record _ => isFalse (fun c => nomatch c)
    | .option _, .residue _ => isFalse (fun c => nomatch c)
    | .residue a, .residue b =>
      match bootTyEqDec a b with
      | isTrue h => isTrue (congrArg BootTy.residue h)
      | isFalse h => isFalse (fun c => h (BootTy.residue.inj c))
    | .residue _, .i64 => isFalse (fun c => nomatch c)
    | .residue _, .bool => isFalse (fun c => nomatch c)
    | .residue _, .str => isFalse (fun c => nomatch c)
    | .residue _, .bytes => isFalse (fun c => nomatch c)
    | .residue _, .list _ => isFalse (fun c => nomatch c)
    | .residue _, .pair _ _ => isFalse (fun c => nomatch c)
    | .residue _, .sum _ => isFalse (fun c => nomatch c)
    | .residue _, .record _ => isFalse (fun c => nomatch c)
    | .residue _, .option _ => isFalse (fun c => nomatch c)

  def tyListEqDec : (as bs : List BootTy) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match bootTyEqDec a b, tyListEqDec as bs with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun c => h₁ (by cases c; simp_all))
      | _, isFalse h₂ => isFalse (fun c => h₂ (by cases c; simp_all))
    | [], _ :: _ | _ :: _, [] => isFalse (fun c => nomatch c)

  def fieldsEqDec : (fs gs : List (String × BootTy)) → Decidable (fs = gs)
    | [], [] => isTrue rfl
    | (n₁, t₁) :: fs, (n₂, t₂) :: gs =>
      match (inferInstanceAs (Decidable (n₁ = n₂))), bootTyEqDec t₁ t₂, fieldsEqDec fs gs with
      | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by rw [h₁, h₂, h₃])
      | isFalse h₁, _, _ => isFalse (fun c => h₁ (by cases c; simp_all))
      | _, isFalse h₂, _ => isFalse (fun c => h₂ (by cases c; simp_all))
      | _, _, isFalse h₃ => isFalse (fun c => h₃ (by cases c; simp_all))
    | [], _ :: _ | _ :: _, [] => isFalse (fun c => nomatch c)
end

instance : DecidableEq BootTy := bootTyEqDec

/-! ## Wire primitives -/

abbrev Dx α := Except String α
abbrev B := Array UInt8

def refuse (msg : String) : Dx α := .error msg

/-- cast an expression along decidable type equality, or refuse by name -/
def castTo {S G w t} (e : SCMExpr S G w) : Dx (SCMExpr S G t) :=
  match (inferInstanceAs (Decidable (w = t))) with
  | isTrue h => .ok (h ▸ e)
  | isFalse _ => refuse "[rscm_type_mismatch]"

def get8 (bs : B) (i : Nat) : Dx UInt8 :=
  if h : i < bs.size then .ok bs[i] else refuse "[rscm_truncated]"

def lebD (bs : B) (i : Nat) : Dx (Nat × Nat) :=
  let rec go : Nat → Nat → Nat → Nat → Dx (Nat × Nat)
    | 0, _, _, _ => refuse "[rscm_bad_leb]"
    | rem + 1, i, acc, shift => do
      let b ← get8 bs i
      let acc' := acc + ((b.toNat % 128) : Nat) * (2 ^ shift)
      if b.toNat < 128 then return (acc', i + 1)
      else go rem (i + 1) acc' (shift + 7)
  go 10 i 0 0

def leafI64D (bs : B) (i : Nat) : Dx (Int × Nat) := do
  let tag ← get8 bs i
  unless tag == 0 do refuse "[rscm_bad_leaf]"
  let b0 ← get8 bs (i + 1); let b1 ← get8 bs (i + 2)
  let b2 ← get8 bs (i + 3); let b3 ← get8 bs (i + 4)
  let b4 ← get8 bs (i + 5); let b5 ← get8 bs (i + 6)
  let b6 ← get8 bs (i + 7); let b7 ← get8 bs (i + 8)
  let u : Nat := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
    + b4.toNat * 4294967296 + b5.toNat * 1099511627776
    + b6.toNat * 281474976710656 + b7.toNat * 72057594037927936
  let n : Int := if 9223372036854775808 ≤ u then (u : Int) - 18446744073709551616 else (u : Int)
  return (n, i + 9)

def bytesLoop (bs : B) (i : Nat) : Nat → Dx (List UInt8)
  | 0 => return []
  | m + 1 => do
    let b ← get8 bs i
    let rest ← bytesLoop bs (i + 1) m
    return (b :: rest)

def leafBytesD (bs : B) (i : Nat) : Dx (List UInt8 × Nat) := do
  let tag ← get8 bs i
  unless tag == 1 do refuse "[rscm_bad_leaf]"
  let (n, i') ← lebD bs (i + 1)
  if i' + n > bs.size then refuse "[rscm_truncated]"
  let cs ← bytesLoop bs i' n
  return (cs, i' + n)

def asciiChars? : List UInt8 → Option (List Char)
  | [] => some []
  | b :: rest =>
    if b.toNat < 128 then
      match asciiChars? rest with
      | some cs => some (Char.ofNat b.toNat :: cs)
      | none => none
    else none

def leafStrD (bs : B) (i : Nat) : Dx (String × Nat) := do
  let (cs, i') ← leafBytesD bs i
  match asciiChars? cs with
  | some chars => return (String.mk chars, i')
  | none =>
    match String.fromUTF8? (ByteArray.mk cs.toArray) with
    | some s => return (s, i')
    | none => refuse "[rscm_bad_leaf]"

/-! ## Types on the wire (fuel because the recursion is over the byte prefix) -/

def typesDLoop (tyFn : Nat → Dx (BootTy × Nat)) (i : Nat) : Nat → Dx (List BootTy × Nat)
  | 0 => return ([], i)
  | m + 1 => do
    let (t, j) ← tyFn i
    let (ts, j') ← typesDLoop tyFn j m
    return (t :: ts, j')

def fieldsDLoop (tyFn : Nat → Dx (BootTy × Nat)) (bs : B) (i : Nat) :
    Nat → Dx (List (String × BootTy) × Nat)
  | 0 => return ([], i)
  | m + 1 => do
    let (name, j) ← leafStrD bs i
    let (t, j') ← tyFn j
    let (fs, j'') ← fieldsDLoop tyFn bs j' m
    return ((name, t) :: fs, j'')

def bootTyD (fuel : Nat) (bs : B) (i : Nat) : Dx (BootTy × Nat) :=
  match fuel with
  | 0 => refuse "[rscm_fuel]"
  | fuel + 1 => do
    let tag ← get8 bs i
    let j := i + 1
    match tag.toNat with
    | 0 => return (.i64, j)
    | 1 => return (.bool, j)
    | 2 => return (.str, j)
    | 3 => return (.bytes, j)
    | 4 => do let (t, j') ← bootTyD fuel bs j; return (.list t, j')
    | 11 => do  -- WIRE-SEQ-0 rev 2: a fixed-width scalar, the width byte, then it means i64
              let _ ← get8 bs j
              return (.i64, j + 1)
    | 10 => do  -- WIRE-SEQ-0: sequence kind and width bytes, then the element; it means the list
              let _ ← get8 bs j
              let _ ← get8 bs (j + 1)
              let (t, j') ← bootTyD fuel bs (j + 2); return (.list t, j')
    | 5 => do let (a, j') ← bootTyD fuel bs j
              let (b, j'') ← bootTyD fuel bs j'
              return (.pair a b, j'')
    | 6 => do let (n, j') ← lebD bs j; let (ts, j'') ← typesDLoop (bootTyD fuel bs) j' n; return (.sum ts, j'')
    | 7 => do let (n, j') ← lebD bs j; let (fs, j'') ← fieldsDLoop (bootTyD fuel bs) bs j' n; return (.record fs, j'')
    | 8 => do let (t, j') ← bootTyD fuel bs j; return (.option t, j')
    | 9 => do let (t, j') ← bootTyD fuel bs j; return (.residue t, j')
    | _ => refuse "[rscm_bad_tag]"

def typesD (fuel : Nat) (bs : B) (i : Nat) (n : Nat) : Dx (List BootTy × Nat) :=
  typesDLoop (bootTyD fuel bs) i n

def fieldsD (fuel : Nat) (bs : B) (i : Nat) (n : Nat) : Dx (List (String × BootTy) × Nat) :=
  fieldsDLoop (bootTyD fuel bs) bs i n

def sigTableDAt (bs : B) (start : Nat) : Dx (SigTable × Nat) := do
  let (count, i) ← lebD bs start
  let rec go (i : Nat) (k : Nat) : Dx (SigTable × Nat) :=
    match k with
    | 0 => return ([], i)
    | m+1 => do
      let (n, j) ← lebD bs i
      let (ctx, j') ← typesD 256 bs j n
      let (rty, j'') ← bootTyD 256 bs j'
      let (rest, j''') ← go j'' m
      return ((ctx, rty) :: rest, j''')
  go i count

def sigTableD (bs : B) : Dx (SigTable × Nat) :=
  sigTableDAt bs 0

/-! ## Expressions -/

def argsDLoop {S : SigTable} {G : Ctx}
    (exprFn : (G' : Ctx) → (t' : BootTy) → Nat → Dx (SCMExpr S G' t' × Nat))
    (bs : B) (i : Nat) : (cs : Ctx) → Dx (SCMArgs S G cs × Nat)
  | [] => do
    let tag ← get8 bs i
    unless tag == 0 do refuse "[rscm_bad_tag]"
    return (.nil, i + 1)
  | c :: rest => do
    let tag ← get8 bs i
    unless tag == 1 do refuse "[rscm_bad_tag]"
    let (a, j) ← exprFn G c (i + 1)
    let (as, j') ← argsDLoop exprFn bs j rest
    return (.cons a as, j')

def branchesDLoop {S : SigTable}
    (exprFn : (G' : Ctx) → (t' : BootTy) → Nat → Dx (SCMExpr S G' t' × Nat))
    (G : Ctx) (t : BootTy) (bs : B) (i : Nat) : (ts : List BootTy) → Dx (SCMBranches S G ts t × Nat)
  | [] => do
    let tag ← get8 bs i
    unless tag == 0 do refuse "[rscm_bad_tag]"
    return (.nil, i + 1)
  | h :: rest => do
    let tag ← get8 bs i
    unless tag == 1 do refuse "[rscm_bad_tag]"
    let (b, j) ← exprFn (h :: G) t (i + 1)
    let (brs, j') ← branchesDLoop exprFn G t bs j rest
    return (.cons b brs, j')

def exprD (fuel : Nat) (S : SigTable) (G : Ctx) (t : BootTy) (bs : B) (i : Nat) :
    Dx (SCMExpr S G t × Nat) :=
  match fuel with
  | 0 => refuse "[rscm_fuel]"
  | fuel+1 => do
    let tag ← get8 bs i
    let j := i + 1
    match tag.toNat with
    | 0 => do  -- litI
      let (n, j') ← leafI64D bs j
      let e ← castTo (SCMExpr.litI n)
      return (e, j')
    | 1 => do  -- litB
      let b ← get8 bs j
      let e ← castTo (SCMExpr.litB (b == 1))
      return (e, j + 1)
    | 2 => do  -- litS
      let (s, j') ← leafStrD bs j
      let e ← castTo (SCMExpr.litS s)
      return (e, j')
    | 3 => do  -- var
      let (k, j') ← lebD bs j
      match Nat.decLt k G.length with
      | isFalse _ => refuse "[rscm_index_out_of_range]"
      | isTrue hk =>
        match (inferInstanceAs (Decidable ((G.get ⟨k, hk⟩) = t))) with
        | isTrue h => return (h ▸ (SCMExpr.var ⟨k, hk⟩), j')
        | isFalse _ => refuse "[rscm_type_mismatch]"
    | 4 => do  -- let1
      let (a, j') ← bootTyD 256 bs j
      let (v, j'') ← exprD fuel S G a bs j'
      let (b, j''') ← exprD fuel S (a :: G) t bs j''
      return (.let1 v b, j''')
    | 5 => do  -- ifE
      let (c, j') ← exprD fuel S G .bool bs j
      let (a, j'') ← exprD fuel S G t bs j'
      let (b, j''') ← exprD fuel S G t bs j''
      return (.ifE c a b, j''')
    | 6 | 7 | 8 => do  -- add, sub, mul
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (match tag.toNat with
        | 6 => SCMExpr.add a b | 7 => SCMExpr.sub a b | _ => SCMExpr.mul a b)
      return (e, j'')
    | 9 => do  -- neg
      let (a, j') ← exprD fuel S G .i64 bs j
      let e ← castTo (SCMExpr.neg a)
      return (e, j')
    | 10 | 11 => do  -- divE, modE
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (if tag.toNat == 10 then SCMExpr.divE a b else SCMExpr.modE a b)
      return (e, j'')
    | 12 | 13 => do  -- lt, gt
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (if tag.toNat == 12 then SCMExpr.lt a b else SCMExpr.gt a b)
      return (e, j'')
    | 14 => do  -- eqE (operand type first, operands second)
      let (w, j') ← bootTyD 256 bs j
      let (a, j'') ← exprD fuel S G w bs j'
      let (b, j''') ← exprD fuel S G w bs j''
      let e ← castTo (SCMExpr.eqE a b)
      return (e, j''')
    | 15 | 16 => do  -- andE, orE
      let (a, j') ← exprD fuel S G .bool bs j
      let (b, j'') ← exprD fuel S G .bool bs j'
      let e ← castTo (if tag.toNat == 15 then SCMExpr.andE a b else SCMExpr.orE a b)
      return (e, j'')
    | 17 => do  -- notE
      let (a, j') ← exprD fuel S G .bool bs j
      let e ← castTo (SCMExpr.notE a)
      return (e, j')
    | 18 => do  -- strLen
      let (a, j') ← exprD fuel S G .str bs j
      let e ← castTo (SCMExpr.strLen a)
      return (e, j')
    | 19 => do  -- strSplit
      let (a, j') ← exprD fuel S G .str bs j
      let (b, j'') ← exprD fuel S G .str bs j'
      let e ← castTo (SCMExpr.strSplit a b)
      return (e, j'')
    | 20 => do  -- strSubstring
      let (a, j') ← exprD fuel S G .str bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let (c, j''') ← exprD fuel S G .i64 bs j''
      let e ← castTo (SCMExpr.strSubstring a b c)
      return (e, j''')
    | 21 => do  -- strToInt
      let (a, j') ← exprD fuel S G .str bs j
      let e ← castTo (SCMExpr.strToInt a)
      return (e, j')
    | 22 => do  -- emptyList
      match t with
      | .list a =>
        let e ← castTo (SCMExpr.emptyList (t := a))
        return (e, j)
      | _ => refuse "[rscm_type_mismatch]"
    | 23 => do  -- listSingleton
      match t with
      | .list a =>
        let (v, j') ← exprD fuel S G a bs j
        let e ← castTo (SCMExpr.listSingleton v)
        return (e, j')
      | _ => refuse "[rscm_type_mismatch]"
    | 24 => do  -- listLen
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .list a =>
        let (v, j'') ← exprD fuel S G (.list a) bs j'
        let e ← castTo (SCMExpr.listLen v)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 25 => do  -- listFirst
      match t with
      | .option a =>
        let (v, j') ← exprD fuel S G (.list a) bs j
        let e ← castTo (SCMExpr.listFirst v)
        return (e, j')
      | _ => refuse "[rscm_type_mismatch]"
    | 26 => do  -- listAppend
      match t with
      | .list a =>
        let (x, j') ← exprD fuel S G (.list a) bs j
        let (y, j'') ← exprD fuel S G (.list a) bs j'
        let e ← castTo (SCMExpr.listAppend x y)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 27 => do  -- listDrop
      match t with
      | .list a =>
        let (n, j') ← exprD fuel S G .i64 bs j
        let (v, j'') ← exprD fuel S G (.list a) bs j'
        let e ← castTo (SCMExpr.listDrop n v)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 28 => do  -- pairE
      match t with
      | .pair a b =>
        let (x, j') ← exprD fuel S G a bs j
        let (y, j'') ← exprD fuel S G b bs j'
        let e ← castTo (SCMExpr.pairE x y)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 29 => do  -- fstE
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .pair a b =>
        let (p, j'') ← exprD fuel S G (.pair a b) bs j'
        let e ← castTo (SCMExpr.fstE p)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 30 => do  -- sndE
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .pair a b =>
        let (p, j'') ← exprD fuel S G (.pair a b) bs j'
        let e ← castTo (SCMExpr.sndE p)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 31 => do  -- inj
      match t with
      | .sum ts =>
        let (k, j') ← lebD bs j
        match Nat.decLt k ts.length with
        | isFalse _ => refuse "[rscm_index_out_of_range]"
        | isTrue hk =>
          let (p, j'') ← exprD fuel S G (ts.get ⟨k, hk⟩) bs j'
          let e ← castTo (SCMExpr.inj ⟨k, hk⟩ p)
          return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 32 => do  -- matchE
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .sum ts =>
        let (a, j'') ← exprD fuel S G (.sum ts) bs j'
        let (brs, j''') ← branchesDLoop (fun G' t' i' => exprD fuel S G' t' bs i') G t bs j'' ts
        return (.matchE a brs, j''')
      | _ => refuse "[rscm_type_mismatch]"
    | 33 => do  -- recNil
      match t with
      | .record fs =>
        unless fs.isEmpty do refuse "[rscm_type_mismatch]"
        let e ← castTo SCMExpr.recNil
        return (e, j)
      | _ => refuse "[rscm_type_mismatch]"
    | 34 => do  -- recCons
      match t with
      | .record ((fn, ft) :: fs) =>
        let (name, j') ← leafStrD bs j
        unless name == fn do refuse "[rscm_field_name_mismatch]"
        let (v, j'') ← exprD fuel S G ft bs j'
        let (r, j''') ← exprD fuel S G (.record fs) bs j''
        let e ← castTo (SCMExpr.recCons fn v r)
        return (e, j''')
      | _ => refuse "[rscm_type_mismatch]"
    | 35 => do  -- field
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .record fs =>
        let (k, j'') ← lebD bs j'
        match Nat.decLt k fs.length with
        | isFalse _ => refuse "[rscm_index_out_of_range]"
        | isTrue hk =>
          let (p, j''') ← exprD fuel S G (.record fs) bs j''
          let e ← castTo (SCMExpr.field p ⟨k, hk⟩)
          return (e, j''')
      | _ => refuse "[rscm_type_mismatch]"
    | 36 => do  -- someE
      match t with
      | .option a =>
        let (v, j') ← exprD fuel S G a bs j
        let e ← castTo (SCMExpr.someE v)
        return (e, j')
      | _ => refuse "[rscm_type_mismatch]"
    | 37 => do  -- noneE
      match t with
      | .option a =>
        let e ← castTo (SCMExpr.noneE (t := a))
        return (e, j)
      | _ => refuse "[rscm_type_mismatch]"
    | 38 => do  -- isSomeE
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .option a =>
        let (v, j'') ← exprD fuel S G (.option a) bs j'
        let e ← castTo (SCMExpr.isSomeE v)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 39 => do  -- unwrapSome (no type on the wire)
      let (v, j') ← exprD fuel S G (.option t) bs j
      return (.unwrapSome v, j')
    | 40 => do  -- okE
      match t with
      | .residue a =>
        let (v, j') ← exprD fuel S G a bs j
        let e ← castTo (SCMExpr.okE v)
        return (e, j')
      | _ => refuse "[rscm_type_mismatch]"
    | 41 => do  -- residueE
      match t with
      | .residue a =>
        let (n, j') ← leafI64D bs j
        let e ← castTo (SCMExpr.residueE (t := a) n)
        return (e, j')
      | _ => refuse "[rscm_type_mismatch]"
    | 42 => do  -- isResidueE
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .residue a =>
        let (v, j'') ← exprD fuel S G (.residue a) bs j'
        let e ← castTo (SCMExpr.isResidueE v)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 43 => do  -- getResidue
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .residue a =>
        let (v, j'') ← exprD fuel S G (.residue a) bs j'
        let e ← castTo (SCMExpr.getResidue v)
        return (e, j'')
      | _ => refuse "[rscm_type_mismatch]"
    | 44 => do  -- getOk (no type on the wire)
      let (v, j') ← exprD fuel S G (.residue t) bs j
      return (.getOk v, j')
    | 45 => do  -- packBytes
      let (v, j') ← exprD fuel S G (.list .i64) bs j
      let e ← castTo (SCMExpr.packBytes v)
      return (e, j')
    | 46 => do  -- bytesLen
      let (v, j') ← exprD fuel S G .bytes bs j
      let e ← castTo (SCMExpr.bytesLen v)
      return (e, j')
    | 47 => do  -- bytesConcat
      let (x, j') ← exprD fuel S G .bytes bs j
      let (y, j'') ← exprD fuel S G .bytes bs j'
      let e ← castTo (SCMExpr.bytesConcat x y)
      return (e, j'')
    | 48 => do  -- bytesSlice
      let (x, j') ← exprD fuel S G .bytes bs j
      let (a, j'') ← exprD fuel S G .i64 bs j'
      let (b, j''') ← exprD fuel S G .i64 bs j''
      let e ← castTo (SCMExpr.bytesSlice x a b)
      return (e, j''')
    | 49 => do  -- contentHash
      let (v, j') ← exprD fuel S G .bytes bs j
      let e ← castTo (SCMExpr.contentHash v)
      return (e, j')
    | 50 => do  -- boundedFold (body binds element at 0, accumulator at 1)
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .list a =>
        let (xs, j'') ← exprD fuel S G (.list a) bs j'
        let (z, j''') ← exprD fuel S G t bs j''
        let (body, j4) ← exprD fuel S (a :: t :: G) t bs j'''
        return (.boundedFold xs z body, j4)
      | _ => refuse "[rscm_type_mismatch]"
    | 51 => do  -- boundedFix (cond and step bind state at 0)
      let (s', j') ← bootTyD 256 bs j
      match (inferInstanceAs (Decidable (fixResultTy s' = t))) with
      | isTrue h =>
        let (c, j'') ← exprD fuel S (s' :: G) .bool bs j'
        let (b, j''') ← exprD fuel S (s' :: G) s' bs j''
        let (z, j4) ← exprD fuel S G s' bs j'''
        let (n, k) ← exprD fuel S G .i64 bs j4
        return (h ▸ (SCMExpr.boundedFix (s := s') c b z n), k)
      | isFalse _ => refuse "[rscm_type_mismatch]"
    | 52 => do  -- call
      let (k, j') ← lebD bs j
      match Nat.decLt k S.length with
      | isFalse _ => refuse "[rscm_index_out_of_range]"
      | isTrue hk =>
        let sig := S.get ⟨k, hk⟩
        let (as, j'') ← argsDLoop (fun G' t' i' => exprD fuel S G' t' bs i') bs j' sig.1
        let e ← castTo (SCMExpr.call ⟨k, hk⟩ as)
        return (e, j'')
    | 64 => do  -- litW: tag and 8 bytes, little endian, unsigned (UINT64-0)
      let mut n : Nat := 0
      for k in [0:8] do
        let b ← get8 bs (j + k)
        n := n + b.toNat * 256 ^ k
      let e ← castTo (SCMExpr.litW (UInt64.ofNat n))
      return (e, j + 8)
    | 65 | 66 | 67 | 68 | 69 | 72 | 73 | 74 | 76 | 77 => do  -- the binary word operators
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (match tag.toNat with
        | 65 => SCMExpr.wAdd a b | 66 => SCMExpr.wSub a b | 67 => SCMExpr.wMul a b
        | 68 => SCMExpr.wDiv a b | 69 => SCMExpr.wMod a b | 72 => SCMExpr.wAnd a b
        | 73 => SCMExpr.wOr a b | 74 => SCMExpr.wXor a b | 76 => SCMExpr.wShl a b
        | _ => SCMExpr.wShr a b)
      return (e, j'')
    | 70 | 71 => do  -- wLt, wLe
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (if tag.toNat == 70 then SCMExpr.wLt a b else SCMExpr.wLe a b)
      return (e, j'')
    | 75 => do  -- wNot
      let (a, j') ← exprD fuel S G .i64 bs j
      let e ← castTo (SCMExpr.wNot a)
      return (e, j')
    | 78 | 79 | 80 | 81 => do  -- fAdd, fSub, fMul, fDiv
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (match tag.toNat with
        | 78 => SCMExpr.fAdd a b | 79 => SCMExpr.fSub a b
        | 80 => SCMExpr.fMul a b | _ => SCMExpr.fDiv a b)
      return (e, j'')
    | 82 | 83 | 84 => do  -- fLt, fLe, fEq
      let (a, j') ← exprD fuel S G .i64 bs j
      let (b, j'') ← exprD fuel S G .i64 bs j'
      let e ← castTo (match tag.toNat with
        | 82 => SCMExpr.fLt a b | 83 => SCMExpr.fLe a b | _ => SCMExpr.fEq a b)
      return (e, j'')
    | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 => do  -- unary float64 operators
      let (a, j') ← exprD fuel S G .i64 bs j
      let e ← castTo (match tag.toNat with
        | 85 => SCMExpr.fNeg a | 86 => SCMExpr.fAbs a | 87 => SCMExpr.fSqrt a
        | 88 => SCMExpr.fFloor a | 89 => SCMExpr.fCeil a | 90 => SCMExpr.fRound a
        | 91 => SCMExpr.fOfW a | 92 => SCMExpr.fOfI a | 93 => SCMExpr.fToW a
        | _ => SCMExpr.fBits a)
      return (e, j')
    | 56 => do  -- wToN (operand is w64, result type is expected t)
      let (w, j') ← exprD fuel S G .i64 bs j
      return (SCMExpr.wToN w, j')
    | 55 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 95 | 96 | 97 | 98 => do  -- typed ARRAY-0 operators
      let (w, j') ← bootTyD 256 bs j
      match w with
      | .list a =>
        match tag.toNat with
        | 55 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          let e ← castTo (SCMExpr.aUSize arr)
          return (e, j'')
        | 57 => do
          match exprD fuel S G .i64 bs j' with
          | .ok (c, j'') =>
            let e ← castTo (SCMExpr.aEmpty (a := a) c)
            return (e, j'')
          | .error _ =>
            let (c, j'') ← exprD fuel S G natMagTy bs j'
            let e ← castTo (SCMExpr.aEmpty (a := a) c)
            return (e, j'')
        | 58 => do
          match exprD fuel S G .i64 bs j' with
          | .ok (n, j'') =>
            let (v, j''') ← exprD fuel S G a bs j''
            let e ← castTo (SCMExpr.aMk n v)
            return (e, j''')
          | .error _ =>
            let (n, j'') ← exprD fuel S G natMagTy bs j'
            let (v, j''') ← exprD fuel S G a bs j''
            let e ← castTo (SCMExpr.aMk n v)
            return (e, j''')
        | 59 => do
          let (xs, j'') ← exprD fuel S G (.list a) bs j'
          let e ← castTo (SCMExpr.aOfList xs)
          return (e, j'')
        | 60 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          let e ← castTo (SCMExpr.aToList arr)
          return (e, j'')
        | 61 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          return (SCMExpr.aSize arr, j'')
        | 62 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          match exprD fuel S G .i64 bs j'' with
          | .ok (ix, j''') =>
            let e ← castTo (SCMExpr.aGet arr ix)
            return (e, j''')
          | .error _ =>
            let (ix, j''') ← exprD fuel S G natMagTy bs j''
            let e ← castTo (SCMExpr.aGet arr ix)
            return (e, j''')
        | 63 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          match exprD fuel S G .i64 bs j'' with
          | .ok (ix, j''') =>
            let (v, j4) ← exprD fuel S G a bs j'''
            let e ← castTo (SCMExpr.aSet arr ix v)
            return (e, j4)
          | .error _ =>
            let (ix, j''') ← exprD fuel S G natMagTy bs j''
            let (v, j4) ← exprD fuel S G a bs j'''
            let e ← castTo (SCMExpr.aSet arr ix v)
            return (e, j4)
        | 95 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          let (v, j''') ← exprD fuel S G a bs j''
          let e ← castTo (SCMExpr.aPush arr v)
          return (e, j''')
        | 96 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          let e ← castTo (SCMExpr.aPop arr)
          return (e, j'')
        | 97 => do
          let (arr, j'') ← exprD fuel S G (.list a) bs j'
          match exprD fuel S G .i64 bs j'' with
          | .ok (lo, j''') =>
            let (hi, j4) ← exprD fuel S G .i64 bs j'''
            let e ← castTo (SCMExpr.aSlice arr lo hi)
            return (e, j4)
          | .error _ =>
            let (lo, j''') ← exprD fuel S G natMagTy bs j''
            let (hi, j4) ← exprD fuel S G natMagTy bs j'''
            let e ← castTo (SCMExpr.aSlice arr lo hi)
            return (e, j4)
        | _ => do
          let (a1, j'') ← exprD fuel S G (.list a) bs j'
          let (a2, j''') ← exprD fuel S G (.list a) bs j''
          let e ← castTo (SCMExpr.aAppend a1 a2)
          return (e, j''')
      | _ => refuse "[rscm_type_mismatch]"
    | _ => refuse "[rscm_bad_tag]"

def argsD (fuel : Nat) (S : SigTable) (G : Ctx) (cs : Ctx) (_t : BootTy) (bs : B) (i : Nat) :
    Dx (SCMArgs S G cs × Nat) :=
  argsDLoop (fun G' t' i' => exprD fuel S G' t' bs i') bs i cs

def branchesD (fuel : Nat) (S : SigTable) (G : Ctx) (ts : List BootTy) (t : BootTy) (bs : B) (i : Nat) :
    Dx (SCMBranches S G ts t × Nat) :=
  branchesDLoop (fun G' t' i' => exprD fuel S G' t' bs i') G t bs i ts

def bodiesD (S : SigTable) (rows : SigTable) (bs : B) (i : Nat) : Dx (SCMPrograms S rows × Nat) :=
  match rows with
  | [] => do
    let tag ← get8 bs i
    unless tag == 0 do refuse "[rscm_bad_tag]"
    return (.nil, i + 1)
  | sig :: rest => do
    let tag ← get8 bs i
    unless tag == 1 do refuse "[rscm_bad_tag]"
    let (body, j) ← exprD 100000 S sig.1 sig.2 bs (i + 1)
    let (more, j') ← bodiesD S rest bs j
    return (.cons body more, j')

/-- header: `RSCM` + version 1 -/
def headerBytes : B := Array.mk [0x52, 0x53, 0x43, 0x4d, 1]

/-- The full container decode: bytes to a checked `SCMPrograms S S`. -/
def rscmD (bs : B) : Dx ((S : SigTable) × SCMPrograms S S) := do
  let b0 ← get8 bs 0; let b1 ← get8 bs 1; let b2 ← get8 bs 2; let b3 ← get8 bs 3; let b4 ← get8 bs 4
  unless b0 == 0x52 && b1 == 0x53 && b2 == 0x43 && b3 == 0x4d && b4 == 1 do refuse "[rscm_bad_header]"
  let (S, i) ← sigTableDAt bs 5
  let (p, i') ← bodiesD S S bs i
  unless i' == bs.size do refuse "[rscm_trailing_bytes]"
  return ⟨S, p⟩

end Residua.EvalLean.R2
