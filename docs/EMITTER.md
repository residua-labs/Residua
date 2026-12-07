# Emitter: Lean 4.14 to typed `SCMPrograms` (design, revision 0, section 6 corrected)

Scope: how an ordinary first-order program written in Lean 4.14 (the P1′ source language) becomes a
`Residua.Bootstrap.SCM.SCMPrograms S S` of the chain, and whether the emitted R-CIC certificate checker lies
inside the chain's source domain. Pins: chain `17586d3d4c` (`IR.lean`, `SCM.lean`, `LowerSCM.lean`, wire
`docs/BOOTSTRAP_SCM_SOURCE_WIRE.md`); consumer contract `26147cfc16`; owner's domain review `e74a63bf9b`;
untyped emitter `lean/algorithms/ResiduaRCCLeanToScm.lean` (blob `254bd184`, sha256 `27e19c49…`) at
`8820fe64d8`, not on main. Every number below was measured by the prototype unless marked READ or INFERRED.
The prototype is a 440-line change to that emitter (sha256 `04775a89…`); it is the emitter's new identity and
the old pin stays.

## 1. The emitter and the printer as NF instances (four roles; everything else is transport)

| Role | Emitter | Printer (`SCMPrograms` to `.rsn`) |
|---|---|---|
| q | source module closure content + emitter q + profile q (the BootTy table of §3, the fuel profile of §6) → the output program's identity, which is `SourceTask` (signature table + ordered bodies) | the `SCMPrograms` q |
| a | accept, or a named refusal; the chain's source admission re-judges the output, so the emitter stays untrusted | `parse(print(a)) = a` through the front end |
| σ | the canonical `SCMPrograms` plus its index table (module, table index, Lean declaration) | the one rendering |
| ρ | closed: §8 | closed: the printer's own |

Transport, not roles: file writing, module file names, the order of a hash map's iteration, the driver's `run_cmd`,
progress text. Module names are presentation and live in the manifest; table indices are significant.

## 2. Route: print `BootExpr`, obtain `SCMPrograms` by `lowerToSCM`

`lowerExpr : BootExpr S G t → SCMExpr S G t` is constructor for constructor (`letE`→`let1`, `foldE`→`boundedFold`,
`fixE`→`boundedFix`, every other arm the same name). So printing `SCMExpr` directly and printing `BootExpr` then
lowering give the same `SCMPrograms`; the difference is which theorem the printed program inherits.
* Printing `SCMExpr` leaves, per program, a refinement "Lean definition ↔ `evalSCM`" with no general theorem
  behind it; a run-by-run check is translation validation.
* Printing `BootExpr` inherits `lowerToSCM_correct_evalBoot` (axioms `propext`, `Quot.sound`): the SCM evaluation
  of the lowered program equals the Boot evaluation, erased. What remains per definition is the same statement
  the fusion line already proves for `instantiate`, against `evalBoot`, where values are typed (`ValB`).
* Measured on the sample: the Boot-printed `catalog_canon` program satisfies
  `lowerToSCM bootProg = directlyPrintedSCMProg := rfl`, and the chain theorem instantiates at its first entry.
The print route printed `BootExpr` `Programs`, and the compilation input was `lowerToSCM` of it. Each leg after
that (LOW-2 onward, success-only today) applies to the result like to any `SCMPrograms`. The theorem left per
program on that route: `evalBoot p fuel env body = some (toVal (f x))` for the Lean definition `f`, by kernel
reduction for finite rows and by induction for a general statement; the emitter proved neither.

EMITTER-4 gives the per-program inheritance of `lowerToSCM_correct_evalBoot` up. The emitter encodes the
structured `Sc` term to RSCM bytes; `rscmD` checks those bytes back to a `SCMPrograms`. That theorem applies
to a `BootExpr`, and this route never builds one. A checked `Sc → BootExpr` — the same static types the
encoder already uses, one constructor per `Sc` node, the same refusal names — could recover the inheritance
later, because `lowerToSCM` of that `BootExpr` is the `SCMExpr` `rscmD` already checks. It is not built here.

## 3. Lean type to BootTy

| Lean | BootTy |
|---|---|
| `Nat Int Char UIntN Fin` | `i64` (checked: overflow is `none`, see §5) |
| `Bool` `String` | `bool` `str` |
| `Unit`, an erased family | `record []` |
| `Option α` `List α` `Array α` | `option` `list` (`ByteArray` = `list i64`: the core has no bytes eliminator) |
| structure / one-constructor inductive | `record` of its relevant fields, positional keys `f0 f1 …` (Lean field names are presentation; a rename must not move q) |
| several constructors | `sum` of payloads, summand `k` = constructor `k`; a constructor with exactly one relevant field is unboxed (`Sum Int String` = `sum [i64, str]`, the carrier of the fusion line); no field = `record []` |
| `Prod α β` | `record [f0, f1]` (not `pair`; fields are accessed through the same `field`) |
| recursive, indexed or nested inductive | none: `bad`, a use is `[typed_unrepresentable]` (§6) |
| function types | none; function arguments are removed by specialisation (§4) |

## 4. Lean form to constructor, specialisation, refusals

| Lean form after the kernel unfolding equation | Constructors |
|---|---|
| literals, variables, `let`, `if`/`ite`/`dite`/`cond`/`decide` | `litI litB litS var let1 ifE` |
| `+ - *`, comparisons, `==`/`=`/`≠` | `add sub mul`, `lt gt`, `eqE` (+ `notE`); `<=` as `notE (lt b a)` |
| `&&` `||` (Lean short-circuits) | `ifE` (never `andE`/`orE`, which evaluate both sides) |
| constructor of a sum / `casesOn` | `inj k payload` / `matchE` (branches in constructor order; fields read by `field`); this replaces every `(= (field m tag) k)` chain of today's code |
| structure literal / projection | `recCons … recNil` / `field r i` |
| `List`/`Option` constructors and eliminators | `emptyList listSingleton listAppend listFirst listDrop listLen`, `someE noneE isSomeE unwrapSome` |
| `Nat` truncated `a - b`, `max a b`, `min`, `Int.natAbs` | compositions through `let1`/`ifE`/`lt` (no constructor needed) |
| `Int.fmod a b` | `modE` (floor modulus, agrees with the chain wherever it returns) |
| `/` on `Int`, `Int.ediv` | `divE` (exact division only: differs only where the chain refuses) |
| absurd arm (`False.elim`, `noConfusion`) | `unwrapSome noneE` (stuck, any type) |
| structural recursion, mutual blocks | `call` by table index; fuel is §5 |

Specialisation: Lean is polymorphic and BootTy is monomorphic, so a call with a type argument or a function
argument is compiled to one specialised module per distinct (callee, static arguments) pair. The untyped emitter
already specialised function arguments; the typed emitter adds type arguments, so `List.find?` at two row types
is two modules. A static argument that captures a `let`-bound variable is abstracted as an extra parameter; the
untyped emitter turns the let into a `let` head and refuses (`application of non-constant head letE`); the
prototype binds the variable as a local instead and the refusal disappears (§9).

Not in the 53, named: string concatenation (`String.append`/`++`), number to string, code point at an index
(`str-code-at`), `String.toNat?`: refused as `[typed_gap_<op>]`. The owner confirmed concatenation as a gap
(review R1) and the final position is to exclude it from the core; text building is library code over `list i64`.
Stock `%` on `Int` is refused as `[typed_refused_int_mod]`; write `Int.fmod`.

## 5. Numbers and fuel

* `Nat` and `Int` are `i64`. `add sub mul` are range-checked: where Lean computes a value outside
  `[-2^63, 2^63-1]` the chain returns `none` (row `9223372036854775807 + 1` of the sample). Named residue
  `[typed_i64_overflow]`; a program claims agreement with Lean only inside the range.
* Truncating `Nat` subtraction is not inherited as an operator: Lean's `a - b` is emitted as the composition
  `let d = a - b in if d < 0 then 0 else d` (42 sites in the checker closure).
* Two fuels, never one. (1) Chain fuel: a `Nat` supplied with the entry (`evalSCM`), decremented at `call` only;
  the requirement is the call nesting depth, not the number of calls. Measured: list recursion by `call` needs
  length + 21 (4154 for 4133 rows); tree recursion needs the tree height. It belongs in the manifest. (2) Program
  fuel: a source parameter such as `exprFuel`; type `i64`, range `0 ≤ f ≤ 2^63-1`, decrement only under the guard
  `0 < f`; source `Nat.succ` patterns on it lower to `eqE f 0` and `f - 1` with no truncation case reachable.
* Unreachable arms and fuel exhaustion are both `none` (SEM-1 is the chain's open row); programs that must tell
  them apart return a `residue` value on the reachable paths.

## 6. Recursive data: typed emission joined to the arena (EMITTER-2 r4: plain allocation)

Revision 4 ships the **plain-allocation form**: an arena-allocated constructor
lowers to `alloc` (append without search, same `Node`, same sequential
handles), and `intern` (find-or-add) is the later revision for compared types.
The emitter selects per type by one rule, S0.2 rule 4: `alloc` unless the
program compares the type with `=`/`≠` — comparison needs canonical handles,
so only the intern form can carry it. On an alloc'd type structural `=` is
**refused by name** (`[typed_arena_eq_unsupported]`), never emitted as handle
equality — handle equality is wrong when distinct handles hold equal nodes.

Boundary: the emitter knows `Node`'s fields and the `intern`/`alloc`/`read`
signatures, nothing else — the library's bodies are ordinary modules emitted
like any program's; the switch only chooses between two known names.

Cost note: `intern` is O(|arena|) per construction (the find loop), and
`alloc`'s `ar ++ [n]` is O(|arena|) under the chain's functional lists — the
plain form trades the find for a copy; both are quadratic in total nodes for
a program that materialises every node (binarytrees at depth d does; measured
in the EMITTER-2 report).

The paragraphs below keep the r3 interning design, the later revision; the
threading, representation and closure rules are shared by both forms.

Which type goes to the arena: exactly what `bootTy` used to refuse as
`recursive_or_indexed` — a Lean inductive that is recursive (`isRec`) or
indexed. It lowers to the interned-arena representation this tree already
adopted from the Fu1Bridge line (§ withdrawn paragraph below): an `i64`
handle into `Arena = List Node`, canonical find-or-add interning, sequential
handles, structural `=` collapsed to handle `=`. Indexed inductives ride the
same lowering with flat (i64-class) indices as leading scalar slots; a
non-flat index is the named refusal `[typed_arena_index_nonflat]`. Every
other type is unchanged: first-order programs keep records and sums, and
their RSCM bytes do not move (EMITTER-1 hashes are an acceptance row).

Representation differences from Fu1Bridge, each with its reason (its
choices are otherwise adopted: `{r, a}` record threading, trailing arena
parameter on every signature that mentions a recursive type, alloc'ing
functions return `{r, a}`):

* The universal node is `Node := { tag : Int, kids : List Int, i0..i2 : Int,
  b0 b1 : Bool, t0 : Str }` — an explicit `kids` list of child handles plus
  class slots — instead of Fu1Bridge's dense per-class union schema built by
  fam inference. Reason: the library's walks must address child slots
  uniformly for any type with no inference in the emitter; the type map
  Lean→slot is computed from Lean's own constructor types. Cost: one list
  per node. `tag` is the constructor's index; a field is a kid when its type
  lowers to the arena, else it fills the next slot of its class (i64-class:
  Int/Nat/Char/UIntN/Fin; Bool; Str).
* The library arena is the flat v1 list, not Fu1Bridge's v3 digit trie.
  Semantics are the same (find-or-add, sequential handles); the trie is a
  certified replacement for later (OPT line), measured in the report.

Threading: the arena is an expression, not state — the chain has no state.
Within a body the emitter carries a current arena term (side register in the
emitter state); every allocation binds `let1 ra := intern node ar` and
re-binds value/arena from its fields; every call to an arena-signature
function passes the current arena and, when the callee allocs, rebinds the
same way. The result packet carries the arena only when the source's result
type is arena-typed — neither benchmark does, so packets stay small (the
21.8 MB figure was the untyped arena route returning the whole arena).

Sharing and interning (the intern form, later revision): every construction path
goes through `intern` (find-or-add), so structurally equal nodes share a handle and `=` on
handles is exact structural equality — Fu1Bridge's canonicality invariant,
now by construction (no construction path exists outside the library). For
programs whose source relies on node identity (no sharing), interning is
still observationally equal for check-style folds: the observable counts do
not distinguish identity; where a program does observe sharing, that is a
departure to state per program (binarytrees: documented, output-equal).

Closures: the library's walks take their step as an ordinary function
argument, as Lean writes it; `.rsd` and the library may have closures, the
chain may not. The emitter removes them before SCM by one rule: if the
function is known at the call site, specialize — emit one content-named
instance per (walk, step) pair, shared across programs by content name; if
it is not known, defunctionalize — a closure value is a record `{ctag,
fields}` over the program's closed set of closure tags, apply is a match
over that set, and captured recursive values ride the arena as handles. A
function value that is stored rather than applied, or flows somewhere both
rules miss, is the named refusal `[typed_closure_unresolved]`. The library
definitions themselves (`Node`, `intern`, `read`, tag/slot helpers, the
walks) are singletons pinned as a fixed sig-table prefix, so every program
calls the same q for intern and read.

`decide`-free elaboration at scale: the emitter's recursion stays
fuel-bounded structural walking of Lean terms (`bootTy`, pattern lowering);
no `decide` on runtime types appears, and the arena lowering adds no new
elaboration obligations — slot maps come from constructor telescopes. The
two benchmark programs elaborate in minutes on stock Lean 4.14 (measured in
the report).

History (superseded by this section): an interned arena exists and carries
the checker through the chain's candidate compiler (Fu1Bridge line,
DESIGN.md §"One route"; the withdrawn text below kept for the record).

Lean's own types do not map: of the 211 modules of the typed closure, 200 have a recursive or indexed type in
their signature (first offender: `Expr` 102, `Level` 56, derivations `TyConvT` 18, `HasTyT` 12, `ConvT` 12).
* Tokens (prior art, read first): `Tokens := List (sum [i64, str])`, prefix order, with binder markers where
  needed. At the pin the fusion line's flat codec, dynamic lift and dynamic instantiate elaborate unchanged against
  both its original R-CIC copy and main's, including `dynamic_instantiate_contract`
  (`propext`, `Quot.sound`). Gaps measured: `Expr.lit` is excluded (a `lit` row is refused; the checker uses
  literals), constants carry a `String` where the checker has `Nat` refs (decimal text was used), there is no
  conversion, whnf or memo on it, and its cost on small terms is high (§9).
* Arena: nodes in a list of records indexed by `i64`; hash-consing and memo by index pairs need constant-time
  subterm access, which a flat prefix does not give and which `listDrop`+`listFirst` gives only in O(index). The
  precedent (a radix trie of nested lists of fixed depth `d`) costs O(d·B) per access and needs no new
  constructor; BootTy has no dependent depth, so `d` is fixed per instance.
* Recommendation by provability and fit: tokens as the boundary and for one-shot substitution; an arena as the
  working form for conversion and memo; derivation values (`ConvT`, `HasTyT`, `TyConvT`, built inside and dropped
  from the returned summary) erased, with a refinement showing the summary does not depend on them.
* Flat-to-arena is expressible as a data refinement: encode/decode functions and, per function, a simulation
  lemma `decode (f_arena (encode t)) = f_flat t`; the fusion line's `execInstantiate_refines_instantiate` is the
  same shape for tree against flat. It is not a compiler pass over one program (LOW-1/LOW-2 keep types), so it is
  a certified replacement of one program by another with a different interface, at Boot level, before lowering.
  Sharing must also be unobservable (a second lemma). Not measured.

## 7. Identity and order

Table index and call index are significant for q; module names are not. The untyped emitter names
specialisations `_s<k>` by queue order and sorts by name, so one new specialisation renumbers the others. The
typed emitter must name a specialisation by the content of (callee, static arguments) and order the table
callee-first by Lean name. The driver must fail when the work queue is not empty after the job cap (the untyped
`compileClosure` stops silently at 100000 jobs; none was hit: the queue drains at 210 modules).

## 8. Closed refusal set (emitter)

`[chain_scm_not_emitted]` with a reason (inherited family: no unfolding equation, partial application, a
function-carrying structure in data position, non-definition callee, unsupported expression kind), plus
`[typed_unrepresentable] <type>`, `[typed_gap_<op>]`, `[typed_refused_int_mod]`, `[typed_unbound_variable]`,
`[typed_unknown_callee]`, `[typed_untyped_injection]`, `[typed_no_field]`, `[typed_field_of_non_record]`,
`[typed_match_of_non_sum]`, `[typed_match_arity]`, `[queue_not_drained]`. The terminal case is the first.
A refusal never writes a stand-in.

## 9. What the prototype shows (rows are real; commands in the report)

* `catalog_canon` (7 entries, 11 modules, 0 refusals): the printed file elaborates against the pinned `SCMExpr`
  (2.3 s); two planted type mutants are rejected by Lean; 49/49 request rows give the expected values under the
  value map "drop the constant `tag` field"; node counts against today's code on 36 small rows: 0.5 to 1.04,
  median 0.89.
* Grammar examples P1 and P2 (1 and 8 modules): both elaborate; 6 of 6 and 6 of 6 rows agree with stock Lean, plus
  one P1 row that overflows i64, which the chain refuses (Lean computes a value). Today's emitter emits P1 (same
  values on all 7 rows, the overflow row `null` there) and refuses P2.
* Certificate closure (route A, emitter blob `254bd184`, commit `8820fe64d8`): regenerates to 210 modules,
  byte-identical to the committed tree. At main `b0db4a6344` the same emitter completes 216 modules and refuses
  `Rcic.Declarative.sortPiConv?` (`unknown free variable`), so the checker on main has no complete emission.
* Operators of the 210 modules: 21 heads, all with a form in §4; 995 sum-tag reads become `matchE`, 1164 record
  constructions with a leading tag become `inj`.

## 10. Open, for cc

1. Literal tokens (tag 7) and `Nat` const refs in the flat codec. Correction: conversion on the interned arena runs, and a memo exists; both on a branch.
2. `sortPiConv?` refusal on main: cause not found (the let-capture fix does not remove it).
3. Specialisation naming and ordering (§7) before any q is minted.
4. A `residue` mapping from `R.Residue`-like Lean types to BootTy `residue` (a sum of `ok`/`res` was emitted).
5. Whether `unwrapSome noneE` as the unreachable arm is acceptable to the chain's SEM-1 plan.

## RSCM type table, revision WIRE-SEQ-0: a sequence says what it was written as

Type tags of the image stream (inline `54 leb(k)` references are unchanged): 0 i64, 1 bool, 2 str, 3 bytes,
4 list(T), 5 pair(A,B), 6 sum, 7 record, 8 option(T), 9 residue(T), and, new, **10 seq(kind, width, T)**:
the bytes `10 kind width <T>`. `kind` is the source kind of the sequence, the code of `lib/ArrayWireNF.rsd`
`basicKind`: 2 ByteArray, 4 Array (a List is still written as tag 4, kind 0 by convention). `width` is the
element width in bits: 8, 16 or 32 for UInt8, UInt16 and UInt32 elements (a ByteArray is 8), 0 for every other
element (a full word, a magnitude, an object). `T` is the element type as before.

The meaning is unchanged: scm has one sequence, and `seq(kind, width, T)` means `list(T)` exactly as an Array has
always been the list of its elements; no operator is added and `evalLF` is untouched. Readers read tag 10 as tag 4:
canonical type identity, digests and sizes are those of `list(T)` (lib/RscBase.rsd `readTyIter`, `tyNeedGo`,
`tyNode`, `typeDigest`, `sizeGoWithLayers`, `listTysGo`; rsc/fuse.rsd `readTyGo`; the Lean decoders
`RscmDecode*.bootTyD`), so an old image (no tag 10) reads as before and a new image reads as the old image of
the same program. The stage may later keep the kind and width (Fable's P3); nothing reads them yet.
Written by rsdc/Compile.rsd `tyW` and instruments/rsdc-ml/rsdc.ml `tyW` (Array of a non-Char element, ByteArray).

### WIRE-SEQ-0 revision 2: a fixed-width scalar says its width; who reads what

New, in the same image revision: **tag 11 width**, the bytes `11 w`, a fixed-width scalar of `w` bits (8, 16, 32: the
front end's UInt8, UInt16 and UInt32; UInt64 and USize: width 64, see the row UINT64-0 below). It stands wherever the type of such a
value is written: a parameter, a result, a constructor field, a sequence element. It means exactly the word type
`0` (i64): the readers read `11 w` as `0`, so identity, digests, sizes and `evalLF` are those of the word.
Written by `tyW` of both front ends. The sequence rows above and this row are the whole revision; no operator.

## RSCM revision UINT64-0 (W row): a 64-bit word has its own operators

(sonnet-lrc2 for cc, 2026-11-19; owner "那就做"; the rows of this section are the whole revision. closure_claim = 0.)

Lean's `UInt64` (and `USize`, the same type on the 64-bit targets) is `Fin (2^64)` with primitive operations
(`lean_uint64_*`). A value does not fit the wire's checked i64 (`litI` is 8 bytes of two's complement, `add sub mul`
refuse outside `[-2^63, 2^63-1]`), so the width-64 word gets its own literal and operators, the way `Nat` got a magnitude
and unlike UInt8/16/32, which stay i64 with explicit reductions (rows above).

**Type.** The type table row `11 64` of WIRE-SEQ-0 revision 2 names the type `w64`: a value is a `Val.int n` with
`0 <= n < 2^64`. Readers still read `11 w` as the word type `0` for identity, digests and sizes, so an old reader meets
the new type without trouble and refuses only at the first new operator (below). `USize` is `w64` (one code in both front
ends). The stage keeps a `w64` as one full 64-bit word in both layouts (narrow packs only 8, 16 and 32).

**Literal and operators.** Expression tags below 100 (the stage's own forms start at 100; a stage primitive's code is the
wire constructor's tag). Operand and result type `w64` unless written otherwise; "operand in domain" means `0 <= n < 2^64`,
outside it the value is `none` (the checker of every other operator does the same for an i64 outside its range).

| tag | name | operands | meaning in evalLF (Nat mod 2^64; Lean's `UInt64` function) | Lean |
|---|---|---|---|---|
| 64 | `litW` | 8 bytes, little endian, unsigned | `n` as written, `0 <= n < 2^64` (a leaf, like tag 0 without its sign byte: 9 bytes) | `UInt64.ofNat n`, a literal |
| 65 | `wAdd` | a b | `(a + b) % 2^64` | `a + b` |
| 66 | `wSub` | a b | `(a + 2^64 - b) % 2^64` | `a - b` |
| 67 | `wMul` | a b | `(a * b) % 2^64` | `a * b` |
| 68 | `wDiv` | a b | `if b = 0 then 0 else a / b` | `a / b` (`UInt64.div`) |
| 69 | `wMod` | a b | `if b = 0 then a else a % b` | `a % b` (`UInt64.mod`) |
| 70 | `wLt` | a b | the Bool `a < b` on the unsigned values | `decide (a < b)` |
| 71 | `wLe` | a b | the Bool `a <= b` on the unsigned values | `decide (a <= b)` |
| 72 | `wAnd` | a b | bitwise and of the 64-bit patterns | `a &&& b` |
| 73 | `wOr` | a b | bitwise or | `a ||| b` |
| 74 | `wXor` | a b | bitwise xor | `a ^^^ b` |
| 75 | `wNot` | a | `2^64 - 1 - a` | `~~~a` |
| 76 | `wShl` | a n | `(a * 2^(n % 64)) % 2^64` (`n` is a `w64`) | `a <<< n` |
| 77 | `wShr` | a n | `a / 2^(n % 64)` | `a >>> n` |

Equality of two `w64` values is the existing `eqE` (tag 14, structural on the integers); `>` and `>=` are `wLt` and `wLe`
with the operands swapped. Everything else a front end needs is written with these and the existing operators:
`toNat` of a `w64` is `hi * 2^32 + lo` with `hi = wShr a 32` and `lo = wAnd a 0xFFFFFFFF` read as ordinary words (both
below 2^32, so they are i64 values) in the library's `Nat` arithmetic; `UInt64.ofNat n` is `lo + hi * 2^32` of the low 64
bits of the magnitude (`wAdd (wShl hi 32) lo`); `toUInt8/16/32` is `wAnd` with the mask followed by the width's own word
(i64 below 2^32, so no reduction is lost); `UInt32.toUInt64` and the like are the identity on the integer. No dedicated
conversion operator is added.

**Where Lean and the machine differ (the edge rows test exactly these).**
1. Division and modulus by zero: Lean's `x / 0 = 0` and `x % 0 = x`; wasm's `i64.div_u` and `rem_u` trap. evalLF has
   Lean's value; the stage guards the divisor.
2. The shift count: Lean uses `n % 64`, the same as masking by 63; wasm's shifts mask by 63 for an i64 as well, so the
   stage may use them directly, and a count at or above 64 must still give `a <<< (n % 64)`.
3. Comparisons return the wire's Bool word 0/1 like tags 12 to 14 (not a trap, not a flag).
4. A `w64` at or above 2^63 is a negative i64 in a machine word: compare, divide, modulus and every conversion to a wider
   or Nat value must be unsigned in the stage (`wLt` and `wLe` exist so the wire says so; the generic `lt` and `gt` stay signed).
5. `wAdd`, `wSub` and `wMul` wrap; they never refuse (the i64 operators of the word types 8/16/32 refuse on overflow).

**Readers.** A reader that does not know a tag below refuses by name at it (RscBase `skipEGo`: `rdFail (cUnsup + tag)`, the
tag in the code). An image with neither an expression tag 64 to 77 nor the type `11 64` compiles to the same bytes as before
under each existing layer set. A declared `UInt64` field occupies eight bytes under every layer set, including in images that
have the type `11 64` without a `w64` operator.
The stage (lib/lrc/FromWire, Prim, Emit) refuses an image with a tag 64 to 77 by the named code until it implements the
operators (Fable, item 2 of UINT64-0); it never miscompiles one. The stage's existing words `primAddW/SubW/MulW` (103 to 105),
`primDivU/RemU` and the constant shift cover tags 65 to 69 and 77 with a constant count; it lacks unsigned less-than and
less-or-equal, the variable shifts and `and/or/xor/not`, about six primitives. The scm layer gains the fourteen arms in S4 revision 2 (a sibling, never an edit of the frozen files): lean/rsd-cert/Residua/Bootstrap/R2/{SCM,SCMAuditCached,SCMSourceWire}.lean and Residua/EvalLean/R2/RscmDecode.lean, q's and rows in reports/uint64/S4-R2.md; this
row is its specification. Written by `rsdc/Compile.rsd` and `instruments/rsdc-ml/rsdc.ml` (`tyW` writes `11 64`; the
operator lowering writes the tags above); both hosts byte-equal on every row.

**Evidence the row asks for.** Rows at and around 2^63 and 2^64 (comparison, division, modulus, wraparound add and mul,
shifts by 0, 63 and 64, bitwise operations, conversions), each value equal to stock Lean's; planted rows (a signed compare
on a value at or above 2^63, a missing reduction after `wMul`, a shift count not reduced mod 64, `x / 0` not 0) caught.

Metadata, unchecked: the `kind` byte of tag 10 and the `width` bytes of tags 10 and 11 are advisory. The readers
skip them without validating them (a `10 7 99 T` reads as `list(T)`, an `11 99` as a word); nothing reads them yet
(the stage's use is Fable's P2/P3). A later reader that uses them must validate them first.

Edited bytes: a new image differs from the old one of the same program only at type positions, in the signature
type table and in the inline type payloads of bodies (let, equality, list-length nodes carry their types): each
old `04` (or `00`) becomes `0a kk ww` (or `0b ww`); the size grows by exactly 2 bytes per sequence type and 1 per
fixed-width scalar type.

Who reads which image (seed recipe, bootstrap/seed/stage-14274): the committed seed's `rsdc` writes old-format
images only (it has no tag 10 or 11 writer); the seed's `rsc` reads old-format images only and refuses a tag 10
or 11 by name. In stage 1 the seed's rsdc compiles the head's sources into old-format images and the seed's rsc
lowers them, so the seed never meets a new image. The rsdc built in stage 1 writes the new format and the rsc built
in stage 1 (the head's `RscBase`) reads it. Stage 2 and stage 3 are new-format end to end.

Image readers of the chain that refuse tags 10 and 11 by name, never misreading (frozen or not in the goal): the
IFACE-2 template checker `lean/iface2/BaseWire.lean` (readTyIter, tyNeedGo); the v1 to v2 converter
`emitter/evallean/RscmNF.lean` `encTy` (`[rscm_bad_type]`, used by e2e/PerfCensus and emitter/port/evallean
NFMain); `lib/RscmV2.rsd` `v2Ex` (type-node code 9; no v2 writer emits tags 10 or 11 today); the frozen copies
(`rsdc/laws/defs/FuelReuseBase.rsd`, `rsdc/laws/r3/WholeBoundaryValues.rsd`,
`proofs/rsd-proofs/sources/FuelReuseBase.rsd`, `bootstrap/seed/stage-14274/sources`) read pinned old images only.
The readers that accept them: `lib/RscBase.rsd` (readTyIter, tyNeedGo, tyNode, typeDigest, sizeGoWithLayers,
listTysGo), `rsc/fuse.rsd` (readTyGo), the Lean decoders `lean/rsd-cert/Residua/EvalLean/RscmDecode.lean` and
`RscmDecodeArr.lean` (bootTyD), and through them `lib/lrc/FromWire.rsd` and `rsc/rsc.rsd`.

## RSCM revision FLOAT64-0 (F row): Lean's Float is the machine's binary64

(Fable 5.2, 2026-11-23; PERF-PLAN r2 step P1, numbers as machine words. The rows of this section are the whole revision.
closure_claim = 0.)

Lean's `Float` is IEEE 754 binary64 with primitive operations (`lean_float_*`, Init/Data/Float.lean). A front end without
it computes binary64 in software on natural numbers, thousands of times the cost of the machine's instruction.

**Type.** A Float is a `w64` (type row `11 64`, UINT64-0): the 64 bits of the binary64. No type row is added. Everything a
`w64` has, a Float has: a full word in both layouts, eight scalar bytes in a field, flat in an array of words, one word at a
public entry. A front end knows which `w64` is a Float; the image does not say.

**Literal.** A Float literal is `litW` (tag 64) of its bits. The bits are Lean 4.14's `Float.ofScientific m s e`
(Init/Data/OfScientific.lean: `ofBinaryScientific`, `UInt64.toFloat`, `scaleB`), computed by the front end.

**Operators.** Expression tags 78 to 94. Operands and results are `w64` unless written otherwise. Each means the IEEE 754
binary64 operation on its operands' bits, roundTiesToEven, nothing fused. None refuses.

| tag | name | operands | result | Lean 4.14 |
|---|---|---|---|---|
| 78 | `fAdd` | a b | w64 | `Float.add` |
| 79 | `fSub` | a b | w64 | `Float.sub` |
| 80 | `fMul` | a b | w64 | `Float.mul` |
| 81 | `fDiv` | a b | w64 | `Float.div` |
| 82 | `fLt` | a b | Bool | `decide (a < b)` (false when either is a NaN) |
| 83 | `fLe` | a b | Bool | `decide (a <= b)` |
| 84 | `fEq` | a b | Bool | `Float.beq` (IEEE equality: a NaN equals nothing, +0 equals -0) |
| 85 | `fNeg` | a | w64 | `Float.neg` (the sign bit flipped) |
| 86 | `fAbs` | a | w64 | `Float.abs` (the sign bit cleared) |
| 87 | `fSqrt` | a | w64 | `Float.sqrt` |
| 88 | `fFloor` | a | w64 | `Float.floor` |
| 89 | `fCeil` | a | w64 | `Float.ceil` |
| 90 | `fRound` | a | w64 | `Float.round` (C's `round`: ties away from zero) |
| 91 | `fOfW` | a : w64 | w64 | `UInt64.toFloat` (the nearest binary64 of the unsigned word) |
| 92 | `fOfI` | a : the wire's checked integer | w64 | the nearest binary64 of the integer (`Float.ofInt` on that range) |
| 93 | `fToW` | a | w64 | `Float.toUInt64` (a NaN and every value below 0 give 0, a value of 2^64 or more gives 2^64 - 1, else the integer part) |
| 94 | `fBits` | a | w64 | the bits, with every NaN as 0x7FF8000000000000 |

Binary: 78 to 84. Unary: 85 to 94. `>` and `>=` are `fLt` and `fLe` with the operands swapped; `!=` is the negation of `fEq`.

**A NaN's bits are not a value.** IEEE 754 leaves the sign and payload of a NaN result to the machine (x86 and AArch64
differ in the sign of the default NaN). No operator's result depends on them except `fBits`, which shows every NaN as the
one quiet NaN; `fLt`, `fLe`, `fEq` and `fToW` treat every NaN alike. A front end never applies a bit operator (tags 14, 65
to 77) to a Float, and it applies `fBits`
(a) to a Float that leaves the module in a public entry's result: the Float itself, and every Float inside a returned
    value (an array's element, a list's, an option's, a pair's, a structure's or a constructor's field): the boundary
    conversion of the result walks the value;
(b) wherever a program takes a Float's bits (`Float.toBits`, and through it a hash, bytes, text).
So a NaN at the module's boundary, and in every word a program computes from a Float's bits, is always the one quiet NaN,
and no result and no digest depends on the machine. Inside the module a Float is one word with no instruction added:
between two operators, and also when it is stored into an object (a constructor's field, an array's element, a captured
value) and read back. A NaN in memory keeps the sign and payload the machine or a caller gave it; no program can tell,
because every way of looking at it is (a), (b) or an operator that treats every NaN alike. A Float parameter of a public
entry is taken as it is, by the same argument. A front end may still apply `fBits` at a store; it changes no result.

**Revision of 2026-11-27 (stores).** Until this revision the rule had a third place, `fBits` at every store into an
object, "so a NaN in memory is always the one quiet NaN". Nothing reads memory that could tell: a public result is
converted at the boundary and a program reads bits only through `fBits`. The instruction is a compare and a select on
every Float store, in the inner loop of every numeric program. The direct lowering (rsdc/DirectLrc.rsd) emits `primFBits`
at `Float.toBits` and in the boundary conversion of a public result (`convVal`, out direction, type 13) and nowhere else;
the wire front end (rsdc/Compile.rsd `floatStoredW`, and its twin) still emits tag 94 at stores, which stays correct.
Two consequences: (1) a host that reads a module's memory other than through a public entry's result sees unspecified
NaN bits and must not let a result or a digest depend on them; (2) a function bound from outside the module receives a
Float as it is, so a binding whose result depends on a NaN's sign or payload is not a function of its arguments and is
not admitted (tasks EXTERN-0, step X1b).

**Emission** (lib/lrc/Emit.rsd "Floats"; a `w64` local is an i64): `f64.reinterpret_i64` of each operand, the WebAssembly
1.0 instruction, `i64.reinterpret_f64` of a w64 result or the extension of a comparison's i32. `fRound` is `f64.trunc` and a
step of `copysign(1, a)` when the fraction left is 1/2 or more; `fOfW` and `fOfI` are `f64.convert_i64_u` and
`f64.convert_i64_s`; `fToW` is `i64.trunc_sat_f64_u`; `fBits` selects the quiet NaN on `f64.ne a a`.

**The reference.** instruments/lrc-host/Interp.rsd "Floats" computes each operator by exact arithmetic on natural numbers
with one rounding (IEEE 754-2019, 4.3.1 and 5.4.1); instruments/lrc-host/CheckFloat64.rsd compares it with stock Lean's
Float on the boundary set and on generated words at every run of the host check. The rows of the images
instruments/lrc-host/img/float64.rscm and float64all.rscm (Images.tsv) hold what stock Lean gives; Sides.rsd runs them on
the real compiler's modules.

**Not in this revision.** Lean's Float functions that are C library calls (sin, cos, exp, log, pow and the others of
Init/Data/Float.lean but sqrt, ceil, floor, round, fabs): a front end refuses them by name; they are a later row (a port of
a published libm). `Float.toString`, `frExp`, `scaleB`, `isNaN`, `isInf`, `isFinite`, `toUInt8/16/32` and `Float.ofNat` of
a number of 2^64 or more are library functions in rsd over the operators above. A type row for Float is not taken: where
the stage wants an f64 local in place of an i64 one, it can read that from the operators that define and use the value.

**Readers.** An image with no expression tag 78 to 94 compiles to the same bytes as before under each layer set. The
present lowering refuses an image at the first of these tags by name (RscBase `skipEWith`: `rdFail (cUnsup + tag)`).

## RSCM revision ARRAY-0 (A row): arrays by the type's kind (the stage's item 1)

**Type.** `seq(kind, width, T)` (type tag 10) with kind 10 (ByteArray) or 12 (Array) is an array-typed value in
the stage's lrc pipeline. Every other reader of identity, digests and sizes keeps reading it as `list(T)`. The
canonical form at an A operator: kind 10 wants width 8 and `T = w8`; kind 12 wants `width` equal to the element's
final width (8 for `w8`, 0 for an object type). A `seq` that fails the check at an A operator is refused
`[rscm_bad_type]`; a `54` node reference can never name an array kind (type nodes store the erased `list(T)`
form, RscBase `tyNode`), so an A operator's type operand is always inline.

**Operators.** Expression tags 55 to 63 and 95 to 98. Each reads an inline `seq` type, then its operand
expressions. Elements take the OBJECT-ABI layout by width from item 2: an object element is Array (tag 246,
word elements); a fixed-width element is ScalarArray (tag 248) with `other` its byte width (1, 2, 4 or 8), so a
ByteArray is `other = 1`.

| tag | name | operands after the seq type | result | Lean 4.14 |
|-----|------|------------------------------|--------|-----------|
| 55 | aUSize | a | word | `Array.usize` |
| 56 | wToN | w | Nat | `USize.toNat` (pin: USize saturates) |
| 57 | aEmpty | — | array | `Array.empty` / `ByteArray.empty` |
| 58 | aMk | n, v | array | `Array.mkArray n v` |
| 59 | aOfList | xs | array | `List.toArray` |
| 60 | aToList | a | list | `Array.toList` |
| 61 | size→Nat | a | Nat | `Array.size` |
| 62 | aGet | a, i | elem | `Array.get!` — bound test kept (one unsigned compare), past-the-end gets stuck |
| 63 | aSet | a, i, v | array | `Array.set!` — bound test kept, stuck past the end |
| 95 | aPush | a, v | array | `Array.push` — doubles capacity; writes in place when the array has one owner, copies otherwise |
| 96 | aPop | a | array | `Array.pop` — owned array, exclusive shrink or copy |
| 97 | aSlice | a, i, j | array | `Array.extract` — ends clamp to the size |
| 98 | aAppend | a, b | array | `Array.append` — copies both |

Ownership as lean.h declares it: the arrays of `aSet`/`aPush`/`aPop` are owned, `aGet`/`aUSize`/`aSlice`'s
borrowed; `aMk`/`aAppend` own their arguments into the result.

**Form.** In an image with one A operator the list/array form choice is off: a `seq` of kind 2 or 4 is cells,
only a value of kind 10 or 12 is an array object. An image with no A operator compiles to the same bytes as
before under each layer set (the A-row heap functions are emitted only when an image has the operators).
The present lowering (lrcOn off) refuses an image at the first of these tags by name.

**Boundary.** From item 2 a parameter or a result of an array kind crosses a public entry as its array object
(size at 8, capacity at 16, elements from 24, `other` the byte width of a ScalarArray), selected by the type,
never by whether an A operator stands in the image. A list kind (2 or 4) crosses as cells as before. The
boundary check reads the signature's raw bytes (`readSigRaws`, beside `readSigWs`): the type stream the stage
flattens already has `10` read as `list(T)`, so the array bit stands only in the bytes themselves. A `seq` of an
array kind at a signature position that is not canonical is refused as the A operators' are.

**Append-only sinks (`OUT-0`).** When `lib/lrc/Sink.rsd` (gated by option bit `8388608`) proves that a root
public entry's returned scalar array is append-only, it rewrites that allocation from `primArrEmpty` to
`primArrSink` (`220`). For width 1 the emitted module has a second funcref table exported as `rsd_sink`,
with one slot. A host may leave that slot null: allocation and growth are then ordinary, the whole array
stays in memory, and no byte is read as output before the result boundary. Or the host may install one
optional callback of signature `(ptr, len) -> status`; the allocation is then bounded at `64 KiB` and
marked, and the owned byte-push and byte-append paths flush filled blocks through it. A nonzero callback
status traps rather than losing a block. After a normal return the host still reads the result object and
writes its remaining tail; callback bytes followed by that tail equal the entry's result bytes in order.
On a refusal midway, a prefix has been written and the exit status names the refusal. There is no generic
width-greater-than-1 stream and no source-name dispatch.

The revcomp wasm2c chunk loop is the wasm port of `benchmarks/crust/crusthost-c.c` `call_chunks`, not a
source-level wrapper: the host calls the guest's init, passes bounded input blocks to chunk, and calls done
at EOF. Sink-enabled modules additionally export `rsd_arr_new` and `rsd_drop_cold` as aliases of the
already-present heap functions. The host replaces only the append-only state slot with a marked `64 KiB`
buffer and drops one replaced reference; the other state words remain guest-owned. At the wasm boundary the
flush callback ABI is `(ptr, len) -> status`; in the wasm2c funcref representation the host function also
receives its module-instance/user pointer first, validates the memory range, writes exactly `len` bytes,
and returns zero on success or one on error. There is no heuristic scan or bulk-output copy.
