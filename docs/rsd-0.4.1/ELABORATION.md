# Elaboration and proof obligations

[简体中文](ELABORATION.zh-CN.md) · [RSD 0.4.1 reference](README.md)

## How to read the rules

Elaboration resolves a parsed form to a typed Lean term or a declaration. A proof obligation is a type for which a term must be supplied. Some obligations are solved during elaboration, others require the author to provide evidence. A refusal produces no admitted term.

Each group identifies its productions by the numbers in the [syntax chapter](SYNTAX.md). The fragments illustrate syntax, including incomplete and refused forms. They need the surrounding declarations and types described in the rule. Function names link to their declaration identities below.

## Reading a source unit

### Source order

**Core term**

Read commands in order. Normalize the expression tokens and elaborate each accepted command in the environment left by its predecessors. A declaration adds constants or a specification to that environment.

**Checks and obligations**

Reject recovery trees and unavailable command forms. An error preserves the diagnostic and rolls back the failed command.

**Functions**

[`readInput`](#e055) · [`parseUnit`](#e066) · [`checkCommand`](#e067) · [`elaborateOne`](#e069) · [`prepare`](#e114) · [`expressionTokens`](#e115)

### Declaration checks

**Core term**

An accepted definition adds its closed type and value. Evidence of a proposition adds a theorem. The call interface and the installed value are checked again for each implementation.

**Checks and obligations**

Close free variables and metavariables, resolve universe levels, check operator restrictions and erasure, and audit the dependency closure. A proof placeholder cannot close a declaration.

**Functions**

[`install`](#e061) · [`audit`](#e070) · [`checkTypedOps`](#e110) · [`checkRelevance`](#e045) · [`checkInstantiation`](#e046)

## Functions, procedures and specifications

### P022

```text
P022  fn inc(x : Nat) -> Nat { x + 1 }
```

**Core term**

For a header with input telescope `Γ` and result `A`, install `f : Π Γ, A := fun Γ => body`. A self-call goes through Lean's recursive definition processor. In the inference fragment, recover omitted types from the immutable computation before forming the contracts on its result.

**Checks and obligations**

Check the body against the frozen type, or determine a unique closed interface without using the postconditions. Recursion needs a known interface and accepted termination evidence. Instantiate every postcondition for `f`.

**Functions**

[`elabOrdinary`](#e001) · [`headerOf`](#e018) · [`freeze`](#e023) · [`inferComputation`](#e032) · [`checkedFunction`](#e033) · [`checkRecursive`](#e062) · [`installBody`](#e034) · [`recordProgram`](#e059)

### P002

```text
P002  proc work() -> Nat effects E { 0 }
```

**Core term**

Install `p : Π Γ, Eff E O`. For a result `A`, the outcome `O` is `A` or, with `throws R`, `Except R A`. Close the body as a state machine and raise its state universe as needed. Recursive calls in the supported fragment suspend a new tuple of inputs.

**Checks and obligations**

Check exits, payload, exception and effect signature. Solve omissions at the procedure boundary. Require a uniform signature for recursive labels. Each postcondition yields a return obligation over all returning traces.

**Functions**

[`elabOrdinaryProc`](#e002) · [`procedure`](#e058) · [`procedureBody`](#e035) · [`readEffect`](#e028) · [`freezeProcedure`](#e024) · [`raiseTo`](#e173) · [`recordProgram`](#e059)

### P026 · P007

```text
P026  spec fn f(x : Nat) -> Nat { ensures ok(y) : y = x; }
P007  spec proc work() -> Nat effects E {}
```

**Core term**

Freeze the call type, binder modes, result family, guards, postconditions and claims. Export a type family for `call` and predicates for named guards and posts. The specification name has no callable value.

**Checks and obligations**

Reconstruct the interface from the source. Compare the unreduced templates, ignoring fresh binder numbers and macro scopes while preserving written names, binder modes and references. A procedure specification needs a declared effect. The obligations are templates until an implementation is selected.

**Functions**

[`elabSpec`](#e003) · [`elabSpecProc`](#e004) · [`form`](#e019) · [`freeze`](#e023) · [`freezeProcedure`](#e024) · [`formTemplates`](#e022) · [`validateBlueprint`](#e025) · [`writtenEqual`](#e026) · [`registerBlueprint`](#e056)

### P025 · P006

```text
P025  fn f : P { 0 }
P006  proc work : P { 0 }
```

**Core term**

Open the referenced call telescope without changing its order. Abstract the checked body over those binders and install it under the new name. Apply the original templates to that constant.

**Checks and obligations**

Resolve one specification of the correct category. Verify the exact interface, including implicits, effect and exception mode. Retain all required occurrences even if their targets agree.

**Functions**

[`elabShort`](#e005) · [`elabShortProc`](#e006) · [`checkedFunction`](#e033) · [`checkBody`](#e057) · [`recordProgram`](#e059) · [`goalsOf`](#e036)

### P001

```text
P001  spec proc work() -> Nat {}
```

**Core term**

A procedure specification without `effects` produces no call type.

**Checks and obligations**

Refuse with `ExplicitEffectRequired` before checking an implementation.

**Functions**

[`elabMissingEffects`](#e007)

### P003 · P004 · P005 · P023 · P024

```text
P003  proc work : P effects E { 0 }
P004  proc work : P requires h : p; { 0 }
P005  proc work : P -> Nat { 0 }
P023  fn f : P requires h : p; { 0 }
P024  fn f : P -> Nat { 0 }
```

**Core term**

A result, guard, effect or exception override on a short header has no core term.

**Checks and obligations**

Refuse with `BlueprintHeaderOverride`. No changed template or replacement proof obligation is registered.

**Functions**

[`elabOverride`](#e008) · [`elabOverrideContract`](#e009) · [`elabOverrideEffects`](#e010) · [`elabOverrideGuards`](#e011) · [`elabOverrideProc`](#e012)

### P021

```text
P021  fn f() -> Nat satisfies ok(y) : True; { 1 }
```

**Core term**

An ordinary function with a `satisfies` clause has no core term.

**Checks and obligations**

Refuse with `SatisfiesOutsideSpec`. Form the claim on a specification.

**Functions**

[`elabInvalid`](#e013)

## Binders and requirements

### P114 · P197

```text
P114  implicit T : Type
P197  T : C
```

**Core term**

Insert generic arguments first, then `where` dictionaries in source order, then ordinary parameters. A bare generic introduces an implicit type parameter in a fresh universe. A constraint on `T` introduces an instance argument for the indicated class at `T`.

**Checks and obligations**

Check every domain in the prefix already in scope. The dictionary head must be a class. Each application must supply, infer or synthesize the corresponding argument.

**Functions**

[`headerOf`](#e018) · [`readSlot`](#e030) · [`readType`](#e027) · [`modes`](#e029)

### P140 · P144 · P145 · P138

```text
P140  x : Nat
P144  _ : Nat
P145  implicit x : Nat
P138  implicit
```

**Core term**

A typed name or underscore introduces a dependent binder. Record visibility, compile-time status and relevance separately. Proofs and type formers default to erased, other data to retained. An anonymous slot has no source name.

**Checks and obligations**

Check the domain is a type. Reject repeated modifiers, conflicting relevance or a second implicit marker on a generic. Check the actual uses of erased inputs.

**Functions**

[`readSlot`](#e030) · [`readType`](#e027) · [`modes`](#e029) · [`checkRelevance`](#e045)

### P141

```text
P141  x
```

**Core term**

An untyped function input starts as a data metavariable. Remaining generalizable data types become implicit parameters. In a method, bare `self` stands for the receiver type.

**Checks and obligations**

Only the restricted data inference fragment can close the omitted function inputs. A bare method parameter must be `self`.

**Functions**

[`inferComputation`](#e032) · [`expImpl`](#e101) · [`expTraitSelf`](#e100)

### P143

```text
P143  implicit x
```

**Core term**

A modified input without a domain produces no binder.

**Checks and obligations**

Refuse with `ExplicitParameterTypeRequired`.

**Functions**

[`readSlot`](#e030) · [`modes`](#e029)

### P157 · P158

```text
P157  x = y
P158  p
```

**Core term**

The single equals sign gives `Eq x y`. A proposition passes through unchanged. A Boolean contract `b` gives `holds b`, defined as `b = true`.

**Checks and obligations**

Elaborate the operands at a common type and fix the contract's type before choosing the interpretation. The resulting proposition becomes the domain or target of its enclosing clause.

**Functions**

[`expProp`](#e107) · [`readContract`](#e031) · [`holds`](#e111)

### P036 · P162 · P163 · P142

```text
P036  requires pos : x > 0;
P162  p
P163  h : p
P142  requires h : p
```

**Core term**

A requirement contributes an implicit erased proof argument. A parameter-list requirement occupies its written position. Clause requirements follow the ordinary inputs in source order. A label allows references to the proof.

**Checks and obligations**

The caller owes the instantiated proposition. The checker can use supplied evidence or a matching local proof. A clause may store a tactic policy. Declaring the requirement supplies no proof to the caller.

**Functions**

[`readSlot`](#e030) · [`readContract`](#e031) · [`freeze`](#e023) · [`localEvidence`](#e073)

### P034

```text
P034  checked = true;
```

**Core term**

A source assertion that validation has succeeded produces no trusted object.

**Checks and obligations**

Reject the flag with `UnvalidatedBlueprint`. The checker must build and validate the interface.

**Functions**

[`formTemplates`](#e022) · [`validateBlueprint`](#e025)

### P037 · P038

```text
P037  ensures ok(y) : y = x;
P038  requires pos : x > 0;
```

**Core term**

These independent contract fragments have parser trees only. They contribute no binder, predicate or proof term.

**Checks and obligations**

There is no author entry for this category. Use a clause in a declaration to obtain a checked obligation.

**Functions**

[`readInput`](#e055) · [`parseUnit`](#e066)

## Postconditions, claims and evidence

### P035 · P156

```text
P035  ensures ok(y) : y = x;
P156  ok(y)
```

**Core term**

Build a predicate `Q` over the visible inputs, preceding guards and the result. For a function the consequent is `Q … (f Γ)`. For a procedure it is `ReturnPost (p Γ) (Q …)`. Quantify over all call slots and insert the transitive set of assumed earlier consequents as premises in declaration order.

**Checks and obligations**

Prove the resulting closed statement for the actual implementation. Only distinct earlier named posts may be assumed. Each such post still has its own obligation. The procedure result binder ranges over the entire outcome, including any error.

**Functions**

[`formPost`](#e020) · [`instantiateLocalPost`](#e060) · [`instantiatePost`](#e037) · [`goalsOf`](#e036) · [`Eff.ReturnPost`](#e170)

### P033 · P115

```text
P033  satisfies ok(y) given (h : True) : True;
P115  h : True
```

**Core term**

A claim has template `fun subject g₁ … gₙ => Π Γ, G`. The subject is the entire implementation at its call type. Each `given` domain may depend on the subject and earlier late inputs. The target `G` may also use the call slots.

**Checks and obligations**

Check every domain and the sort of the target. Late input domains cannot capture call slots. Substitute the actual constant. With inputs still missing, the target awaits a binding. A target in `Type` needs an actual value.

**Functions**

[`formClaim`](#e021) · [`withLateInputs`](#e071) · [`goalsOf`](#e036)

### P018

```text
P018  bind b for f::ok := x
```

**Core term**

Substitute the supplied values from left to right into the claim template after the subject. Retain the values with the closed target.

**Checks and obligations**

Require the exact arity, closed terms and each dependent type after preceding substitutions. A binding cannot replace earlier values or evidence. It leaves the instantiated claim to be proved or inhabited.

**Functions**

[`elabBind`](#e015) · [`bindClaim`](#e038) · [`checkTargets`](#e047)

### P011 · P020

```text
P011  prove f::ok by { rfl }
P020  witness b for f::ok by { rfl }
```

**Core term**

A braced tactic sequence builds a term at the selected target. Install a theorem for a proposition or a checked definition for a data witness. Attach the actual term to the goal.

**Checks and obligations**

`prove` selects a named postcondition. The evidence request needs a bound goal. Check the exact target, reject duplicate evidence and audit dependencies. No tactic result may leave a hole.

**Functions**

[`elabPostProof`](#e014) · [`elabWitness`](#e016) · [`proveGoal`](#e039) · [`install`](#e061)

### P019

```text
P019  deliver b for f image 7 entry f provenance "example"
```

**Core term**

A delivery request selects the implementation, build, image and entry. Rebuild the ordered target instances and associate evidence with each occurrence. It produces a delivery record outside the program's computation.

**Checks and obligations**

Verify the entry, declared build roles, actual bindings, installed body and proof coverage. Missing inputs or pending goals prevent delivery. Neither a matching label nor a supplied provenance string discharges a goal.

**Functions**

[`elabDeliver`](#e017) · [`cover`](#e040) · [`checkTargets`](#e047) · [`Registry.checkBuild`](#e064) · [`Registry.demand`](#e050) · [`Registry.coverage`](#e051)

## Statement identity and coverage (C18.5)

### Judgment

**Core term**

The mathematical judgment `JudgmentRef` contains the logic configuration, kernel observation, empty external context and closed target. The target binds its universe parameters, encoded expression, referenced declarations, checked opaque bodies and axiom dependencies. Local hypotheses occur under binders in the term.

**Checks and obligations**

The logic fixes the Lean kernel version and conversion rules with the allowed axioms `propext`, `Quot.sound` and `Classical.choice`. Close the target and audit the actual dependency graph. Changing a used definition can change the judgment even if its printed statement stays the same.

**Functions**

[`Registry.create`](#e072) · [`Registry.closure`](#e054) · [`Registry.term`](#e049) · [`Registry.judgment`](#e048)

### Instantiation

**Core term**

An `InstantiationReceipt` binds the selected core, required template, ordered late bindings and judgment. Each binding records its position, instantiated domain, actual value and build role. A delivery request binds the selection, core, artifact, image, entry and ordered receipts.

**Checks and obligations**

Reconstruct the chosen declaration, source clause and build. Reapply each template to the actual subject and values. A late value can be relevant to the binding even when its substitution leaves the judgment unchanged.

**Functions**

[`Registry.descriptor`](#e052) · [`Registry.select`](#e063) · [`Registry.build`](#e053) · [`Registry.demand`](#e050) · [`checkTargets`](#e047)

### Required occurrences

**Core term**

A required occurrence `GoalOccurrence` is the triple of request, position and instantiation receipt. For example, two clauses requiring the same proposition occupy two positions. They may share one checked proof and one judgment. The coverage relation still has two rows.

**Checks and obligations**

Rebuild the demand, match each actual declaration kind, type, value, universe parameters, axioms and judgment. Retain a missing witness as pending. A request identifier, label, location or elapsed time affects the mathematical target only if the statement itself refers to it.

**Functions**

[`cover`](#e040) · [`Registry.coverage`](#e051) · [`Registry.judgment`](#e048)

## Data, classes and derivation

### P012 · P013 · P110

```text
P012  struct Box { val : Nat }
P013  struct Box<T> { val : T }
P110  val : Nat
```

**Core term**

A structure yields a single-constructor inductive type, its eliminator and field projections. Generic names in these headers become explicit `Type` parameters. Each field gives the constructor a typed argument in declaration order.

**Checks and obligations**

Check the structure and field domains under the preceding binders. The declaration introduces no separate contract. A value must later supply each field at its declared type.

**Functions**

[`expStruct`](#e097) · [`expStructGen`](#e098) · [`expType`](#e105)

### P008 · P009 · P039

```text
P008  enum Color { red, blue }
P009  enum Opt<T> { nil, just(T) }
P039  just(T)
```

**Core term**

An enumeration yields an inductive family `D`. A constructor with arguments `A₁ … Aₙ` has type `A₁ → … → Aₙ → D T₁ … Tₘ`, using the explicit type parameters of the declaration. The nullary case has just the result type.

**Checks and obligations**

Lean checks the constructor types, universes and strict positivity. Using the eliminator later requires a branch for every reachable case or an accepted coverage argument.

**Functions**

[`expEnum`](#e102) · [`expEnumGen`](#e103) · [`expType`](#e105)

### P014 · P117 · P015 · P118

```text
P014  trait HasSize(T : Type) { fn size(x : T) -> Nat }
P117  fn size : Nat
P015  trait HasSize { fn size(x : Self) -> Nat; }
P118  fn size(x : T) -> Nat
```

**Core term**

A trait declares a class record. The parameterized form takes typed fields from method declarations. The receiver form adds `Self : Type` and converts each signature to a sequence of arrows, replacing bare `self` by `Self`.

**Checks and obligations**

Check all parameter and field types. A method returning a proposition makes its proof a field required of an instance. No dictionary is supplied by the trait itself.

**Functions**

[`expTrait`](#e099) · [`expTraitSelf`](#e100) · [`expParams`](#e112)

### P010 · P116

```text
P010  impl HasSize for Box { fn size(x : Box) -> Nat { 1 } }
P116  fn size(x : Box) -> Nat { 1 }
```

**Core term**

An implementation constructs an instance record for the class at the specified receiver type. Its fields are lambdas over the method parameters. The body carries the written result type as an annotation inside those lambdas.

**Checks and obligations**

Check the body against that annotation and the method against the class field. Bare `self` uses the receiver type. Each required field, including any law, must be supplied.

**Functions**

[`expImpl`](#e101) · [`expBlock`](#e108) · [`expType`](#e105)

### P016 · P040 · P041

```text
P016  struct Box derives Eq { val : Nat }
P040  Eq(key = x) using eqKey
P041  key = x
```

**Core term**

Form the structure, select a recipe and apply it to a checked record view. The supported requests yield decidable equality, a hash dictionary or a codec, together with the corresponding denotation theorem. The hash and codec use the frozen parameters and both field dictionaries.

**Checks and obligations**

Require a closed pair of `Nat` fields, a unique recipe and configuration, checked projections and reconstruction, and no instance conflict. Only a codec accepts the static `format` key. Check the selected algorithm or format and its law before registration.

**Functions**

[`Derive.elabCompact`](#e080) · [`Derive.coreStruct`](#e084) · [`Derive.selectPlan`](#e082) · [`Derive.makeView`](#e085) · [`Derive.Plan.terms`](#e083) · [`Derive.register`](#e086)

### P017

```text
P017  enum Color derives Eq { red, blue }
```

**Core term**

A request to derive an enumeration has no dictionary or theorem.

**Checks and obligations**

Refuse with `OutsideProfile`. The checker supplies no enumeration tag scheme.

**Functions**

[`Derive.rejectEnum`](#e081)

## Names, universes and types

### P139 · P182 · P070 · P091

```text
P139  Ns::x
P182  Nat
P070  x
P091  Ns::x
```

**Core term**

A local name resolves to its binder. A qualified path resolves to a constant with its namespace components and universe arguments. Built-in constructors have conventional source spellings such as `Nat::Succ` for `Nat.succ`.

**Checks and obligations**

Resolve the name in the actual scope. A value cannot become a namespace by projection. At a type boundary the resolved term must have a sort.

**Functions**

[`prepare`](#e114) · [`expExpr`](#e104) · [`expType`](#e105) · [`elabPath`](#e119)

### P134 · P135 · P196 · P045

```text
P134  max(u, v)
P135  0
P196  @<u, 0>
P045  f@<u>
```

**Core term**

A numeral gives a universe level. A name denotes a bound level or the head of `succ(u)`, `max(u,v)` or `imax(u,v)`. A level list instantiates the selected constant in order, also when it is passed as a value.

**Checks and obligations**

Check the operators, arity and level scope. Explicit levels need a constant with exactly that many universe parameters. The resulting levels must satisfy the surrounding type constraints.

**Functions**

[`readLevel`](#e116) · [`readLevels`](#e117) · [`atLevels`](#e124) · [`elabSourceTerm`](#e118)

### P184 · P185 · P191 · P201 · P202 · P206

```text
P184  Prop
P185  Type
P191  Type<u>
P201  Sort<succ(0)>
P202  Prop
P206  Type<max(u, v)>
```

**Core term**

`Prop` denotes `Sort 0`. Plain `Type` denotes `Sort 1`. At level `u` the two constructors `Sort` and `Type` denote `Sort u` and `Sort (succ u)` respectively, in both type and expression positions.

**Checks and obligations**

Resolve simple or compound levels and check the resulting sort. These forms add no evidence slot.

**Functions**

[`expType`](#e105) · [`elabSourceTerm`](#e118) · [`elabPath`](#e119) · [`readLevel`](#e116)

### P183 · P167 · P090

```text
P183  (Nat)
P167  ({Nat})
P090  (x)
```

**Core term**

Parentheses and the braced type grouping pass through the inner term. They only control parsing.

**Checks and obligations**

Parenthesize a block used as a header type. Check the inner term against the surrounding expectation. Grouping adds no proof obligation.

**Functions**

[`undelimitedHeader?`](#e068) · [`prepare`](#e114) · [`expType`](#e105) · [`expExpr`](#e104)

### P165 · P178 · P181 · P190

```text
P165  fn(Nat) -> Nat
P178  Nat -> Nat
P181  (x : Nat) -> Fin(x)
P190  pi (x : Nat) -> Fin(x)
```

**Core term**

An arrow is a dependent product with an unused binder. A named arrow and `pi` introduce `Π (x : A), B x`. Function type syntax folds its argument types from right to left over the result. With no arguments only the result remains.

**Checks and obligations**

Check each domain and the codomain in the extended context, including their universe levels. A term at this type must return the instantiated codomain for each argument.

**Functions**

[`prepare`](#e114) · [`expType`](#e105) · [`readType`](#e027)

### P177 · P171 · P173

```text
P177  List<Nat>
P171  F::<Nat>
P173  F@<u><Nat>
```

**Core term**

Apply the selected type path to a generic prefix, optionally at explicit universe levels. A prepared generic path consumes the corresponding leading binders. For an imported unindexed inductive type these include its parameters. The projection also recognizes abbreviation heads.

**Checks and obligations**

Check availability and visibility of each slot, elaborating its actual argument at the domain obtained so far. Indexed families must respect the declared visibility of their indices. The result must fit the expected sort or slot.

**Functions**

[`elabPath`](#e119) · [`checkSlots`](#e177) · [`atLevels`](#e124) · [`positional`](#e125) · [`expType`](#e105)

### P166 · P189

```text
P166  (F)(x)
P189  Fin(x)
```

**Core term**

Apply a type family or a parenthesized head to ordinary expression arguments. A path with empty parentheses contributes the head alone.

**Checks and obligations**

Check each index against its dependent domain and resolve implicit parameters and dictionaries. The enclosing type check requires a sort.

**Functions**

[`expType`](#e105) · [`elabPath`](#e119) · [`ordinaryTerm`](#e113) · [`applications`](#e044)

### P187 · P188

```text
P187  sigma (x : Nat) -> Fin(x)
P188  refine (x : Nat) { x > 0 }
```

**Core term**

A dependent pair forms `Sigma (fun x : A => B x)`. A refinement forms `Refine A (fun x => P x)`, lifting a Boolean predicate with `holds`. An underscore binds a fresh inaccessible variable.

**Checks and obligations**

Check the family in the extended scope. A pair value needs both components at their dependent types. A refinement value needs its data and a proof of the predicate at those data.

**Functions**

[`familyTerm`](#e121) · [`elabPath`](#e119) · [`holds`](#e111)

### P203 · P207

```text
P203  exists (n : Nat), Eq(n,n)
P207  forall (x : Nat), Eq(x,x)
```

**Core term**

A universal quantifier produces `∀ x : A, P x`. An existential produces `Exists (fun x : A => P x)`. Both use the indicated domain, with a fresh binder for an underscore.

**Checks and obligations**

The body itself must be a proposition. Proving the universal requires a proof for arbitrary `x`. The existential requires a witness and proof at that witness.

**Functions**

[`quantify`](#e120) · [`elabPath`](#e119) · [`elabSourceTerm`](#e118)

### P105 · P106 · P107 · P108 · P192 · P193 · P194 · P195

```text
P105  p and q
P106  p implies q
P107  not p
P108  p or q
P192  P and Q
P193  P implies Q
P194  not P
P195  P or Q
```

**Core term**

The words `and`, `or`, `not` and `implies` construct `And P Q`, `Or P Q`, `Not P` and `P → Q` in either type or expression position.

**Checks and obligations**

Each operand must inhabit `Prop`. The proof rules are respectively pairing, choice of disjunct, refutation and implication introduction. Boolean operations have separate syntax.

**Functions**

[`logicTerm`](#e122) · [`quantify`](#e120)

### P179 · P180

```text
P179  &Nat
P180  &mut Nat
```

**Core term**

Borrowed and mutably borrowed type syntax has no core type.

**Checks and obligations**

The type expander refuses both forms with `closed_borrow`. No ownership premise is inferred.

**Functions**

[`expType`](#e105)

## Applications, literals and operations

### P060 · P051

```text
P060  f(x)
P051  using x = y
```

**Core term**

A call applies the callee to the written arguments. Empty parentheses give just the callee. A `using` argument fills the named binder. In a computation with control flow, evaluate the callee and written arguments in order, then rebuild the call with the values.

**Checks and obligations**

Check dependent domains, synthesize omitted instance and implicit arguments and meet each instantiated guard. A recorded argument alias applies only to its resolved declaration. A shadowing local does not acquire it.

**Functions**

[`expExpr`](#e104) · [`applications`](#e044) · [`elabApplication`](#e042) · [`resolveArguments`](#e043) · [`localEvidence`](#e073) · [`writtenCall`](#e136) · [`withCallee`](#e138) · [`lowerArgs`](#e134) · [`advance`](#e139)

### P044 · P031 · P032

```text
P044  explicit f(x, y)
P031  (f)
P032  Ns::f::<Nat>
```

**Core term**

`explicit` uses the selected path or grouped expression as the function, without automatic prefix insertion. Each positional argument constructs one application node at the next binder, including a hidden proof or dictionary binder.

**Checks and obligations**

Supply the required binders in order. Named arguments are excluded in this mode. The residual function or result must have the expected type.

**Functions**

[`positionalHead`](#e126) · [`positional`](#e125) · [`elabSourceTerm`](#e118) · [`withCallee`](#e138)

### P046 · P168

```text
P046  f::<Nat>
P168  F<|x| x>
```

**Core term**

The suffix `::<…>` fills leading generic slots on an expression. When the opening angle and lambda bar are adjacent, the reader restores the lambda as the first generic argument. Each supplied argument yields an application to the previous result.

**Checks and obligations**

Check that the selected prefix exists and has implicit visibility. Check each supplied term at its actual slot type. Leave following binders to the enclosing call.

**Functions**

[`genericExpr`](#e178) · [`openLambda`](#e179) · [`checkSlots`](#e177) · [`elabGenericItem`](#e123) · [`positional`](#e125) · [`atLevels`](#e124)

### P169 · P170 · P174

```text
P169  { x }
P170  do { x }
P174  1
```

**Core term**

In a generic argument, a block or `do` block supplies its computed term, and a literal supplies its elaborated value. An ordinary type path may also contain a checked block or literal as an index.

**Checks and obligations**

Check the value at the current domain, including restrictions on control transfer in an index. A literal or block used as a type must itself elaborate to a type.

**Functions**

[`genericExpr`](#e178) · [`elabGenericItem`](#e123) · [`elabPath`](#e119) · [`expBlock`](#e108)

### P075 · P136 · P137 · P172 · P047 · P175

```text
P075  |x : Nat| x
P136  x
P137  x : Nat
P172  |x| x
P047  || 0
P175  || x
```

**Core term**

A lambda becomes nested `fun x => …` terms, one per parameter, with the written domains when present. The empty binder list `||` introduces an ignored `Unit` argument. The same conversions apply in generic argument position. A lambda with propagation has its own result boundary.

**Checks and obligations**

Infer unannotated domains from the function type or uses, check the body at the resulting codomain, and prevent a capture of mutable storage across the boundary. The body keeps its own obligations.

**Functions**

[`expExpr`](#e104) · [`genericExpr`](#e178) · [`elabSourceTerm`](#e118) · [`elabLambdaResult`](#e141) · [`validateCaptures`](#e171)

### P055

```text
P055  (x : Nat)
```

**Core term**

The annotation `(e : T)` checks `e` with expected type `T` and keeps the elaborated value.

**Checks and obligations**

Form `T` and establish the type of `e`. Any implicit evidence required by the expression must still be resolved.

**Functions**

[`expExpr`](#e104) · [`lower`](#e130) · [`readType`](#e027)

### P048 · P109 · P088 · P063 · P097

```text
P048  1nat
P109  1u64
P088  42
P063  'a'
P097  "hello"
```

**Core term**

A bare numeral uses the expected numeric type and its `OfNat` instance. The suffixes `nat` and `u64` explicitly select `Nat` and `UInt64`. Character and string literals give `Char` and `String` values.

**Checks and obligations**

Check lexical validity and the selected instance. An unresolved numeric type cannot be generalized by guessing a literal interpretation. These values introduce no postcondition.

**Functions**

[`expExpr`](#e104) · [`prepare`](#e114) · [`ordinaryTerm`](#e113)

### P053 · P100 · P083 · P064 · P082 · P085 · P056

```text
P053  x + y
P100  x - y
P083  x * y
P064  x / y
P082  x % y
P085  -x
P056  xs ++ ys
```

**Core term**

Addition, subtraction, multiplication, division, remainder, negation and append select `HAdd.hAdd`, `HSub.hSub`, `HMul.hMul`, `HDiv.hDiv`, `HMod.hMod`, `Neg.neg` and `HAppend.hAppend` with their inferred type arguments and instances.

**Checks and obligations**

Resolve the operator at the actual operands. `a - b` on naturals requires evidence of `b ≤ a` in scope for these values. Bare integer division and remainder and string addition are refused. A named operation may have its own domain evidence.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`strictChild`](#e174) · [`checkTypedOps`](#e110)

### P065 · P084

```text
P065  x == y
P084  x != y
```

**Core term**

`==` yields Boolean equality. The standard natural-number instance uses `natEqual`. Other admitted instances use `lawfulEqual` with a reflection witness. `!=` applies `Bool.not` to that result.

**Checks and obligations**

Resolve the exact type and equality dictionary. Apart from the recognized natural-number instance, supply `LawfulBEq` for that dictionary. There is no default floating-point equality. A Boolean comparison alone is no proof of propositional equality.

**Functions**

[`expExpr`](#e104) · [`applications`](#e044) · [`elabComparison`](#e041) · [`checkTypedOps`](#e110)

### P080 · P076 · P069 · P068

```text
P080  x < y
P076  x <= y
P069  x > y
P068  x >= y
```

**Core term**

The four order tests give `LT.lt a b`, `LE.le a b` and the corresponding relations with operands reversed for greater-than and greater-or-equal.

**Checks and obligations**

Resolve the order instance. In a decision context a decidability instance must also be available. A branch may use evidence only for its own test at those values.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`checkTypedOps`](#e110)

### P054 · P089 · P086

```text
P054  p && q
P089  p || q
P086  !p
```

**Core term**

Boolean conjunction and disjunction give short-circuit tests. In control flow the first operand selects between the second computation and the fixed answer `false` or `true` respectively. Negation gives `Bool.not`.

**Checks and obligations**

Require Boolean operands and a Boolean result. Only the selected computation runs. Type checking covers both possible paths.

**Functions**

[`expExpr`](#e104) · [`lowerIf`](#e132) · [`strictOperation`](#e137)

## Fields, lists and arrays

### P066

```text
P066  x .field
```

**Core term**

Select a named field by applying the resolved projection or dot function to the receiver. In a sequence the receiver is evaluated once and the saved value is projected.

**Checks and obligations**

Resolve the name at the receiver type and check any remaining arguments against the expected type.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P078

```text
P078  [x, y]
```

**Core term**

A list literal gives nested `List.cons` ending in `List.nil`. Evaluate the elements in source order.

**Checks and obligations**

All elements share one type. The empty list needs enough context to fix it.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`lowerArgs`](#e134)

### P093 · P113 · P111

```text
P093  Box { val : x }
P113  val : x
P111  Box { val }
```

**Core term**

Resolve the structure head and its parameters first. Bind the initializers once each in written order. Apply the constructor to the saved values in schema order. A shorthand entry uses its label as a lexical reference at that point.

**Checks and obligations**

Every field must occur exactly once. Require supported runtime fields, resolved parameters, valid stages and available bindings. Recheck field slots, source occurrences and normal exits against the resolved schema and evaluation plan.

**Functions**

[`elabSourceTerm`](#e118) · [`schemaFor`](#e195) · [`matchFields`](#e196) · [`recordFields`](#e142) · [`lowerRecord`](#e135) · [`Schema.assemble`](#e197) · [`FieldInit.resolve`](#e143) · [`ResolvedRecord.plan`](#e144) · [`Registry.recordPlans`](#e065)

### P092 · P112

```text
P092  { val : x }
P112  ..other
```

**Core term**

A record without a type head and a record spread have no constructor expansion.

**Checks and obligations**

Supply the structure head and individual fields. The respective refusals are `record_needs_type` and `UnsupportedRecordSpread`.

**Functions**

[`expExpr`](#e104) · [`matchFields`](#e196) · [`recordFields`](#e142) · [`lowerRecord`](#e135)

### P074

```text
P074  xs[i]
```

**Core term**

Read `a[i]` as `Array.get a i`. Save the receiver before evaluating the index.

**Checks and obligations**

The index must have type `Fin a.size` for that saved array. A string index needs an explicit choice of unit and is refused with `AmbiguousStringIndex`.

**Functions**

[`strictOperation`](#e137) · [`arrayBound`](#e149) · [`lowerArgs`](#e134)

## Local state and exits

### P029 · P028 · P077 · P043

```text
P029  { let x = 1; x }
P028  { let x = 1; }
P077  { let x = 1; x }
P043  do { 0 }
```

**Core term**

A block binds statements in order and gives its tail value, or `Unit.unit` on normal completion without a tail. A `do` block uses the same boundary. Simple values use nested lets. Control flow passes each new view of the locals to the rest of the block and restores the enclosing scope on exit.

**Checks and obligations**

Scan all children for exits, captures and unsupported contexts. Check even the suffix after an unconditional jump, using hypothetical locals if necessary. Such a suffix supplies no result constraint or emitted code.

**Functions**

[`elaborate`](#e129) · [`preflight`](#e172) · [`project`](#e128) · [`lower`](#e130) · [`lowerBlock`](#e131) · [`expBlock`](#e108) · [`expLetsList`](#e109)

### P131 · P130

```text
P131  let x = 0;
P130  let mut x : Nat = 0;
```

**Core term**

A local binding saves the initializer and extends the scope. A mutable binding also permits later versions of the same local. A final immutable alias of a procedure block may pass the expected procedure type back to that block.

**Checks and obligations**

Check the annotation when present. A mutable binding needs a determined type. An unannotated bare numeric initializer for it requires a type.

**Functions**

[`inferStatement`](#e181) · [`readAnnotation`](#e182) · [`checkSnapshot`](#e183) · [`lowerBlock`](#e131) · [`expLetsList`](#e109)

### P057 · P129

```text
P057  x = y
P129  x := y;
```

**Core term**

Assignment installs the next immutable version of a writable local and yields unit. For an indexed write, save the right side first, evaluate the index, then apply `Array.set` to the current array.

**Checks and obligations**

The target must be writable and the value must have the target type. The index must prove the bound for the array current after both computations.

**Functions**

[`inferStatement`](#e181) · [`writeIndex`](#e150) · [`arrayBound`](#e149)

### P125 · P133

```text
P125  let _ = f(x);
P133  f(x);
```

**Core term**

An explicit discard binds the value once and continues with unit. An expression statement also discards its result. Discarding a description does not execute the described operation.

**Checks and obligations**

An expression statement cannot silently discard an `Eff` value. Use an explicit discard or admit the operation.

**Functions**

[`inferStatement`](#e181) · [`lowerBlock`](#e131)

### P132

```text
P132  let* x = f();
```

**Core term**

In an ordinary monadic block `let*` expands to a Lean monadic bind with the rest of the block as its continuation.

**Checks and obligations**

The monad and bind types must resolve. This spelling grants no permission to execute `Eff` and has no separate rule for active control flow.

**Functions**

[`expLetsList`](#e109) · [`inferStatement`](#e181)

### P071 · P072 · P073

```text
P071  if c { x } else { y }
P072  if c { x } else if d { y } else { z }
P073  if c { x }
```

**Core term**

A value conditional gives a Lean conditional. In control flow a Boolean test selects one continuation by `cond`. Each further test belongs in the preceding false branch. A missing else supplies unit on that branch.

**Checks and obligations**

Check both paths. Normal exits must meet the result constraint and their procedure states must have a common type. The no-else form needs a context accepting unit.

**Functions**

[`expExpr`](#e104) · [`lowerIf`](#e132) · [`Boundary.join`](#e157)

### P094 · P127 · P123

```text
P094  return x
P127  return;
P123  fail err;
```

**Core term**

A return selects the enclosing result, with `Unit.unit` for an empty return. Under `throws R` the two exits are `Except.ok value` and `Except.error error`. A procedure wraps completion in `Eff.ret`. A loop carries an escaping result past the loop.

**Checks and obligations**

Check each live success against the payload type and each failure against the declared error type. A `fail` requires a throwing boundary. No later statement may change the selected result.

**Functions**

[`inferStatement`](#e181) · [`Boundary.outcome`](#e153) · [`Boundary.done`](#e175) · [`Boundary.succeed`](#e155) · [`Boundary.failWith`](#e156) · [`Eff.ret`](#e166)

### P101

```text
P101  f(x)?
```

**Core term**

Postfix `?` eliminates the value by cases. Continue with the payload on success. On absence or error, complete the enclosing boundary with `none` or the same error.

**Checks and obligations**

Require compatible `Option` input and output without a throws clause, or `Except` on both sides with definitionally equal error types. The normal payloads may differ.

**Functions**

[`lower`](#e130) · [`Boundary.propagate`](#e159) · [`Boundary.done`](#e175) · [`Boundary.join`](#e157)

## Effect descriptions and sequencing

### P049

```text
P049  proc { 0 }
```

**Core term**

A procedure block constructs a value of the expected `Eff E A` type. Build a fresh return boundary and raise the internal state universe if required. A still unconstrained effect variable at sealing becomes the signature with no requests.

**Checks and obligations**

The block requires an expected interface. Solve the result and effect constraints, check the inferred state universe fits the interface, and verify the completed term. Constructing the description performs no operation.

**Functions**

[`elabProcTerm`](#e140) · [`elaborate`](#e129) · [`Boundary.sealEffect`](#e154) · [`Eff.raiseState`](#e190) · [`pureEffect`](#e193)

### P042 · P119 · P120

```text
P042  (<- read())
P119  let x <- read();
P120  let x <-? read();
```

**Core term**

Admission produces `Eff.bind description (fun x => rest)`. The expression passes the value onward. A binding matches it, and `<-?` propagates failure before matching the success. A pure description can be lifted. Within recursion an outer operation is embedded in the call signature.

**Checks and obligations**

Require a procedure, a determined description with domain evidence, and a single pattern covering the entire result being bound. Compare nonpure signatures by definitional equality. Other changes of signature require an explicit lift.

**Functions**

[`lower`](#e130) · [`control`](#e184) · [`inferStatement`](#e181) · [`Boundary.admit`](#e152) · [`Boundary.admission`](#e158) · [`Boundary.propagate`](#e159) · [`admitPattern`](#e151) · [`Eff.bind`](#e164) · [`Eff.liftPure`](#e188) · [`Eff.inCalls`](#e189)

### Primitive operations

**Core term**

A primitive request stores a continuation indexed by its response type. A nonreturning description can take silent steps forever. Mapping a description translates requests forward and responses back. Bind inserts a silent transition when the left side returns.

**Checks and obligations**

A visible transition needs a response at the exact request index. The finite return judgment records silent transitions and request–response pairs. It does not prove termination.

**Functions**

[`Eff.perform`](#e165) · [`Eff.never`](#e191) · [`Eff.mapEffect`](#e192) · [`Eff.bind`](#e164) · [`Eff.Runs`](#e180)

### Observation and recovery

**Core term**

A bounded observer returns a trace prefix with a result, a saved state or a pending request. Resume an unanswered request at its saved continuation. A serialized suspension carries the execution image, frame data, cursor and bindings.

**Checks and obligations**

Check image identity, frame width and live bindings. Recovery needs a stored result for the same request and arguments. Absence of a receipt leaves the external commit uncertain.

**Functions**

[`Eff.runFrom`](#e162) · [`Eff.resume`](#e163) · [`Journal.decode`](#e205) · [`Journal.reconnect`](#e204) · [`Journal.recover`](#e203)

## Iteration

### P103 · P128

```text
P103  while c { f(x) }
P128  while c { f(x) }
```

**Core term**

An unranked while in a procedure gives `Eff.iterate initial step`. The Boolean guard runs at each header. A false guard exits with the state after the test. A normally completed body repeats the loop.

**Checks and obligations**

The body must complete normally with unit or take an allowed exit. Pure while loops need a checked ranking. No termination proof is inferred from a finite observation of a procedure.

**Functions**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`Eff.iterate`](#e167)

### P050 · P126

```text
P050  while c invariant i : p; decreases n; { 0 }
P126  while c decreases n; { f(x) }
```

**Core term**

A ranked pure loop applies `ranked` to its initial state, step, conjunction of invariants and natural number rank, followed by proofs. Compute both predicates and rank on snapshots of the loop state.

**Checks and obligations**

Require distinct invariant labels, propositional invariants, initialization, preservation and strict rank decrease on every continuing step. Effectful ranking requires a run contract and is left unresolved here.

**Functions**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`checkRank`](#e160) · [`invariantProof`](#e169) · [`ranked`](#e186)

### P067 · P124

```text
P067  for x in xs { f(x) }
P124  for x in xs { f(x) }
```

**Core term**

Evaluate the iterable once. Traverse a list in order, converting an array by `Array.toList`. Apply `forValues` or its procedure variant to the state, item step and list.

**Checks and obligations**

Require a supported finite collection and a well-typed step for its element type. The list supplies the structural decrease. Early exits skip the remaining items.

**Functions**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`forValues`](#e187) · [`Eff.forValues`](#e168)

### P121 · P122

```text
P121  break;
P122  continue;
```

**Core term**

A break constructs `leaveLoop`. A continue constructs `advanceLoop`. Each carries the current versions of the loop locals in the state expected by the nearest loop.

**Checks and obligations**

Require an enclosing loop. Continuing a ranked loop has the same preservation and descent obligations as a normal back edge.

**Functions**

[`inferStatement`](#e181) · [`loopMachine`](#e161) · [`lowerLoop`](#e133)

## Elimination and patterns

### P081 · P027

```text
P081  match x { just(y) => y, _ => 0 }
P027  just(x) => x
```

**Core term**

Evaluate the discriminant once. A local parameter can serve directly as the discriminant so that Lean can recognize structurally smaller fields. A flat match applies the family eliminator to the parameters, motive, indices, saved value and one minor premise per constructor. A supported nested match uses Lean's matcher. Control flow gives each branch its continuation.

**Checks and obligations**

Check the family, field types and branch results. Supply a branch for every reachable constructor or prove it impossible. Reject repeated flat heads. Check the result again where the elimination rejoins its context.

**Functions**

[`matchTerm`](#e127) · [`lowerMatch`](#e185) · [`traceMatch`](#e176) · [`Elimination.arms`](#e202) · [`Elimination.eliminate`](#e200) · [`patternTree`](#e146)

### P052

```text
P052  match with (x) { just(y) => y }
```

**Core term**

The parenthesized `match with` form generalizes the relevant facts over the pure discriminant before elimination. Each branch receives the resulting specialized premises.

**Checks and obligations**

Check purity and the dependencies of the generalized family. Validate the branch transports and reapply the original facts at the saved value. An active nested match that needs a motive is refused.

**Functions**

[`matchTerm`](#e127) · [`lowerMatch`](#e185) · [`generalizeFacts`](#e199) · [`Elimination.eliminate`](#e200) · [`traceMatch`](#e176)

### P204

```text
P204  match x returning (|a| Nat) { .Zero => 0, .Succ(n) => n }
```

**Core term**

The expression after `returning` supplies the motive of `casesOn`. Apply it to the indices followed by the saved major premise. Check each minor against the corresponding specialized motive.

**Checks and obligations**

Require a complete motive, flat arms and the declared result at re-entry. Nested explicit patterns and dependent transport through active exits are unsupported.

**Functions**

[`matchTerm`](#e127) · [`Elimination.supplied`](#e201) · [`Elimination.arms`](#e202) · [`lower`](#e130)

### P205

```text
P205  (.some(x))
```

**Core term**

Parentheses delimit a subpattern. Normalization removes the grouping node before pattern elaboration.

**Checks and obligations**

The enclosed pattern retains the same family, arity and binding requirements.

**Functions**

[`expressionTokens`](#e115) · [`patternTree`](#e146)

### P153 · P152 · P150 · P149

```text
P153  x
P152  Opt::just(x)
P150  .just(x)
P149  Opt::just@<u>(x)
```

**Core term**

A single bare identifier binds the matched value. A qualified constructor or a relative member of the exposed inductive family gives a constructor pattern with the family's parameters inserted. Recurse on the explicit fields.

**Checks and obligations**

Check membership in that family, distinct fresh binders and explicit field count. Written levels must coincide with the levels of the discriminant.

**Functions**

[`Pattern.binder`](#e147) · [`patternTree`](#e146) · [`CtorView.read`](#e198) · [`readLevels`](#e117) · [`expPat`](#e106)

### P148 · P151 · P164

```text
P148  Opt::just::<T = U>(x)
P151  .just::<U>(x)
P164  T = U
```

**Core term**

An instantiation list names hidden constructor fields or selects them positionally. Insert a binder or wildcard at each selected slot and holes at the remaining hidden slots.

**Checks and obligations**

Use only labels or only positions. A label must resolve uniquely to a hidden field. Positions must form an implicit prefix. No slot may occur twice.

**Functions**

[`CtorView.select`](#e145) · [`patternTree`](#e146) · [`Pattern.wrap`](#e148)

### P146 · P147

```text
P146  explicit Opt::just(T, x)
P147  explicit Opt::just@<u>(T, x)
```

**Core term**

A fully explicit pattern accounts for uniform parameters first and then every constructor field, including hidden fields. Aliases of parameters become local definitions of the already determined values.

**Checks and obligations**

A uniform parameter permits only an alias or wildcard. Check the full arity and every written universe against the family instance.

**Functions**

[`patternTree`](#e146) · [`CtorView.read`](#e198) · [`Pattern.wrap`](#e148) · [`readLevels`](#e117)

### P154 · P155

```text
P154  1
P155  _
```

**Core term**

A number becomes a literal pattern. A wildcard binds nothing and can cover remaining constructors.

**Checks and obligations**

Check the literal at the discriminant type. A wildcard cannot make a missing branch proof disappear when that branch needs a result. A redundant trailing catch-all in a flat elimination is refused.

**Functions**

[`expPat`](#e106) · [`patternTree`](#e146) · [`Elimination.arms`](#e202)

## Calculation proofs and incomplete programs

### P199 · P030

```text
P199  calc (x) { == x by { rfl }; }
P030  == y by { rfl };
```

**Core term**

A calculation composes a nonempty sequence of proofs. Freeze each adjacent pair of endpoints, the relation, the unique composition rule and the final conversion before running any tactic. Compose by equality transport or a registered transitivity theorem.

**Checks and obligations**

Prove each frozen step with its written tactic or try assumption, reflexivity and decision in order. Check the type after reflection and after each composition. The final proof must have the original goal type.

**Functions**

[`Calc.calcTactic`](#e087) · [`Calc.plan`](#e088) · [`Calc.choose`](#e095) · [`Calc.checkChain`](#e089) · [`Calc.evidence`](#e091) · [`Calc.compose`](#e090) · [`Calc.finish`](#e096)

### P159

```text
P159  ==
```

**Core term**

A comparison step builds the actual comparison with its chosen instances. The raw goal asserts its Boolean test holds. A checked bridge may recover a proposition, including equality for the registered natural number comparison.

**Checks and obligations**

Require the exact operator and instances for a bridge. A Boolean test without a bridge keeps its own relation. Composition cannot silently grant it the laws of propositional equality.

**Functions**

[`Calc.freeze`](#e093) · [`Calc.boolRoute`](#e094) · [`Calc.choose`](#e095)

### P160 · P161

```text
P160  Eq@<u>::<T>
P161  (rel)
```

**Core term**

A relation path with optional levels and arguments, or a parenthesized expression, supplies the relation. Apply it to the previous endpoint and then to the new expression at the determined second domain.

**Checks and obligations**

Check universe and argument counts, the second explicit input and the resulting proposition. There must be exactly one applicable rule at a join.

**Functions**

[`Calc.operator`](#e092) · [`Calc.freeze`](#e093) · [`Calc.choose`](#e095)

### P198

```text
P198  arith
```

**Core term**

The `arith` recipe expands to Lean's `omega` tactic. The result is a proof term in the current context.

**Checks and obligations**

The tactic must discharge the specified goal. The resulting term still requires kernel checking.

**Functions**

[`expandArithmetic`](#e194)

### P104 · P186 · P200

```text
P104  ?answer
P186  ?result
P200  ?goal
```

**Core term**

In a preview an expression hole becomes an opaque metavariable of the expected type. The preview records its context and dependencies. A missing type or proof requests input. A hole has no closed core definition.

**Checks and obligations**

Check token boundaries, reject keyword labels and allow repeated labels only for `_`. The expected type must be sufficiently determined. A preview grants no evidence and cannot install an unfinished declaration.

**Functions**

[`Draft.tokens`](#e074) · [`Draft.lexical`](#e078) · [`Draft.syntaxError?`](#e079) · [`Draft.preview`](#e077) · [`elabSourceTerm`](#e118) · [`Draft.inspect`](#e076) · [`Draft.pendingProof`](#e075)

## Recognized forms without a core term

### P058 · P059

```text
P058  &x
P059  &mut x
```

**Core term**

Borrow syntax has no value or reference expansion.

**Checks and obligations**

Both forms report `closed_borrow`. Use an ordinary value parameter.

**Functions**

[`expExpr`](#e104)

### P079

```text
P079  loop { break; }
```

**Core term**

A bare loop has no iteration rule.

**Checks and obligations**

It reports `closed_loop`. Use a checked finite traversal or a supported while loop.

**Functions**

[`expExpr`](#e104) · [`lowerLoop`](#e133)

### P087

```text
P087  null
```

**Core term**

The null token has no polymorphic value.

**Checks and obligations**

It reports `closed_null`. Represent optional data by `Option`.

**Functions**

[`expExpr`](#e104)

### P062 · P176

```text
P062  x as Nat
P176  (x as Nat)
```

**Core term**

The old cast, including its generic argument spelling, gives no conversion term.

**Checks and obligations**

It reports `closed_cast`. A named conversion must satisfy the usual application checks.

**Functions**

[`genericExpr`](#e178) · [`expExpr`](#e104)

### P061 · P095 · P096

```text
P061  x ^ y
P095  x << n
P096  x >> n
```

**Core term**

A single caret and two-character shift operators have no arithmetic expansion.

**Checks and obligations**

The caret reports `closed_caret` and the shifts report `closed_shift`. Use an unambiguous operator or named function.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P098 · P099

```text
P098  x === y
P099  x !== y
```

**Core term**

The three-character equality and inequality tests introduce no relation.

**Checks and obligations**

Both report `closed_strict_eq`. For a Boolean comparison use `==` or `!=`.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P102

```text
P102  pair.0
```

**Core term**

A decimal field number has no projection expansion.

**Checks and obligations**

It reports `closed_tuple_index`. Select a pair component by its field name.

**Functions**

[`expExpr`](#e104) · [`strictOperation`](#e137)

## Function identities

Each q identifies a declaration together with its referenced declarations under the closed identity calculation. Names are shown relative to their defining namespace. For a partial recursive definition the exported signature is opaque. A second q identifies the corresponding recursive implementation with the same type and universe parameters.

### E001

`elabOrdinary`

Declaration q  `sha256:bcaad59ee7917632bb9f156ad4b45e53feffa6b83413e1e2cb64592995a06133`

### E002

`elabOrdinaryProc`

Declaration q  `sha256:d68032af412a3e87cbafbc6a92c3d5eafe806340ed8fe6f4ad5bc54491bd8156`

### E003

`elabSpec`

Declaration q  `sha256:154a3a7bbeeec61b7824f5eb52ffba6393567c7856474b2e1b411da8b6463e15`

### E004

`elabSpecProc`

Declaration q  `sha256:b07785adb208531a1777df708372c0ed1936310160fb83c8dddcbfeb25005cb5`

### E005

`elabShort`

Declaration q  `sha256:4c9bd85c21fefbe6b92c9990e689bff1753f6a86ff2c204d34aae53f8096fa14`

### E006

`elabShortProc`

Declaration q  `sha256:1f9225dc78c046cef1fa00edd2bbedc7bc5b6da493a328a4ef76ac3ff20d61e0`

### E007

`elabMissingEffects`

Declaration q  `sha256:eab1e2bd52a8f8926040f948fedf4f01e64d842cba32b257192b3fe368463102`

### E008

`elabOverride`

Declaration q  `sha256:d1050c557cb3ffae5ca91596dbfd98bc84805b85848add96e9a75f3c2ba29255`

### E009

`elabOverrideContract`

Declaration q  `sha256:ff869280bc7839c15c80e078d7a3a365e2135d90d36cccdc02dbe15345a31a21`

### E010

`elabOverrideEffects`

Declaration q  `sha256:330f256da39e818ac93340ecee427d8ca05c459022558bae5ccf0d76a620d433`

### E011

`elabOverrideGuards`

Declaration q  `sha256:b0cecc60e30273f41d31feb010de0d423d679c0d2fe6b43a059d20f957ef9b3c`

### E012

`elabOverrideProc`

Declaration q  `sha256:af8059f61fc41f29e2fe35292d10b4ae372a7a9272d410980e6b77147d33c554`

### E013

`elabInvalid`

Declaration q  `sha256:9fea84d967a31a0259932e1a41c8db83f0a97b5ff0c2b5e07cd64068552cfd5e`

### E014

`elabPostProof`

Declaration q  `sha256:c2ac6821744270ddbb294a290c8b514600ce8c242ddb5abcf16cb2fe07b3aad5`

### E015

`elabBind`

Declaration q  `sha256:98104fb6f87409c86a2b8a7313d22af23af356df5db999de3bb550c1241f4ca4`

### E016

`elabWitness`

Declaration q  `sha256:d8b65ccb989300d14826dd45ed82c768f984d02097cd5d2d994768ee4e7ee11c`

### E017

`elabDeliver`

Declaration q  `sha256:f6217e0358cd80ade2f21264bdace92ba6356a2bb202a4d744e791f93e5355bc`

### E018

`headerOf`

Declaration q  `sha256:0b2157b5b9e323bc3955855b98f4e2fe17227b5e0c7ba87608ef3f870535c1b3`

### E019

`form`

Declaration q  `sha256:631d36cc48cc07ac744eaee136ec4f923f7d30ae357b494bd6da6828a22629b0`

### E020

`formPost`

Declaration q  `sha256:ca6ed16001920e0d24813084ba17ea6076e7f7dc69ed35bdd745b9d56a089ab4`

### E021

`formClaim`

Declaration q  `sha256:92e107fbc68af389e3c9b1186c46d5df2110f929fee1ae83cbfd6647e426d3bd`

### E022

`formTemplates`

Declaration q  `sha256:3fe76cd145cfe3f761358a3b46a4c9a1434c237dee8650156100ccb7c343a874`

### E023

`freeze`

Declaration q  `sha256:edae9f49e7b5ad17ebda6e84f801ac23af0bd77872d98f98752a6756356499cf`

### E024

`freezeProcedure`

Declaration q  `sha256:f35f31d6597567a781ecff061d162283bd94c1fb3e6849bf2f799edc16f14ab5`

### E025

`validateBlueprint`

Declaration q  `sha256:3834fd1605ddffcfaa76f623275924212d9cb56d86b542590f25d359fc23505f`

### E026

`writtenEqual`

Declaration q  `sha256:9da020fb4c7f9bd6daee2a9026ba7e377091eef83f683600f8420a21903a7627`

### E027

`readType`

Declaration q  `sha256:34bc3ca198908a4a9066d68adec7fa363e5cb53b9a7f7a3d6b4ac065517d2e4b`

### E028

`readEffect`

Declaration q  `sha256:c223b5809577f6fd84e06d7fb9ca245865d8a25b451074bcdb84b0361acae7e6`

### E029

`modes`

Declaration q  `sha256:08946f866bbd97bae6bef17e4e80d270aa1648f329362d09f88a641ff0211d74`

### E030

`readSlot`

Declaration q  `sha256:dfe4ddc9446387e66aca74b875532508aa8a3da85d8b1d4ff9fd508f78068f82`

### E031

`readContract`

Declaration q  `sha256:b1b0b3f7593feac2782448fc0f70bfb24441d35a3158e7b15d6bffae7cadfe39`

### E032

`inferComputation`

Declaration q  `sha256:1a3e72b00a26622957c3cbabc5c52093882f360d6aefbd98a98f14048fa38119`

### E033

`checkedFunction`

Declaration q  `sha256:f2cae0dffe99a13501cc9130589a3c0fd6a251cce8d0169c2659be0cd305d664`

### E034

`installBody`

Declaration q  `sha256:6bb9412dffddae20510d8c1afa3c24a3cb487472c8c9e0ff8f05603a5a465225`

### E035

`procedureBody`

Declaration q  `sha256:ca28fc7c47ea239f6bc79ccebb19d625adc93661986f3992cfcfd95b89e9e4e6`

### E036

`goalsOf`

Declaration q  `sha256:21f409abe4b3f6629b6d8921aeec450d136d82acb839845937b5e76fb7ecde36`

### E037

`instantiatePost`

Declaration q  `sha256:5cf751079e7ec4f14779436ead38a63582df2f59d32a43f48589f588c4b56993`

### E038

`bindClaim`

Declaration q  `sha256:31b4c53a2e72b37a7d6809aa6e325fc99a71124cbd5e94fcb89263a34357f01f`

### E039

`proveGoal`

Declaration q  `sha256:fc769bcd9f851d9978588a40f2d04fd0d23381f9a9bc573cd221bae9c82b4358`

### E040

`cover`

Declaration q  `sha256:b349ca5782530c0ade47deb5cea84351226887cd275229f3f34a988ef74335b3`

### E041

`elabComparison`

Declaration q  `sha256:107229529a9f8daae04053b5f92d5b27cb691f4014b436401f6205213166ee60`

### E042

`elabApplication`

Declaration q  `sha256:c2180df7eed8416526b6793e11f6d95d4ae8f4ef944386459d2a19f8e95a324b`

### E043

`resolveArguments`

Declaration q  `sha256:a52f5485a798fb6abcd86559bf69c204b150cf2d924787b35040a622f73ec600`

### E044

`applications`

Declaration q  `sha256:deff17f2419a6382fdaeb1b1dd1322df843292ffcd90cd7b239a2a543060010b`

Recursive body q  `sha256:3fb83ce07e0ee210519b82cb51f9cd5fad0d4428865e24b4d09accc629de5799`

### E045

`checkRelevance`

Declaration q  `sha256:6a8e8fab38c02c8a4a7a9ec528c83d641f79eaae8b50b558cf7deb3a6b93063a`

### E046

`checkInstantiation`

Declaration q  `sha256:c4a7869aef2c4d6162249884bb47eea3a4143c869c5a24463fd8b5c5d74ba883`

### E047

`checkTargets`

Declaration q  `sha256:8bca6e018f84628055afe25699c6085929c99b7d4e4c56b967b8b7ef97b24f25`

### E048

`Registry.judgment`

Declaration q  `sha256:fe3b94ac569e86a16258f9740f6c1eedeb2c37cb1cf0019df1a130000d93ef36`

### E049

`Registry.term`

Declaration q  `sha256:871fcdda572e988f9fbad3d08788018cad2e8cd14a0a1719eaf2e6f4d8ecd50f`

### E050

`Registry.demand`

Declaration q  `sha256:2238e47cbebd7e91b0b2f17efe6570eeb5ba896875e1fc9ffc0b22d1649039e8`

### E051

`Registry.coverage`

Declaration q  `sha256:0f4895678647d13db971e36017bfb9a13a2b1edc67740b7ae2718717cd2bf7e9`

### E052

`Registry.descriptor`

Declaration q  `sha256:a8983fc69671d0752894fd0e5130be3ef8afc487c913721d24ae091b98a47726`

### E053

`Registry.build`

Declaration q  `sha256:e827c73a79f0e615cbde4f4ad654764fa7ef10ced1e84be4e09bb5b10a41cbb6`

### E054

`Registry.closure`

Declaration q  `sha256:9c58f2ce6a2eda2a8dca3d79d09cb228c576cf71b8a023bb691f4dce482aa7b9`

### E055

`readInput`

Declaration q  `sha256:a9a4506b322c07da082651b1cfaced1adb6cceefe084cf6447a6eb0d5edefc6a`

### E056

`registerBlueprint`

Declaration q  `sha256:06b8f44e06be62be57e4885cb4f8bbfe70808f4cd3f19baa2bbe6b4d990c8b52`

### E057

`checkBody`

Declaration q  `sha256:8677aa73fea514648c662c899cf6afc876ef3325baf9f9cc9fa3a2e94ef04683`

### E058

`procedure`

Declaration q  `sha256:1439bd706a208c062a099fbd25b9d86cdc7ad2fc84bebef494c1a045743100ed`

### E059

`recordProgram`

Declaration q  `sha256:2f5976c3fa90ceb01b753eedf8e38cd497076be83bfc936064e9237723256eba`

### E060

`instantiateLocalPost`

Declaration q  `sha256:d63bf72568491a871f97496a94d07237ed00b3ff749145e18bcfb8833e53d306`

### E061

`install`

Declaration q  `sha256:66a3809faee2bd58c91f9122d0272b167c69b15ac37d3bdf61f3e53da0b2968d`

### E062

`checkRecursive`

Declaration q  `sha256:f322e57627c81090c5d83f6834cb25dd23c5a68fc05fd8235d8b0b28059f6672`

### E063

`Registry.select`

Declaration q  `sha256:d9a56f53a3e3682a9b4e001a253470f9f201ed033c2828adce9e638a54a21adb`

### E064

`Registry.checkBuild`

Declaration q  `sha256:155d848ff3d464c27f9062d6f6b364d19c7fa8093fac7b437aab7ee078b7cd1c`

### E065

`Registry.recordPlans`

Declaration q  `sha256:6ca91443ac3747ed499764019fdf2e58788018e9cc257c4abec2de87b77aab05`

### E066

`parseUnit`

Declaration q  `sha256:493a5fa33a955757ca5ac8ab80619fcdc14bec1313410ca5c661169014b3f421`

Recursive body q  `sha256:57b372a763165bcfb408fb6e57ac5c961a8b5a77b36372f3e1696d9feca79725`

### E067

`checkCommand`

Declaration q  `sha256:9b482476a6297a2e51ad5b5f2d917e20124367bc1b694d7b73c647b361a02c9b`

### E068

`undelimitedHeader?`

Declaration q  `sha256:9a90c7b75db38ed6f07df90e9f90cf67fa390d9c40b099ea4bfadf599eb8de41`

### E069

`elaborateOne`

Declaration q  `sha256:31034722e906183b96d42eb8a0b4d5e85098ab07180ccbb3c24122467558d73a`

### E070

`audit`

Declaration q  `sha256:8121c9b555ea756e02876b8dce958d23e2f2680d8ac1246ab8a4c523f105f17b`

### E071

`withLateInputs`

Declaration q  `sha256:b3c86b60ba9e61e6658dbd7c153e993404cf934be473321f02e66a4dec7b8847`

### E072

`Registry.create`

Declaration q  `sha256:36e5a5cd6035a118f4446a725aeb68d559fee1afee299e49f52c2f55dc5f356a`

### E073

`localEvidence`

Declaration q  `sha256:e7fd12263fd3d4b68cb50a500dd9cf101d1bbb4d736cacb18045891f86ad9dd3`

### E074

`Draft.tokens`

Declaration q  `sha256:f5dac45b77db6d4006b9a8cb2d46fec9d47b9f9c2de2d6263d877e8116c04ffa`

Recursive body q  `sha256:563a4f21cdd7dfae1ca49df043b15cc20c19d4816ec12dbdb55b93eb1bcddb41`

### E075

`Draft.pendingProof`

Declaration q  `sha256:8d1efbd2df93b21240a96a99de72e7a1626719a86b45f926f98a30b2a70f4de5`

### E076

`Draft.inspect`

Declaration q  `sha256:3e1d8d0d14bf73c2ba6bf1715663aa0e9701141cd409b9661f1716e23916d009`

### E077

`Draft.preview`

Declaration q  `sha256:df318e89634b03c90c4f6893ba2078bccbcada1f924bdb7f775103d581bc6499`

### E078

`Draft.lexical`

Declaration q  `sha256:dc75b43c2e472843957df5fdc616ff3c7d373cb96022d109bcf5140257363d59`

### E079

`Draft.syntaxError?`

Declaration q  `sha256:e9770236928464f2a0c5f466dff96274cb80d2e8373297f2970cf3181aecf648`

### E080

`Derive.elabCompact`

Declaration q  `sha256:745a91f925cb98d725f06823e5b45612d7312cfc0f0f3874945d96b99a42244e`

### E081

`Derive.rejectEnum`

Declaration q  `sha256:28c309a2d2ba54c9a892408e9fc11bcb706dd13c7a3fc86a22db58ad5e86f8e1`

### E082

`Derive.selectPlan`

Declaration q  `sha256:761f07564c97f5ff33ea40783bc4edfec5b45f4563733567052678401aa9edc5`

### E083

`Derive.Plan.terms`

Declaration q  `sha256:328574977e77902e5e798eea1d9dcfdbbf683f9df8722576dde3672cd2119fcb`

### E084

`Derive.coreStruct`

Declaration q  `sha256:1491901fef14637536ca73e82ac0037168dc76a7a4d09f609b5029190b50ace6`

### E085

`Derive.makeView`

Declaration q  `sha256:944e8f267f8302e8aad30805ff2bac49a18f1ba219fa965039ed55c75d135d19`

### E086

`Derive.register`

Declaration q  `sha256:a6b62adf0a94e7a50d4084827899bdde3756df5211d5c803fa10b178df200acc`

### E087

`Calc.calcTactic`

Declaration q  `sha256:a43677a3a31c9b8051edf19c5977200c408c5c4863e927b6ddff6c7c31f164ed`

### E088

`Calc.plan`

Declaration q  `sha256:b8ebf2b1725cb31db6cd7daefb3b77897d953aa40a18f806cda964b8457f74c8`

### E089

`Calc.checkChain`

Declaration q  `sha256:7570c8ed44dd03b12bb2040a91d571eed21fe6989b6b4edfe77c5c41e2d8d5d2`

### E090

`Calc.compose`

Declaration q  `sha256:6db852b1146d25e2f1083c9a1130bbef86ccb9f8b4d047c550bd61bf5eae08a7`

### E091

`Calc.evidence`

Declaration q  `sha256:4285dd320869acd192d83c22ffde3a9eda5d06cc59eb402b0ea40d31210ebc76`

### E092

`Calc.operator`

Declaration q  `sha256:adb9477ec8cf97265ed40fcca90ac0ab51bf40fe1d4bcf481c2228b8a382998d`

### E093

`Calc.freeze`

Declaration q  `sha256:8ba46e391f08d6804b08950cf1441c478df1dd1a031aa146eb9fcfbaa3762627`

### E094

`Calc.boolRoute`

Declaration q  `sha256:bb712e500817701baa296e595b466a1e2742a68fbe6d0c3e870d23bca3eadac1`

### E095

`Calc.choose`

Declaration q  `sha256:abd19bc963b9c8dd95697827443da09ba3d63ad6f6a45b440568c93964798cde`

### E096

`Calc.finish`

Declaration q  `sha256:15969646dcea72c3212f303666173a4325b2a90a9e2d5ed74912dd6f7c59daf3`

### E097

`expStruct`

Declaration q  `sha256:cf4514b094c7c9f3823ea2e334c7506649e236c28bd41a1c7c50cae927dbff93`

### E098

`expStructGen`

Declaration q  `sha256:bf5b04ee06f3466ad87ddf95761225ab0311940f491b7e46cc1dc6c725d550c3`

### E099

`expTrait`

Declaration q  `sha256:89b3a1ec8a5a62fded32ea6834af3e0b7ed2c277b8f196a55ed593b0c2960f05`

### E100

`expTraitSelf`

Declaration q  `sha256:9b3ed6c729bf7a9b0734927d1d9a835dc9629801e63a270055a3fc92c68dc92d`

### E101

`expImpl`

Declaration q  `sha256:78becdf436b3606695a439ee59a6005e39559f66567d9bfe8d2afeb2e1443b0d`

### E102

`expEnum`

Declaration q  `sha256:7b7c1857056cee2c38ad3020a1767c959bdee242b6d5be0e348c92f4ffe35927`

### E103

`expEnumGen`

Declaration q  `sha256:a1b3607338d3f0b362edad6bbc64715ffcc079f536d4e9956753a9eb500c288e`

### E104

`expExpr`

Declaration q  `sha256:de959a6ebd4cef3be7b7f7a6e8c4fbfd802f252b8469f54c71176785ef38e339`

Recursive body q  `sha256:d3e7dba8cc478410ddd94a2224efa379bc21ba96b4e7d268c0753361557fa505`

### E105

`expType`

Declaration q  `sha256:6d26b7c3dda3c99ac711fb89256e377e8d89c51076a7c6f14d8807b0cafc9960`

Recursive body q  `sha256:93a00cc83a40fe075271750005580a7029421b9547984dddf90010e4c3ed58fa`

### E106

`expPat`

Declaration q  `sha256:a62ff18b9f61a1ed3c537da2f7390154e8d75f9f6ee68bc1ae891c3b8d89c991`

Recursive body q  `sha256:63b7d1e957f816a4f21932392c7685c949f09e61b9b713f614fcf717d4af9174`

### E107

`expProp`

Declaration q  `sha256:d3a50b798c1f1b749189003016e71f7cf247e8a8f71d68db2d2d9dae15ae0f3e`

### E108

`expBlock`

Declaration q  `sha256:fc0e6b24705f59803ce903773751c0988d27c97d054835083c55586f6cd36c81`

Recursive body q  `sha256:2b363dd4a1140bfcf6bf568cd0467343d7e3809d00d2cc7c00491c577a735a66`

### E109

`expLetsList`

Declaration q  `sha256:d3e11f678420d719339d948c3bc8ba454a13e97832ab91a3309bf9ee88d98d0d`

Recursive body q  `sha256:fb462af98534581b413958e82c1e2bca3eca4ee651cf3e2f2c65c017216c8236`

### E110

`checkTypedOps`

Declaration q  `sha256:3cb55846f7e790f8193058ccc58780b6eb9761e75a328ad4a1431e777a513fb5`

Recursive body q  `sha256:3c0d3964e84ac1a109fba91c66102fc06fc26b1029f1a5e2f9b79216b56ccad8`

### E111

`holds`

Declaration q  `sha256:9535ca04843a137d52f4caaf3c2d419cd261da2fad277f62c8bd7b086213ab3e`

### E112

`expParams`

Declaration q  `sha256:24db2e1e833cbec88593a800e41502a5160341ef9770fa00ac9961d3aef80814`

### E113

`ordinaryTerm`

Declaration q  `sha256:b3cb9383989d0d6462863ec9edc86384520c97da97d51f4bc5a9282702a87052`

### E114

`prepare`

Declaration q  `sha256:c7ce7d9a71c7987699878ad801b4b1248c9202f0973dbf999e20a9aae5247772`

Recursive body q  `sha256:ae88a93a5b12f4ee7150c33ec565e030cd8427a57ab75977fa035a89446c0bb2`

### E115

`expressionTokens`

Declaration q  `sha256:096e7774634cc384a4fa50c10fe5731e6baa44f7b6c696cf3801715b7f81c9e1`

Recursive body q  `sha256:2df935928fa25cde08027896c4b01a84f2afd519df97827b512cbe4f17891525`

### E116

`readLevel`

Declaration q  `sha256:9dd03a2dde467b122b45b0c52fc1c7cd2b6bbd72fa402cff5a5bdbe7891ba3ef`

Recursive body q  `sha256:b77113f2eba4b2eb7cec340a88be61a986790ae7a5160946b997dfa19120d1b2`

### E117

`readLevels`

Declaration q  `sha256:c52ebdbf2a98dbf9811c7aff338601e53f68e433aaea764a8f82e43ff07e3841`

### E118

`elabSourceTerm`

Declaration q  `sha256:d6ccab120a534b39f9187d55158ca6013bd10020a10aa13b1f3258da9abed263`

### E119

`elabPath`

Declaration q  `sha256:4e6dab33d07e697e4f77fe6cbaea4359fe502988d61101a48962042a55500b1e`

### E120

`quantify`

Declaration q  `sha256:6397583eae78bda8a41e3d7147e267cb9d924018432f71a6d33399b6a9aa0b6c`

### E121

`familyTerm`

Declaration q  `sha256:c5c907e20648b44642e31a2416cc1d3a0ac0c101d0a8997adbd3e6c3f96e7965`

### E122

`logicTerm`

Declaration q  `sha256:b410cf107c5f10f864a3217795781f28b32035bc36c1ccd1ad65c761c6dfe024`

### E123

`elabGenericItem`

Declaration q  `sha256:78efbf60af418ae656e19b883274b414257fa7636f6e9bb1d36c163a8bcc89c7`

### E124

`atLevels`

Declaration q  `sha256:bb722236257c081d087174d18cdfb08a7a34105f420925da21cea1d26eabfe7d`

### E125

`positional`

Declaration q  `sha256:5e16125586dc470ffafcd641c7dbc52db3c1d56977bc66d7abe06fb5e5fd9d78`

### E126

`positionalHead`

Declaration q  `sha256:13530b4d1ac413088cac2c7c96223ab2e1a914292a18003699564c5b3b853ef8`

### E127

`matchTerm`

Declaration q  `sha256:4adf38fc5857d7f7fce37abddd39b93b92969a78ea9aa93785762dbebcf0ea57`

### E128

`project`

Declaration q  `sha256:9440449408a9c44cd41b0366edc5c897537b07a012dcbeef7f1073a59c15f4a2`

Recursive body q  `sha256:95f75ecbf56173628fb6a5d0f9feec16905b6c4fb8a9f470161e46a7bc451980`

### E129

`elaborate`

Declaration q  `sha256:4d7bce66bdeaf2a96cd5d014a0059a68c81d193e640cda697ac98101fd977f43`

### E130

`lower`

Declaration q  `sha256:09160d5381a2956ef59d5a2e84bde265e2803a9a825e488dbc052f7ab5cab608`

Recursive body q  `sha256:7d05fc63002e7cceda7fac15dea3faea6de3e5e8b64724649b096e666a9f4324`

### E131

`lowerBlock`

Declaration q  `sha256:28d54a6186635b707c985538e3005fa027de44acecd193799bdb582720883843`

Recursive body q  `sha256:f7f1b05a870d0dcf41065bf4f39ad6e369d3e6a2e470c8107d0ae0dcb5c4c642`

### E132

`lowerIf`

Declaration q  `sha256:54f6b4d97ba724115a91acc03c3a40a5354daa22e330513c0875d1aba387b27d`

### E133

`lowerLoop`

Declaration q  `sha256:a9cb5aa31dc418fb3da3b0b2a3c58ef50a351d8d8e4a9422a986a03024a890df`

### E134

`lowerArgs`

Declaration q  `sha256:a16ca21408fa6fbf5d8d42fd696eaf29b6f115d3de4d2a1d1b12ac6d20f7c3ad`

Recursive body q  `sha256:20abc2af39b1cd50a1a4f32f0cc0cd25ad142d1b7c83401718e03bdd7616895e`

### E135

`lowerRecord`

Declaration q  `sha256:c43fada783fbd38ba28c233a4a5973929b8964bf50881677fd77d518b4402deb`

### E136

`writtenCall`

Declaration q  `sha256:ea66fe438d27f9e4abd6d988d35539dc15097997742fb015621a4b00e7f46379`

### E137

`strictOperation`

Declaration q  `sha256:894eb220579f8cd46e6f67871fce763c596852eea3ba8a8750e1de5d0bd5e46d`

### E138

`withCallee`

Declaration q  `sha256:b34dd4bb3c8b3ad2f3b072ed0c4a793b820b4b92c861a614931581cb09c58b4b`

### E139

`advance`

Declaration q  `sha256:3ec81c180de7f95f344a7b8eef3026d0a1670a712e2c5b443c0a84948ac31e7a`

Recursive body q  `sha256:235bf9f070bb6b8ecfa59d8eac44e0371689fb9a6704e8cec6957ec229ecc9e6`

### E140

`elabProcTerm`

Declaration q  `sha256:7677f952c44bfdf53b6677422ed4d8105f99d0a8750064632dcacb82754dee2a`

### E141

`elabLambdaResult`

Declaration q  `sha256:158f9f18bcabe46dacfb41efca29ea98eec286d70b50358e70b90dc45a8085ca`

### E142

`recordFields`

Declaration q  `sha256:0340c5c73274bbb521f095b5cd597829b9dcd54c29a9fb9e7798fc8c56b166b3`

Recursive body q  `sha256:617a81628c1886f0948d7cea107e0a0592dd482d7c35220ab445e80dd4b63334`

### E143

`FieldInit.resolve`

Declaration q  `sha256:362bc18fada4931e20f9e5e98309bc322aab233684bef0e49edf39341ef962c7`

### E144

`ResolvedRecord.plan`

Declaration q  `sha256:15fe4b76daf3c2c7789f3dd62cf1b4f7abc89f91a06024f6f80182e94bae58c7`

### E145

`CtorView.select`

Declaration q  `sha256:5257f5e6f063b593141d0e1014f8c70b2be39d18f82f01e31879e060e569a69d`

### E146

`patternTree`

Declaration q  `sha256:42ca7129e009e7b3c280ad691da4a4969fca79d9d2e412ccca87bb1ac622d75b`

Recursive body q  `sha256:fe5961d5e83c467322af37dd75627ad45a0e5ca5432fc7ea6ec46160b69dae3b`

### E147

`Pattern.binder`

Declaration q  `sha256:b8afe77ec8ec36910d7cec4b5f99a71c467f716186593bc93b58ccdc5f2f469c`

### E148

`Pattern.wrap`

Declaration q  `sha256:f4ae9fba4f9578f383ceb53bc87c61f33a3120c1b157a8aa59d1d056c4ef714f`

### E149

`arrayBound`

Declaration q  `sha256:2cc6eb47fc6e38b2b01df12fcab50e72e67edb50030c49f6224fb24378b6c246`

### E150

`writeIndex`

Declaration q  `sha256:73b1fb960c16e1901a4e43778eb82350d0a8a171a25d719acf7b0aca43dc1a4c`

### E151

`admitPattern`

Declaration q  `sha256:cbb2a25d2a76cfd3e941bd4b15571f51c5699dfbeb87b6df3c6874342fd74872`

### E152

`Boundary.admit`

Declaration q  `sha256:1ecb4cda16f0828860a510e5d0f34e157ae064b1002316a9ce8a16e21d60a1e1`

### E153

`Boundary.outcome`

Declaration q  `sha256:59ee50669e4fb44f150c2f144d5061f68cf0b466ab51968eed13cd1380709315`

### E154

`Boundary.sealEffect`

Declaration q  `sha256:233bed234c59afdefeac1ec4a8f1ba7690112ae13fa4a12090e3a65c438955db`

### E155

`Boundary.succeed`

Declaration q  `sha256:054ae62a8a0db24b768d03c473c906ebf67e0b0266ed8b8bb424477a9aeb2452`

### E156

`Boundary.failWith`

Declaration q  `sha256:b6ccd09b2c3763153f3f5dfeff403701c865b70d45118a331f0a5c39bc7d53df`

### E157

`Boundary.join`

Declaration q  `sha256:9fd7b9825f67da41d65f6bbde2a9f6729b990a522f8cd8261e898acebc98da91`

### E158

`Boundary.admission`

Declaration q  `sha256:5d08effb11d31ac599465dadaab4650fd179943b060fed9662782e274d5d2dfc`

### E159

`Boundary.propagate`

Declaration q  `sha256:c01aea955df180cc5378238b2a59392b0b095355a8fc3692893228157f4df9c8`

### E160

`checkRank`

Declaration q  `sha256:755457845ff1704c736031688b78c90229a6ab156ea1953bd142e1549e447375`

### E161

`loopMachine`

Declaration q  `sha256:431fb6e58e267e7f9dedf43fc6369c935bbe3dd64d53e3f76aecd1ae7c50e103`

### E162

`Eff.runFrom`

Declaration q  `sha256:74279b4de2208b68048307b858068ffcf1b73202996547059768371c0f249f93`

### E163

`Eff.resume`

Declaration q  `sha256:01f81cd7568379f291d20bcbf820f6de1a1178773ff852e3fc64e6f8ddac556e`

### E164

`Eff.bind`

Declaration q  `sha256:9add65cfa73856f69b98bd6cf55afa4d3f96077e68f4396a3d82315e780bcd92`

### E165

`Eff.perform`

Declaration q  `sha256:6e80c030ae305f93d9b845bfe298061eee9b2b99d698ff2c67a9c8fa8cc544a9`

### E166

`Eff.ret`

Declaration q  `sha256:c263dc7eda9d4ef78a6940ed3fbabb4d93493464a0d37d3bcf210115465c3b30`

### E167

`Eff.iterate`

Declaration q  `sha256:5f093d420adeb20b187a987a0918bcc6bfbcd98e5f8941fedbff428a1d35061a`

### E168

`Eff.forValues`

Declaration q  `sha256:41e12f05ac55882dfc8b75f9c6fe68ea551ba58c8bec7afe33ec326a90c79f36`

### E169

`invariantProof`

Declaration q  `sha256:b508f9df3d00fb381527b745cd21ec1db53cd27ae9caf6c159337c41269e2edf`

### E170

`Eff.ReturnPost`

Declaration q  `sha256:382c955e6a4b57dd3701ca6b507feb6049947202d9104db3f89f3c3b66c2a2fc`

### E171

`validateCaptures`

Declaration q  `sha256:26939351fbd2c47569900816570551b380243dcf796dbaac5aa5e5dc82ab058a`

Recursive body q  `sha256:b5a26b2fdcf83e3edf0bdef83f8da8907b7206b445b3742b0549b8964aa7b0e6`

### E172

`preflight`

Declaration q  `sha256:9a3e8b98b86dc51f5b818d95b1c26cdaec24603b68cc507003ed1004eb349b82`

### E173

`raiseTo`

Declaration q  `sha256:b549e0b092b61a57ce14f65d9176ffb4d3d3d12cf0349f3aabae68f006188c6c`

### E174

`strictChild`

Declaration q  `sha256:dcc4739b643276acd1c679c13233fa01b8cf1e8af469ccf87d3b43677d710f39`

### E175

`Boundary.done`

Declaration q  `sha256:f458adae0293838122c685be4134b645fbff5447f359e2667a6cfa63caf07bf6`

### E176

`traceMatch`

Declaration q  `sha256:40af2897e5754bbfaae37ca90c07e078b5072cd1c12a6bfe23f75654e2498ea4`

### E177

`checkSlots`

Declaration q  `sha256:16e3f5e6a25d914f8caac551f10e7de02e0320b3c1b1c7223b22c37d2ada5831`

### E178

`genericExpr`

Declaration q  `sha256:9204c0e7b441cfe41b33ad50137edb06488c645c3cd87556982f0f3861e1cefc`

### E179

`openLambda`

Declaration q  `sha256:cd404d6599b82c8db2fdef2a5834d2208b09c1b6392c35e2895c8869d901248e`

### E180

`Eff.Runs`

Declaration q  `sha256:1c0157da28bdb176376dc72a90d5f6824dfd9324d4b93dd996fac731bb51095d`

### E181

`inferStatement`

Declaration q  `sha256:5a42f63d329e7bb0febf8e4878e3de3fc414b2f7e2ab47eae4fc1f844220d063`

### E182

`readAnnotation`

Declaration q  `sha256:eff1c0bf6c837c779aee2bec838a72da2e721dfe28a93dafdda8bf610b1f8e61`

### E183

`checkSnapshot`

Declaration q  `sha256:d98300a1dcf3944b57a4aa9dadad6af02ae9c6633d54359c9d7fe615fd5e808f`

Recursive body q  `sha256:4787918a11f363a06188309e311d454a63de31b5cbed321f1e8ed18dee37d973`

### E184

`control`

Declaration q  `sha256:c60aa154be6d681a1195a77389259a5d921e62ed5f32efe17f660bf7c57c2242`

### E185

`lowerMatch`

Declaration q  `sha256:7b8db0c9f1c225fa3bdd23abaa3d5ac62d1e1afffdb57ef2ccc770f3ef90547f`

### E186

`ranked`

Declaration q  `sha256:730f77ac8ecd9bea6f248f409cb17bc825ea8e6c10ea80eff3d375c6f32ebd59`

### E187

`forValues`

Declaration q  `sha256:e3db397c3b721be95e80f3e2ce2586e71608daed7aa0ea4fb8f11996be5b4b78`

### E188

`Eff.liftPure`

Declaration q  `sha256:97e4416fd8bfddf6ad712b79ad276a3c229c8df0dde68008a7ac8162793cf806`

### E189

`Eff.inCalls`

Declaration q  `sha256:83f68e2128e7f80e274ab3be944f5c8325d81b7d12d36e74ed2378c1ba930d90`

### E190

`Eff.raiseState`

Declaration q  `sha256:679e6645d28d365a9632535c4f7169a9825f63f99124a862fce169711d4df383`

### E191

`Eff.never`

Declaration q  `sha256:0356df6f0abffec901fc210bfc72b2cc4419dbbe348431d39493c4b5597fba97`

### E192

`Eff.mapEffect`

Declaration q  `sha256:c6d963ed117383043ab4e494822dcee560b92b711dce0542bef52841fd38529b`

### E193

`pureEffect`

Declaration q  `sha256:785b95b86f8e255c0b0dc88f86b1d1e926b11e0ae0ecf4a7889a9ede03ca76dd`

### E194

`expandArithmetic`

Declaration q  `sha256:b546f3200b208fbd0e5989263b662a42b057e6d32b31ee01f658ac36b0a48304`

### E195

`schemaFor`

Declaration q  `sha256:0312c6e8ea6d69b37543693933660eed205d3f37693bb12c1e8d27b89241b64d`

### E196

`matchFields`

Declaration q  `sha256:fddebf2018d599ddca313f4b0a799e7701617e7d8f0c29133e1134f33dae7d16`

### E197

`Schema.assemble`

Declaration q  `sha256:98b67866d820a4e918c2a94f6c5b1230022aa590b38324307292ebd1be348008`

### E198

`CtorView.read`

Declaration q  `sha256:5be4f277bb7ef45d8a90429359a70dba090c79df8812973e66902121c6fa60b5`

### E199

`generalizeFacts`

Declaration q  `sha256:d25574a4fde3070d9647171f9c33172dd8827ba044de61327d792ca931462f7c`

### E200

`Elimination.eliminate`

Declaration q  `sha256:9b5c4023fdd8fa4ad4c333fc463399567ea2a7bb9257c9ee85ed59f6747f6046`

### E201

`Elimination.supplied`

Declaration q  `sha256:a4e4264b3a9218d1d7ea83c1357e87d89aec8f0202092d659a75e61ebc0f66c8`

### E202

`Elimination.arms`

Declaration q  `sha256:15f172bbd5f637a44790bfbdd35d8dc6641b3aff3818d7df5acb48996f09a2b5`

### E203

`Journal.recover`

Declaration q  `sha256:f1181c87ea2dc3128d3b0b65dc6dd6f29ab826c05f1ec310ecd1be88f1347e61`

### E204

`Journal.reconnect`

Declaration q  `sha256:062fbbb8192e467059693461f2dc1adeed7acf113b354e1e431076e73ad4b3f0`

### E205

`Journal.decode`

Declaration q  `sha256:4836681541c236d85307b12c62e7e59b1a6476588f2440cf3d929e9156526e2a`
