# Static semantics

[简体中文](STATIC.zh-CN.md) · [RSD 0.4.1 reference](README.md)

## Reading a rule

The tables give the required outcome of each case. The gate names the check that decides the case. Admission requires that gate and no refusal reasons. A refusal requires the indicated gate and every listed reason. Additional diagnostics may accompany a refusal.

An admission applies to the stated check. For example, a case may confirm that an invalid alternative was excluded or that an unfinished draft retained its obligations. Pending evidence or a need for input does not admit the requested delivery.

Use the suite and case identifier together. `V041` covers the current language. `BASE-A` and the four `AUTHOR` suites track earlier requirements and their compatibility checks. Read their forms in the stated version. The syntax chapter gives the forms available in this edition.

Core contract references in the headings use the following edition.

`sha256:a4e726d795bee33cd3e366f36734752041f5ad0d542346e26fedf861668548b0`

## Topics

* [Specifications, ordinary definitions and authority · C18.0, C18.1](#s001)
* [Selection and actual products · C18.2](#s004)
* [Scope and late arguments · C18.3, C18.4](#s006)
* [Judgments and required occurrences · C18.5](#s008)
* [Evidence for the requested guarantee · C18.6](#s009)
* [Dependency closure and evidence flow · C18.7, C18.8](#s011)
* [Record formation and evaluation order · C19.1](#s013)
* [Control flow within records · C19.2](#s016)
* [Values, evidence and layout · C19.3](#s019)
* [Changes of source and language version · C19.4, C19.5](#s021)
* [Coverage and limits of a case result · C19.6, C19.7](#s023)
* [Declaring a specification](#s025)
* [Subjects and witnesses](#s030)
* [Implementations and compatibility](#s035)
* [Execution claims and packages](#s041)
* [Process specifications and obligations](#s045)
* [Record shorthand and constructor names](#s052)
* [Comparing authoring costs](#s055)
* [Package identity and delivery](#s056)
* [Instantiating a function specification](#s062)
* [Admitting effects in expressions](#s066)
* [Recovering a procedure result](#s073)
* [Relative constructor patterns](#s078)
* [Function inference and contracts](#s081)
* [Process interfaces and routing](#s088)
* [Deriving instances](#s092)
* [Compatibility and forwarding](#s094)
* [Checking a match](#s096)
* [Calculational proofs](#s101)
* [Indexed data and branch evidence](#s104)
* [Parsing, correspondence and inference](#s107)
* [Totality, execution and conversion · C3.1](#s111)
* [Theorems and proof irrelevance · C3.2](#s113)
* [Relevance and erasure · C3.3](#s115)
* [Checks, evidence and local state](#s116)
* [Behavioral equality and machine states](#s122)
* [Classification and representatives · C5.1, C5.2](#s125)
* [One decision per production request · C5.3, C5.4, C5.5, C5.6](#s126)
* [Relations across translations · C5.7, C5.8, C5.9](#s127)
* [Composition and effects during translation · C5.10, C5.11](#s128)
* [Execution refinement and bounded observation](#s130)
* [Judgment and evidence identity · C12.1, C12.2](#s132)
* [Program, proof and production identity · C12.3](#s133)
* [Checked reuse across contexts · C12.4, C12.5, C12.6](#s134)
* [Negative results and coverage](#s135)
* [Order in concurrent evaluation](#s137)
* [Handlers and observations · C8.1, C8.2](#s138)
* [Interference and safety · C8.3, C8.4](#s139)
* [Reusing a composition rule · C8.5](#s140)
* [Suspension, recovery and resource state](#s141)
* [Binding, propositions and drafts](#s145)

## Specifications, ordinary definitions and authority · C18.0, C18.1

### S001

A plain function may infer its interface within the specified inference fragment. An implementation citing a blueprint must inherit that interface without local overrides. A procedure specification must state its effects. A named satisfaction requirement belongs in a specification.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S01` | `kernel` | Admit |
| `V041` | `V041-S02` | `elaborate` | Refuse with `BlueprintHeaderOverride` |
| `V041` | `V041-S04` | `elaborate` | Refuse with `ExplicitEffectRequired` |
| `V041` | `V041-S05` | `elaborate` | Refuse with `SatisfiesOutsideSpec` |

### S002

An implementation uses the blueprint's parameter slots, ordinary result and exception protocol. In particular an already specified optional result permits optional propagation without guessing a new return type.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S03`, `V041-S06`, `V041-S07` | `kernel` | Admit |

### S003

Reconstruct the program from its source and type-check it. Select an actual implementation and instantiate its targets before checking evidence. A closed core may coexist with an unused pending goal. Delivery requires the requested guarantees as well.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C01` | `DeliveryClosed` | Admit |
| `V041` | `V041-C02` | `SourceCorresponding` | Refuse with `SourceCorresponding` |
| `V041` | `V041-C25` | `CoreTyped` | Admit |
| `V041` | `V041-C47` | `RealizesBindings` | Admit |

## Selection and actual products · C18.2

### S004

Freeze the selection before building. A separate immutable request then binds that selection to the actual artifact, image and entry. Distinct products require separate bindings. Do not select retrospectively according to proof success.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C03`, `V041-C05`, `V041-C07`, `V041-M17`, `V041-M18` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `V041` | `V041-C04`, `V041-C06`, `V041-M16` | `RealizesBindings` | Admit |

### S005

An optimization producing a changed artifact requires a fresh binding. Check the correspondence between each adjacent pair of actual objects even when their local checks all pass.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C30` | `RealizesBindings` | Admit |
| `V041` | `V041-M23` | `RealizesBindings` | Refuse with `RealizesBindings` |

## Scope and late arguments · C18.3, C18.4

### S006

Each clause may use only its allowed prefix of the parameter list. Weakening that prefix and instantiating it must agree in either order. A later condition cannot discharge an earlier input.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C08` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `V041` | `V041-C09` | `BlueprintInstantiated` | Admit |

### S007

The subject of a claim is the complete function. A late input belongs to the specification scope. Neither its domain nor its value may capture a particular call slot, including through aliases or implicit arguments. A closed family can describe varying calls. Check the stage of each supplied value.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C31` | `TargetInstantiated` | Refuse with `NeedsInput` |
| `V041` | `V041-C10` | `TargetInstantiated` | Refuse with `ForbiddenCapture` |
| `V041` | `V041-C11` | `DeliveryClosed` | Admit |
| `V041` | `V041-C12` | `elaborate` | Refuse with `given_captures_call_slot` |
| `V041` | `V041-C13` | `TargetInstantiated` | Refuse with `EffectAdmissionOutsideProc` |

## Judgments and required occurrences · C18.5

### S008

Recompute the judgment and inspect the actual evidence. The same checked proof may serve two occurrences of that judgment. Preserve both positions in the request and verify the bytes of any stored proof before reuse.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C14` | `DeliveryClosed` | Admit |
| `V041` | `V041-C15` | `DeliveryClosed` | Refuse with `DeliveryClosed` |
| `V041` | `V041-C16` | `EvidenceChecked` | Refuse with `immutable` |

## Evidence for the requested guarantee · C18.6

### S009

A witness must yield the exact requested proposition or data through a checked projection. Bind it to the actual image and every required execution, including all allowed stopping outcomes. A projection cannot hide an unresolved dependency.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C17` | `TargetView` | Admit |
| `V041` | `V041-C18`, `V041-C19`, `V041-C20`, `V041-C21` | `TargetView` | Refuse with `TargetViewMismatch` |
| `V041` | `V041-C24` | `TargetView` | Refuse with `Pending` |

### S010

A complete delivery includes every requested member and all joint goals. Checking just the source or every separate member does not establish coverage of the whole.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C32`, `V041-M22` | `DeliveryClosed` | Refuse with `Pending` |
| `V041` | `V041-M21` | `DeliveryClosed` | Refuse with `DeliveryClosed` |

## Dependency closure and evidence flow · C18.7, C18.8

### S011

Check the full dependency graph of the supplied evidence. A proof may come from a completed external dependency. A goal still under construction cannot supply itself directly or through another pending goal.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C22`, `V041-C26` | `EvidenceClosed` | Refuse with `Pending` |
| `V041` | `V041-C23` | `DeliveryClosed` | Admit |

### S012

Filling proof slots may change proof terms while preserving the selected computation. Prevent unresolved evidence, including a dictionary obtained from a target, from choosing the current computation. A later build may explicitly consume closed data.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C27` | `EvidenceNoninterference` | Admit |
| `V041` | `V041-C28`, `V041-M19` | `EvidenceNoninterference` | Refuse with `EvidenceBackflow` |
| `V041` | `V041-C29`, `V041-M20` | `DeliveryClosed` | Admit |

## Record formation and evaluation order · C19.1

### S013

Resolve the structure head before any field. Evaluate each initializer exactly once in source order, passing the current local state forward. Keep each saved value. Only assembly permutes those values into constructor order. Require a printer or a stored plan to preserve evaluation order.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S09`, `V041-S10`, `V041-S11`, `V041-C36`, `V041-S25`, `V041-M12` | `kernel` | Admit |
| `V041` | `V041-S37` | `SourceCorresponding` | Refuse with `InitializerOrder` |
| `V041` | `V041-C33`, `V041-M10` | `RecordEvaluationPlan` | Refuse with `InitializerOrder` |
| `V041` | `V041-C34` | `RecordEvaluationPlan` | Admit |

### S014

Check that each declared field is supplied exactly once. This form accepts independent runtime fields, including an explicit runtime dictionary. Both restrictions on field dependency and runtime availability apply when a case tests both.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S28` | `elaborate` | Refuse with `DuplicateField` |
| `V041` | `V041-S29` | `elaborate` | Refuse with `MissingField` |
| `V041` | `V041-S30` | `elaborate` | Refuse with `DependentRecordField` |
| `V041` | `V041-S31` | `elaborate` | Refuse with `NonRuntimeField` |
| `V041` | `V041-S32` | `kernel` | Admit |
| `V041` | `V041-M14` | `elaborate` | Refuse with `DependentRecordField` + `NonRuntimeField` |

### S015

Use field types for ordinary checking. They cannot determine an unknown pattern family, authorize a mutable capture, justify dependent transport or supply missing control-flow rules. If conversion is undecided, request more input without changing the evaluation plan.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S08` | `elaborate` | Refuse with `FamilyRequired` |
| `V041` | `V041-S12` | `elaborate` | Refuse with `MutableCapture` |
| `V041` | `V041-S26` | `elaborate` | Refuse with `UnsupportedEffectContext` |
| `V041` | `V041-S27`, `V041-C46` | `elaborate` | Refuse with `ConversionUnknown` |
| `V041` | `V041-S36` | `elaborate` | Refuse with `DependentMatchTransport` |

## Control flow within records · C19.2

### S016

A field may store an effect description without running it. Admitting a request requires an enclosing procedure and compatible effects. A jump stops later evaluation. The static signature still accounts for operations in unreachable fields. Propagation requires a known return protocol.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S13`, `V041-S15`, `V041-S23` | `kernel` | Admit |
| `V041` | `V041-S14` | `elaborate` | Refuse with `EffectAdmissionOutsideProc` |
| `V041` | `V041-S22` | `elaborate` | Refuse with `EffectSignatureRequired` |
| `V041` | `V041-S24` | `elaborate` | Refuse with `ReturnProtocolRequired` |
| `V041` | `V041-M11` | `SourceCorresponding` | Admit |

### S017

A completed record constrains the normal result only if its head and all preceding initializers can finish normally. An early return contributes its actual payload. Failure alone supplies no success type. An unreachable suffix can require a result annotation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S18`, `V041-S19`, `V041-C37`, `V041-M13` | `kernel` | Admit |
| `V041` | `V041-S20` | `elaborate` | Refuse with `ExplicitResultForDeadTail` |
| `V041` | `V041-S21`, `V041-C39` | `elaborate` | Refuse with `ExplicitResultRequired` |
| `V041` | `V041-C38` | `PR1` | Refuse with `SeqNormal` |

### S018

An early exit must account for resources obtained by the evaluated prefix. A checked exit frame must own or discharge them even if the final record is never assembled.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S16`, `V041-C35` | `DeliveryClosed` | Refuse with `Pending` |
| `V041` | `V041-S17` | `DeliveryClosed` | Admit |

## Values, evidence and layout · C19.3

### S019

Resolve a shorthand field to a lexical value, respecting its stage. A goal label supplies no local value. A pure snapshot may hold a procedure description but may not execute an operation of its enclosing procedure.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S33`, `V041-C40` | `elaborate` | Refuse with `EffectAdmissionOutsideProc` |
| `V041` | `V041-S34` | `kernel` | Admit |
| `V041` | `V041-S35`, `V041-C41` | `elaborate` | Refuse with `UnknownIdentifier` |

### S020

Keep layout and serialization tied to the declared schema. Changing initializer order alone must leave the selected layout unchanged.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S38`, `V041-C42` | `LayoutBinding` | Admit |

## Changes of source and language version · C19.4, C19.5

### S021

Recheck source correspondence for changed bytes, instantiate requirements again for a changed interface, and bind a new core or product when the implementation changes. Adding a wrapper, changing late arguments or selecting another view can require new checks even when the visible name is unchanged.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-C43` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `V041` | `V041-C44` | `SourceCorresponding` | Refuse with `SourceCorresponding` |
| `V041` | `V041-C45` | `TargetInstantiated` | Refuse with `TargetInstantiated` |

### S022

Determine the source version before parsing. Retain the original rules for earlier programs. Require explicit compatibility evidence or a paired comparison to relate versions. A parse failure cannot select a different version.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-S39` | `A4` | Refuse with `RecordEvaluationPlanRequired` |
| `V041` | `V041-S40` | `CompatibilityView` | Admit |
| `V041` | `V041-M08` | `ProfileSelection` | Refuse with `UnknownSourceProfile` |
| `V041` | `V041-M15` | `Projection` | Admit |

## Coverage and limits of a case result · C19.6, C19.7

### S023

Identify each case by its suite and original record. Check the exact source bytes and count each original once. Equal local identifiers or equal suite sizes do not establish record identity.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-M01` | `OriginInventory` | Refuse with `MissingOrigin` |
| `V041` | `V041-M02` | `OriginInventory` | Refuse with `DuplicateOrigin` |
| `V041` | `V041-M06` | `EmbeddedSources` | Admit |
| `V041` | `V041-M07` | `EmbeddedSources` | Refuse with `DesignBytesMismatch` |

### S024

Keep the version, measured population and evidence for each result. Design adoption, earlier reviews and prior measurements do not establish a new run. Acceptance requires actual positive admissions as well as the specified refusals.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `V041` | `V041-M03` | `Attribution` | Refuse with `ReviewScope` |
| `V041` | `V041-M04` | `Attribution` | Refuse with `HistoricalStatus` |
| `V041` | `V041-M05` | `Attribution` | Refuse with `MeasurementScope` |
| `V041` | `V041-M09` | `Adoption` | Admit |
| `V041` | `V041-M24` | `Acceptance` | Refuse with `PositiveRequired` |

## Declaring a specification

### S025

Only an explicit specification creates a blueprint. The keyword is contextual. A well-formed requirement may be impossible to prove. Its declaration creates neither a callable value nor an axiom. A procedure specification needs a result and explicit effects even if the contract is empty.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P01`, `BS-P02`, `BS-P16`, `BS-P24`, `BD01`, `BD04` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N01` | `elaborate` | Refuse with `UnknownDeclarationForm` |
| `AUTHOR-4-r1` | `BS-N03`, `BS-N15`, `BS-N16`, `BS-N17` | `parse` | Refuse with `ParseError` |
| `AUTHOR-4-r1` | `BS-N04` | `elaborate` | Refuse with `ExplicitEffectRequired` |
| `AUTHOR-4-r1` | `BS-N11`, `BS-N12` | `elaborate` | Refuse with `BlueprintNotCallable` |
| `AUTHOR-4-r1` | `BS-N13` | `elaborate` | Refuse with `UnknownImplementation` |
| `AUTHOR-4-r1` | `BS-N36` | `elaborate` | Refuse with `BlueprintValidated` |
| `AUTHOR-4-r1` | `AX16` | `BuildSelectionRequest` | Refuse with `MissingMemberImplementation` |

### S026

Give each specification input an explicit type. Preserve the universe parameters, constraints in their declared position, binder attributes and dictionary choices. Delimit a block-shaped type syntactically. Check clauses without specializing a rigid universe or adding inferred computation inputs.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P03`, `BS-P04`, `BS-P05`, `BS-P15` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N02`, `BD02` | `elaborate` | Refuse with `ExplicitParameterTypeRequired` |
| `AUTHOR-4-r1` | `BS-N05` | `elaborate` | Refuse with `ConstraintScope` |
| `AUTHOR-4-r1` | `BS-N06`, `BS-N07`, `BD03` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BS-N19` | `parse` | Refuse with `ParseError` |

### S027

Retain a separate proof position for each precondition, including repeated anonymous ones. A named proof becomes available to later clauses. Anonymous proofs add no user identifier. Keep assumption links when renaming or extending the context. A proposed tactic is only a recipe for future calls.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P06`, `BS-P07`, `BS-P08`, `BS-P09`, `BS-P10` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N08`, `BS-N09`, `BS-N10`, `BS-N39`, `BW-N07`, `BD06`, `AX10` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BW-N19` | `elaborate` | Refuse with `ElaborationFailed` |
| `AUTHOR-4-r1` | `BD07` | `BlueprintInstantiated` | Admit |

### S028

Preserve the distinction between returning an effect description as data and declaring a procedure. Retain the declared exception protocol even when the final types coincide. A procedure postcondition ranges over its full outcome, including errors. Nested outcomes keep their layers.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P11`, `BS-P12`, `BS-P13`, `BS-P14` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N18` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BW-P11` | `TargetInstantiated` | Admit |
| `AUTHOR-4-r1` | `BW-N10`, `BW-N11` | `CallInterface` | Refuse with `CallInterface` |

### S029

Resolve existing declarations rigidly. Reject duplicate exported names, shadowing of an input by the subject, and duplicate goal labels. Keep separate positions for equal goals. Satisfaction clauses follow the other contracts and cannot export their binders to sibling clauses.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P17`, `BS-P25` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N14` | `elaborate` | Refuse with `DuplicateDeclaration` |
| `AUTHOR-4-r1` | `BS-N20`, `BS-N33` | `parse` | Refuse with `ParseError` |
| `AUTHOR-4-r1` | `BS-N31` | `elaborate` | Refuse with `NameShadowing` |
| `AUTHOR-4-r1` | `BS-N32` | `elaborate` | Refuse with `DuplicateGoalLabel` |
| `AUTHOR-4-r1` | `BS-N37` | `elaborate` | Refuse with `GoalFormation` |
| `AUTHOR-4-r1` | `BD08` | `TargetInstantiated` | Admit |

## Subjects and witnesses

### S030

Declare a claim's subject explicitly and use its complete interface. Every application still requires its own domain proofs. Ordinary postconditions do not inherit that subject. Any run, image or trace referenced by a goal must be bound.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P18`, `BD05` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N21` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BS-N22`, `BS-N23`, `BS-N38`, `BD20` | `elaborate` | Refuse with `GoalFormation` |
| `AUTHOR-4-r1` | `BD09`, `AX03` | `TargetInstantiated` | Refuse with `ForbiddenCapture` |

### S031

A claim can require a proposition or data in a type. Convert a Boolean test explicitly to a proposition. A witness must inhabit the instantiated target, including its computational fields. The postcondition proof command is reserved for postconditions.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P19`, `BS-P22` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N24`, `BD10` | `elaborate` | Refuse with `ExpectedSort` |
| `AUTHOR-4-r1` | `BS-N34`, `BD32` | `elaborate` | Refuse with `ProveRequiresPost` |
| `AUTHOR-4-r1` | `BD11`, `AX08` | `EvidenceChecked` | Admit |
| `AUTHOR-4-r1` | `BD31` | `DeliveryClosed` | Admit |

### S032

Bind named and typed late inputs in order. Each domain may depend on earlier inputs of this list. It cannot depend on a call's value, type or proof argument. Pass a closed family explicitly when the model varies with an input.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P20`, `BS-P21` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BS-N25`, `BS-N26`, `BS-N27`, `BD15` | `elaborate` | Refuse with `given_captures_call_slot` |
| `AUTHOR-4-r1` | `BS-N28`, `BD14` | `elaborate` | Refuse with `GivenScope` |
| `AUTHOR-4-r1` | `BS-N29`, `BS-N30` | `parse` | Refuse with `ParseError` |
| `AUTHOR-4-r1` | `BD13`, `BD16`, `AX09` | `DeliveryClosed` | Admit |

### S033

Provide each required value once at its exact role. Neither search nor an implicit quantifier supplies a missing late argument. Reject rebinding, cyclic justification and substitutions based only on equal types. A proof budget cannot change the frozen values.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-N35`, `BD17`, `AX17` | `TargetInstantiated` | Refuse with `NeedsInput` |
| `AUTHOR-4-r1` | `BS-N40` | `TargetView` | Refuse with `TargetViewMismatch` |
| `AUTHOR-4-r1` | `BD18` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `AUTHOR-4-r1` | `BD19`, `AX02` | `EvidenceClosed` | Refuse with `Pending` |
| `AUTHOR-4-r1` | `BD40`, `AX11` | `TargetInstantiated` | Refuse with `GivenAlreadyBound` |

### S034

Check indirect dependencies through projections, aliases and dictionaries. Evidence generated for a target cannot flow back into the computation that determined the target.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD12`, `AX01` | `EvidenceNoninterference` | Refuse with `EvidenceBackflow` |

## Implementations and compatibility

### S035

A specification describes obligations. Call a concrete definition or implementation. Each implementation has its own core and instantiated targets, even when several use one specification. A well-formed specification can still have an outstanding proof.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P23` | `BlueprintValidated` | Admit |
| `AUTHOR-4-r1` | `BW-P01` | `DeliveryClosed` | Admit |
| `AUTHOR-4-r1` | `BW-P02`, `BW-P12` | `TargetInstantiated` | Admit |
| `AUTHOR-4-r1` | `BW-P03` | `BuildSelectionRequest` | Admit |
| `AUTHOR-4-r1` | `BW-N01` | `elaborate` | Refuse with `BlueprintNotCallable` |
| `AUTHOR-4-r1` | `BD33` | `BlueprintInstantiated` | Admit |

### S036

Validate the mapping of every candidate before resolving ambiguity. If there is a choice, select explicitly and freeze the request. A change of proof policy or a failed proof cannot replace the selected program.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P04`, `BW-P09` | `RealizesBindings` | Admit |
| `AUTHOR-4-r1` | `BW-N03` | `BuildSelectionRequest` | Refuse with `AmbiguousMemberImplementation` |
| `AUTHOR-4-r1` | `BW-N04` | `DeliveryClosed` | Refuse with `Pending` |
| `AUTHOR-4-r1` | `BW-N05` | `BuildSelectionRequest` | Refuse with `InvalidMemberMapping` |

### S037

Check the postcondition on the actual implementation, including a forwarding wrapper. A wrapper has its own core. Proofs about its callee require a checked connection to the wrapper. Keep all outstanding postconditions.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P05` | `TargetInstantiated` | Admit |
| `AUTHOR-4-r1` | `BW-N02` | `EvidenceChecked` | Refuse with `EvidenceMismatch` |
| `AUTHOR-4-r1` | `BW-N09`, `AX14` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `AUTHOR-4-r1` | `BW-N16` | `DeliveryClosed` | Refuse with `Pending` |

### S038

An additional precondition adds its own evidence slot. Preserve the evidence needed by the body. A label may change through a checked map that preserves the slot, its context and its binding. Do not capture an unrelated name.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P06` | `CallInterface` | Admit |
| `AUTHOR-4-r1` | `BW-P07` | `SlotMap` | Admit |
| `AUTHOR-4-r1` | `BW-N06` | `elaborate` | Refuse with `MissingDomainEvidence` |
| `AUTHOR-4-r1` | `BW-N08` | `SlotMap` | Refuse with `SlotMap` |
| `AUTHOR-4-r1` | `BW-N15` | `elaborate` | Refuse with `ElaborationFailed` |
| `AUTHOR-4-r1` | `AX06` | `TargetInstantiated` | Refuse with `TargetInstantiated` |

### S039

Track source correspondence separately from the canonical structure. Whitespace can preserve that structure. Check the precise objects, evidence bytes and configuration before reusing a result. A mutable name supplies no such guarantee.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P08` | `RealizesBindings` | Admit |
| `AUTHOR-4-r1` | `BW-P10` | `EvidenceChecked` | Admit |
| `AUTHOR-4-r1` | `BW-N12` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `AUTHOR-4-r1` | `BW-N13` | `Configuration` | Refuse with `ConfigurationMismatch` |
| `AUTHOR-4-r1` | `BW-N14` | `EvidenceChecked` | Refuse with `EvidenceMismatch` |
| `AUTHOR-4-r1` | `BD39` | `SourceCorresponding` | Refuse with `SourceCorresponding` |
| `AUTHOR-4-r1` | `AX07` | `SourceCorresponding` | Admit |

### S040

Use the declared source version and field order. A changed layout must be checked again. A consumer may use a complete earlier object through a checked compatibility view that preserves the original interpretation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-N17` | `LayoutBinding` | Refuse with `LayoutBinding` |
| `AUTHOR-4-r1` | `BW-N18` | `elaborate` | Refuse with `UnknownDeclarationForm` |
| `AUTHOR-4-r1` | `AX13` | `CompatibilityView` | Admit |

## Execution claims and packages

### S041

Distinguish source safety, a relation to an earlier image, and an execution guarantee for the selected image. The execution target binds its starting conditions, all runs and their results. A cleanup claim must cover every actual return trace.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD21`, `BD23` | `TargetView` | Admit |
| `AUTHOR-4-r1` | `BD22`, `BD26`, `BD28`, `AX04` | `TargetView` | Refuse with `TargetViewMismatch` |
| `AUTHOR-4-r1` | `BD24` | `EvidenceChecked` | Admit |

### S042

Bind the requested entry to the selected implementation, its source and its compilation chain. Preserve the initial domain, observations and all required execution claims when presenting a partial result.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD25`, `BD27`, `BD29`, `AX05` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `AUTHOR-4-r1` | `BD30` | `DeliveryClosed` | Refuse with `DeliveryClosed` |

### S043

List the selected members of a finite package in order. Validate each, preserving dependencies on shared static constants. This interface admits neither general parameterization of common arguments nor capture of runtime handles or authority. Check joint requirements as well as individual ones.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD34`, `BD36` | `SpecPackage` | Admit |
| `AUTHOR-4-r1` | `BD35` | `SpecPackage` | Refuse with `InvalidMemberMapping` |
| `AUTHOR-4-r1` | `BD37` | `SpecPackage` | Refuse with `ForbiddenCapture` |
| `AUTHOR-4-r1` | `BD38`, `AX12` | `SpecPackage` | Refuse with `UnsupportedCommonArgs` |
| `AUTHOR-4-r1` | `AX18` | `DeliveryClosed` | Refuse with `Pending` |

### S044

Measure the whole authoring task when reporting its cost. A shorter use site alone cannot establish a saving across the task.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `AX15` | `Attribution` | Refuse with `MeasurementScope` |

## Process specifications and obligations

### S045

An error exit records the actual state after the failure. Preserve the unaffected frame and account for consumed permissions on that path.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P07` | `DeliveryClosed` | Admit |
| `AUTHOR-3-r1` | `PB-N10` | `TargetView` | Refuse with `TargetViewMismatch` |

### S046

A claim about an execution must cover the requested model and stopping behavior. Check the actual core, image and authority. Keep inherited requirements visible in a source result, including any for which evidence is still missing.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P08` | `TargetView` | Admit |
| `AUTHOR-3-r1` | `PB-P09` | `SourceChecked` | Admit |
| `AUTHOR-3-r1` | `PB-N05`, `PB-N08` | `RealizesBindings` | Refuse with `RealizesBindings` |
| `AUTHOR-3-r1` | `PB-N06`, `PB-N07` | `TargetView` | Refuse with `TargetViewMismatch` |
| `AUTHOR-3-r1` | `PB-N18` | `DeliveryClosed` | Refuse with `DeliveryClosed` |

### S047

Preserve the declared mode and effect signature. A pure function may return an effect value. A process has its own bind operation, universe constraints and error protocol. In both modes check the protocol for `?` without collapsing nested result layers.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N11` | `EvidenceChecked` | Refuse with `ProofRejected` |
| `AUTHOR-3-r1` | `PB-P03` | `ReturnMode` | Admit |
| `AUTHOR-3-r1` | `PB-P04`, `PB-P05` | `kernel` | Admit |
| `AUTHOR-3-r1` | `PB-N01`, `AX02` | `elaborate` | Refuse with `BlueprintCategoryMismatch` |
| `AUTHOR-3-r1` | `PB-N12` | `elaborate` | Refuse with `EffectSignatureRequired` |
| `AUTHOR-3-r1` | `PB-N13` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-3-r1` | `AX03` | `DeliveryClosed` | Admit |

### S048

A process can diverge through an infinite sequence of total steps. Require a finite description and a total step. Check safety, properties at return, progress and response separately. A loop ranking alone does not prove a response.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N15` | `DeliveryClosed` | Refuse with `Pending` |
| `AUTHOR-3-r1` | `PB-P10`, `PB-P11` | `kernel` | Admit |
| `AUTHOR-3-r1` | `PB-N14` | `elaborate` | Refuse with `ElaborationFailed` |

### S049

Instantiate only the declared slots at the selected universe levels. Preserve external constants and generate a fresh control flow and targets for each actual body. A common specification cannot identify two implementations.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N17` | `EvidenceChecked` | Refuse with `ProofRejected` |
| `AUTHOR-3-r1` | `PB-P01` | `DeliveryClosed` | Admit |
| `AUTHOR-3-r1` | `PB-P06` | `SourceCorresponding` | Admit |
| `AUTHOR-3-r1` | `PB-N09`, `AX10` | `SourceCorresponding` | Refuse with `RealizesBindings` |

### S050

Respect clause order and anonymous preconditions when applying or passing a function. For dependent elimination, transport the actual indexed values even on a known success branch.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P02` | `DeliveryClosed` | Admit |
| `AUTHOR-3-r1` | `PB-P12` | `kernel` | Admit |
| `AUTHOR-3-r1` | `PB-N16` | `elaborate` | Refuse with `DependentMatchTransport` |

### S051

Use a declared specification with a complete interface. A short implementation header cannot infer missing clauses from a body, turn a value into a specification or override an existing interface.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N02`, `PB-N03` | `elaborate` | Refuse with `UnknownBlueprint` |
| `AUTHOR-3-r1` | `PB-N04` | `parse` | Refuse with `ParseError` |
| `AUTHOR-3-r1` | `PK25` | `elaborate` | Refuse with `BlueprintHeaderOverride` |

## Record shorthand and constructor names

### S052

In a typed record, a single named field can stand for the field with a same-named value expression. Resolve the value in scope, keep initializer order and check completeness and uniqueness. A fully expanded spelling has its own source correspondence.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `RF01`, `RF02` | `kernel` | Admit |
| `AUTHOR-3-r1` | `RF03` | `elaborate` | Refuse with `UnknownIdentifier` |
| `AUTHOR-3-r1` | `RF04` | `elaborate` | Refuse with `DuplicateField` |
| `AUTHOR-3-r1` | `RF05` | `elaborate` | Refuse with `MissingField` |
| `AUTHOR-3-r1` | `RF06` | `elaborate` | Refuse with `record_needs_type` |
| `AUTHOR-3-r1` | `RF13` | `parse` | Refuse with `ParseError` |
| `AUTHOR-3-r1` | `RF14` | `SourceCorresponding` | Admit |

### S053

Check shorthand with the same evaluation plan as an explicit initializer. Read the current mutable version and the actual earlier fields. Recheck dependent evidence, dictionary choices, stage and capture permissions. An effectful initializer needs a supported evaluation plan.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `RF07`, `RF08`, `RF10`, `AX09` | `kernel` | Admit |
| `AUTHOR-3-r1` | `RF09` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-3-r1` | `RF11` | `elaborate` | Refuse with `StageMismatch` |
| `AUTHOR-3-r1` | `RF12` | `elaborate` | Refuse with `MutableCapture` |
| `AUTHOR-3-r1` | `AX07` | `elaborate` | Refuse with `RecordEvaluationPlanRequired` |

### S054

Use a full constructor path in an expression. A known expected type, partial application or inconclusive conversion does not authorize a relative constructor name. Pattern syntax and method suffixes keep their own rules.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `EC01`, `EC02`, `EC04`, `EC05` | `parse` | Refuse with `ParseError` |
| `AUTHOR-3-r1` | `EC03` | `kernel` | Admit |
| `AUTHOR-3-r1` | `AX12` | `elaborate` | Refuse with `ConversionUnknown` |

## Comparing authoring costs

### S055

Compare like tasks under reported budgets. Include the first specification and all work moved out of the body. Separate cold runs from reuse. Counts of goals or tests, plans and documentation checks cannot establish a measured saving.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `ME01`, `ME05` | `MeasurementScope` | Admit |
| `AUTHOR-3-r1` | `ME02` | `MeasurementScope` | Refuse with `InvalidMetric` |
| `AUTHOR-3-r1` | `ME03` | `Comparison` | Refuse with `NotComparable` |
| `AUTHOR-3-r1` | `ME04` | `Comparison` | Admit |
| `AUTHOR-3-r1` | `AX11` | `MeasurementScope` | Refuse with `Unmeasured` |

## Package identity and delivery

### S056

Use a nonempty descriptor with distinct member identifiers. Bind a member by its role in the exact package, retaining binders and universe mapping. An alias must preserve this identity. If one implementation serves two roles, check both.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK04`, `PK10`, `PK12` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK14` | `MemberBinding` | Refuse with `NeedsInputMemberBinding` |
| `AUTHOR-3-r1` | `PK15` | `MemberBinding` | Refuse with `MemberBindingMismatch` |
| `AUTHOR-3-r1` | `PK16`, `PK18` | `PackageIdentity` | Refuse with `PackageIdentityMismatch` |
| `AUTHOR-3-r1` | `PK17` | `Descriptor` | Refuse with `DuplicateMemberId` |

### S057

A subset delivery states which members it covers. Completion of a package requires all members, all of their required proofs and every joint claim. Keep protocol and execution requirements even if all source definitions check.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK05` | `DeliverMembers` | Admit |
| `AUTHOR-3-r1` | `PK06` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK13` | `Selection` | Refuse with `MissingMemberImplementation` |
| `AUTHOR-3-r1` | `PK27`, `PK33`, `PK22`, `PK32`, `AX05` | `DeliveryClosed` | Refuse with `Pending` |

### S058

Resolve competing candidates by an explicit choice before checking the selected body. Enumeration order, invalid competitors and the time or outcome of a proof cannot decide the choice.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK07` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK08`, `AX04` | `DeliveryClosed` | Refuse with `Pending` |
| `AUTHOR-3-r1` | `PK26`, `PK31` | `Selection` | Refuse with `AmbiguousMemberImplementation` |

### S059

Check each function or process through its declaration rules. Existing helpers and dependencies remain ordinary definitions. An unimplemented member cannot be called or assumed to break a dependency cycle.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK11`, `PK01` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK20` | `elaborate` | Refuse with `BlueprintNotCallable` |
| `AUTHOR-3-r1` | `PK21` | `DeliveryClosed` | Refuse with `Pending` |

### S060

Fix shared static inputs before any member body. Do not infer them from an implementation, imports or a failed computation. Preserve each member’s actual layout and instance. Bind runtime authority and execution context separately.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK19` | `StaticBinding` | Refuse with `UnsupportedOpenPackageDependency` |
| `AUTHOR-3-r1` | `PK24` | `StaticBinding` | Refuse with `StageMismatch` |
| `AUTHOR-3-r1` | `PK30` | `StaticBinding` | Refuse with `StageBudgetExhausted` |
| `AUTHOR-3-r1` | `PK02`, `PK03`, `PK23`, `AX06` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK28` | `Binding` | Refuse with `NeedsInput` |
| `AUTHOR-3-r1` | `AX08` | `LayoutBinding` | Refuse with `LayoutBinding` |

### S061

A package may consume an earlier specification through a supported view. Preserve its original version and meaning at each use.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK09`, `AX01` | `PackageComplete` | Admit |
| `AUTHOR-3-r1` | `PK29` | `Compatibility` | Refuse with `UnsupportedBlueprintCompatibility` |

## Instantiating a function specification

### S062

Require a validated specification with complete stages, universe parameters, constraints and clauses. A checked schema view must supply this information explicitly. Publishing a specification introduces neither a callable nor a theorem. A pure result can be an effect description.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P01`, `IB-P02`, `IB-P07`, `IB-P09` | `DeliveryClosed` | Admit |
| `AUTHOR-2-r1` | `IB-N01`, `IB-N02` | `elaborate` | Refuse with `InterfaceBlueprintRequired` |
| `AUTHOR-2-r1` | `IB-N03` | `BlueprintValidated` | Refuse with `IncompleteBlueprint` |
| `AUTHOR-2-r1` | `IB-N04` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-2-r1` | `IB-N05` | `elaborate` | Refuse with `UnsupportedProcedureBlueprint` |
| `AUTHOR-2-r1` | `IB-N11` | `Import` | Refuse with `ForbiddenEnvironmentExtension` |
| `AUTHOR-2-r1` | `IB-N12` | `BlueprintValidated` | Refuse with `UnvalidatedBlueprint` |
| `AUTHOR-2-r1` | `IB-N16` | `BlueprintValidated` | Refuse with `UnsupportedSchemaView` |
| `AUTHOR-2-r1` | `IB-N17` | `BlueprintValidated` | Refuse with `BlueprintFormationPending` |

### S063

Give repeated preconditions separate slots. Each predicate sees only the preceding clauses available in its scope. The input interface must be independent of the future implementation. Formation requires a well-typed predicate, even when a precondition is unsatisfiable or a postcondition remains unproved.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P03`, `IB-P05` | `BlueprintInstantiated` | Admit |
| `AUTHOR-2-r1` | `IB-P04`, `IB-P10` | `DeliveryClosed` | Admit |
| `AUTHOR-2-r1` | `IB-N09` | `BlueprintValidated` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `IB-N19` | `BlueprintValidated` | Refuse with `SubjectDependentCallInterface` |

### S064

Create fresh local bindings. Substitute the actual subject only at the declared instance and positions. Keep constants resolved at formation, including any earlier function mentioned by the predicate. Recheck the postcondition on the new definition.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P06`, `IB-P08` | `BlueprintInstantiated` | Admit |
| `AUTHOR-2-r1` | `IB-P11` | `DeliveryClosed` | Admit |
| `AUTHOR-2-r1` | `IB-N07` | `BlueprintValidated` | Refuse with `InvalidSubjectSubstitution` |
| `AUTHOR-2-r1` | `IB-N08` | `TargetInstantiated` | Refuse with `PostTargetMismatch` |
| `AUTHOR-2-r1` | `IB-N10` | `Instantiation` | Refuse with `InvalidInstantiationMap` |
| `AUTHOR-2-r1` | `IB-N20` | `BlueprintValidated` | Refuse with `UnsupportedSubjectUniverseUse` |

### S065

Resolve a unique specification and inherit its names and complete header without shadowing. Check structural recursion on the actual definition. The single-declaration path does not support a mutually recursive group.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P12` | `BlueprintInstantiated` | Admit |
| `AUTHOR-2-r1` | `IB-N06` | `BlueprintInstantiated` | Refuse with `UnsupportedMutualBlueprintGroup` |
| `AUTHOR-2-r1` | `IB-N13` | `elaborate` | Refuse with `NameShadowing` |
| `AUTHOR-2-r1` | `IB-N14` | `elaborate` | Refuse with `BlueprintHeaderOverride` |
| `AUTHOR-2-r1` | `IB-N15` | `BlueprintValidated` | Refuse with `BlueprintIdentityMismatch` |
| `AUTHOR-2-r1` | `IB-N18` | `Import` | Refuse with `AmbiguousBlueprintRef` |

## Admitting effects in expressions

### S066

The parenthesized `(<- e)` consumes one outer effect layer of the known operand interface. Count inner admissions separately. Keep propagation as a separate operation and respect the selected syntax version.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE01`, `EE05`, `EE06` | `kernel` | Admit |
| `AUTHOR-2-r1` | `EE02`, `EE03` | `parse` | Refuse with `ParseError` |
| `AUTHOR-2-r1` | `EE04` | `parse` | Refuse with `UnknownAdmission` |
| `AUTHOR-2-r1` | `EE20` | `elaborate` | Refuse with `ExpectedEff` |
| `AUTHOR-2-r1` | `EE34` | `elaborate` | Refuse with `OperandInterfaceRequired` |

### S067

Evaluate and save the entire callee before its arguments. Preserve the order of intermediate instantiations and written computational arguments, including those in `using`. Later expressions see the updated mutable state.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE07`, `EE08`, `EE09`, `EE10`, `NX10` | `kernel` | Admit |

### S068

Keep effects on the selected branch or short-circuit path. Evaluate a match discriminant once and a loop guard at each test. For a simple indexed assignment evaluate the right side before the dynamic index. For a read save the container first.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE11`, `EE12`, `EE13`, `EE14`, `EE15`, `EE16`, `EE42` | `kernel` | Admit |

### S069

Honor transfers of control from the operand before continuing. A generated continuation preserves the source return and loop targets. Propagate errors or absence at the nearest compatible boundary, with the actual state and surviving resources. Respect the order of `?` and `<-`.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE17`, `EE18`, `EE19`, `EE21`, `EE24`, `EE41` | `kernel` | Admit |
| `AUTHOR-2-r1` | `EE35` | `ObligationRetained` | Admit |
| `AUTHOR-2-r1` | `EE39` | `elaborate` | Refuse with `ReturnProtocolMismatch` |

### S070

Direct admission requires a process expression context. A pure function, user lambda, type or specification cannot inherit this permission. Building a separate process description starts a new control boundary. A closure may use an immutable snapshot subject to the capture rules.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE22`, `EE23`, `EE27`, `NX05` | `elaborate` | Refuse with `EffectAdmissionOutsideProc` |
| `AUTHOR-2-r1` | `EE25` | `elaborate` | Refuse with `MutableCapture` |
| `AUTHOR-2-r1` | `EE26`, `EE29` | `kernel` | Admit |
| `AUTHOR-2-r1` | `EE28` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `NX11` | `elaborate` | Refuse with `NoEnclosingLoop` |
| `AUTHOR-2-r1` | `NX12` | `BothVariants` | Admit |

### S071

Fix effect requirements from all source branches, even unreachable ones. Require a supported context, a suitable state universe and an unambiguous effect route. Lifting a pure computation can preserve divergence. Keep preconditions as obligations.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE30`, `EE32` | `elaborate` | Refuse with `EffectSignatureRequired` |
| `AUTHOR-2-r1` | `EE31` | `elaborate` | Refuse with `ConversionUnknown` |
| `AUTHOR-2-r1` | `EE33` | `kernel` | Admit |
| `AUTHOR-2-r1` | `EE37` | `elaborate` | Refuse with `StateUniverseExceeded` |
| `AUTHOR-2-r1` | `EE38` | `elaborate` | Refuse with `UnsupportedEffectContext` |
| `AUTHOR-2-r1` | `EE40` | `ObligationRetained` | Admit |

### S072

Result indices may retain fixed inputs. They cannot depend on a local response, a temporary index or evidence introduced too late. A local dependent use must supply the required link within its continuation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE36`, `NX13` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-2-r1` | `PR16`, `PR21` | `elaborate` | Refuse with `EscapingProcResult` |
| `AUTHOR-2-r1` | `PR17`, `NX14` | `kernel` | Admit |

## Recovering a procedure result

### S073

Use actual input bindings and source exits to determine one success type and a common effect signature. Include early returns and reachable tail values. A closing brace after a return adds no unit result. A failure alone supplies no success type. Do not prune branches using proofs or optimization.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR01`, `PR02`, `PR07` | `kernel` | Admit |
| `AUTHOR-2-r1` | `PR03` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-2-r1` | `PR04`, `PR05` | `elaborate` | Refuse with `ProcResultTypeRequired` |
| `AUTHOR-2-r1` | `PR22` | `SourcePorts` | Admit |

### S074

Require an explicit result for a dead tail, even when control transfers inside a binding or operand. Identify recursive dependencies by actual references and require their interfaces before inferring bodies.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR06`, `PR23`, `PR24` | `elaborate` | Refuse with `ExplicitResultForDeadTail` |
| `AUTHOR-2-r1` | `PR08` | `elaborate` | Refuse with `RecursiveInterfaceRequired` |

### S075

Establish a return protocol before using `?`. A declared `throws` needs an error type and can fix the protocol before the success type is known. Keep nested effects, ordinary result payloads and inner return boundaries distinct.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR09` | `parse` | Refuse with `ParseError` |
| `AUTHOR-2-r1` | `PR10`, `NX06` | `elaborate` | Refuse with `ReturnProtocolRequired` |
| `AUTHOR-2-r1` | `PR11`, `PR12`, `PR13`, `PR14`, `PR15` | `kernel` | Admit |
| `AUTHOR-2-r1` | `NX07` | `ObligationRetained` | Admit |

### S076

Freeze the computational interface before proof search. A postcondition cannot narrow the result type or its universe. Retain all unresolved call preconditions. Inconclusive conversion cannot select an alternative interpretation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR18` | `ObligationRetained` | Admit |
| `AUTHOR-2-r1` | `PR19`, `NX09` | `elaborate` | Refuse with `PostInterfaceMismatch` |
| `AUTHOR-2-r1` | `PR20`, `NX15` | `elaborate` | Refuse with `ConversionUnknown` |
| `AUTHOR-2-r1` | `NX03` | `SameComputation` | Admit |

### S077

A short postcondition has the same subject and clause scope as its full form. For a throwing procedure it binds the whole outcome. A procedure return condition applies at return and implies no liveness property.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `UP01`, `UP02`, `UP03`, `UP05` | `PostInterface` | Admit |
| `AUTHOR-2-r1` | `UP04` | `elaborate` | Refuse with `PostInterfaceMismatch` |
| `AUTHOR-2-r1` | `UP06` | `elaborate` | Refuse with `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `UP07` | `parse` | Refuse with `ReturnPostRequiresProcedure` |
| `AUTHOR-2-r1` | `UP08` | `ReturnOnly` | Admit |

## Relative constructor patterns

### S078

Resolve a dotted pattern within the known family of the discriminant or nested field. Use only supported alias conversions. Require the family and the named constructor to exist. An unqualified bare name remains a binder. Explicit patterns remain available.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `RC01`, `RC05`, `RC06`, `NX04` | `kernel` | Admit |
| `AUTHOR-2-r1` | `RC02` | `StableResolution` | Admit |
| `AUTHOR-2-r1` | `RC03`, `NX08` | `elaborate` | Refuse with `FamilyRequired` |
| `AUTHOR-2-r1` | `RC04` | `elaborate` | Refuse with `UnknownConstructorInFamily` |
| `AUTHOR-2-r1` | `RC07` | `elaborate` | Refuse with `NestedFamilyRequired` |
| `AUTHOR-2-r1` | `RC10`, `RC12` | `BothVariants` | Admit |

### S079

Unpack the actual implicit fields in constructor order, including the stored dictionary. Check new binders for shadowing. Dependent matches still require transport. A branch proof cannot determine the ordinary result type.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `RC08`, `RC09`, `RC13` | `kernel` | Admit |
| `AUTHOR-2-r1` | `RC11`, `RC14` | `elaborate` | Refuse with `DependentMatchTransport` |
| `AUTHOR-2-r1` | `RC15` | `elaborate` | Refuse with `NameShadowing` |

### S080

Check the declared language version without retrying a different version. Concise forms retain all delivery requirements for the core, postconditions and actual entry.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `NX01`, `NX02` | `Profile` | Admit |
| `AUTHOR-2-r1` | `NX16` | `DeliveryClosed` | Refuse with `DeliveryClosed` |

## Function inference and contracts

### S081

Infer ordinary function types by unification, requiring a common branch type and rejecting infinite types. Generalize eligible variables deterministically at the function boundary. Retain free parameters and monomorphic local bindings. Keep data universes distinct from proof domains.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF01`, `IF02`, `IF21`, `IF22`, `IF23`, `IF24` | `CallInterface` | Admit |
| `AUTHOR-1-r2` | `IF03`, `IF14` | `kernel` | Admit |
| `AUTHOR-1-r2` | `IF04` | `elaborate` | Refuse with `OccursCheck` |
| `AUTHOR-1-r2` | `IF15` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-1-r2` | `IF25` | `DataUniverse` | Admit |

### S082

Supply explicit input for higher-rank or dependent interfaces outside the inference fragment, recursive uses and parameters whose modifiers require a type. Resolve computational arguments and dictionaries without relying on proof identity or an independent postcondition. Preserve stages at higher order.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF05`, `IF08` | `elaborate` | Refuse with `TypeOrInstanceRequired` |
| `AUTHOR-1-r2` | `IF06`, `IF07`, `IF11`, `IF12`, `IF13`, `IF26` | `elaborate` | Refuse with `NeedsInput` |
| `AUTHOR-1-r2` | `IF16` | `elaborate` | Refuse with `RecursiveInterfaceRequired` |
| `AUTHOR-1-r2` | `IF17` | `elaborate` | Refuse with `CallInterfaceMismatch` |
| `AUTHOR-1-r2` | `IF18` | `elaborate` | Refuse with `UnknownType` |
| `AUTHOR-1-r2` | `IF19` | `elaborate` | Refuse with `ExplicitParameterTypeRequired` |
| `AUTHOR-1-r2` | `IF20` | `elaborate` | Refuse with `ProofDependentResult` |

### S083

A known data result does not supply missing domain evidence. Keep the obligation until the required evidence checks. An inline postcondition must be valid over the entire inferred interface, including its universe parameters.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF09` | `elaborate` | Refuse with `RequiredEvidence` |
| `AUTHOR-1-r2` | `IF10`, `IF29` | `kernel` | Admit |
| `AUTHOR-1-r2` | `IF27` | `BothVariants` | Admit |
| `AUTHOR-1-r2` | `IF28` | `elaborate` | Refuse with `PostInterfaceMismatch` |

### S084

Allocate a distinct slot to each clause, preserving its position and prefix scope. Anonymous evidence remains available without a generated user name. Named assumptions include their transitive dependencies. No clause may assume itself or a later clause.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT01`, `CT03`, `CT09` | `PostReplay` | Admit |
| `AUTHOR-1-r2` | `CT02`, `CT25`, `CT28` | `BothVariants` | Admit |
| `AUTHOR-1-r2` | `CT04`, `CT05` | `elaborate` | Refuse with `InvalidAssumptionReference` |
| `AUTHOR-1-r2` | `CT17` | `PostTarget` | Refuse with `PostTargetMismatch` |
| `AUTHOR-1-r2` | `CT24` | `kernel` | Admit |
| `AUTHOR-1-r2` | `CT26` | `elaborate` | Refuse with `NeedsInput` |
| `AUTHOR-1-r2` | `CT27` | `Adapter` | Admit |

### S085

A checked body can leave a pending postcondition. Do not justify it circularly, substitute a different computation or weaken the required domain. An explicitly empty domain establishes no usable input. Execution and termination require independent evidence.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT06` | `Proof` | Refuse with `ProofRejected` |
| `AUTHOR-1-r2` | `CT07` | `DeliveryClosed` | Refuse with `Pending` |
| `AUTHOR-1-r2` | `CT08` | `PostReplay` | Admit |
| `AUTHOR-1-r2` | `CT16` | `ReturnOnly` | Admit |
| `AUTHOR-1-r2` | `CT18` | `ExecutionBridge` | Refuse with `TargetViewMismatch` |
| `AUTHOR-1-r2` | `CT19` | `BothVariants` | Admit |
| `AUTHOR-1-r2` | `CT20` | `elaborate` | Refuse with `NeedsInput` |

### S086

To package a function with its contract, check the postcondition proof for that function and preserve the full staged interface. Only the designated projection gives this record a call operation. Evaluate the callee once.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT10` | `ContractedFn` | Admit |
| `AUTHOR-1-r2` | `CT11` | `elaborate` | Refuse with `MissingHasPost` |
| `AUTHOR-1-r2` | `CT12` | `elaborate` | Refuse with `CallInterfaceMismatch` |
| `AUTHOR-1-r2` | `CT21` | `kernel` | Admit |
| `AUTHOR-1-r2` | `CT22` | `elaborate` | Refuse with `NotCallable` |
| `AUTHOR-1-r2` | `CT23` | `Snapshot` | Admit |

### S087

Derive a checked decision on a decidable domain with evidence for each outcome. Failure of a one-way verifier does not prove negation or authorize an implicit switch to dynamic checking.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT13` | `Decider` | Admit |
| `AUTHOR-1-r2` | `CT14` | `Decider` | Refuse with `ElaborationFailed` |
| `AUTHOR-1-r2` | `CT15` | `elaborate` | Refuse with `NeedsInput` |

## Process interfaces and routing

### S088

Count bound actions when determining the process signature. Constructing or returning an effect description need not run it. Keep the actual capability per call. Different effect signatures require explicit lifts to a common signature. A process with only internal steps can still diverge.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P01`, `E-P02`, `E-P03`, `E-P04`, `E-P05`, `E-P06`, `E-P10` | `kernel` | Admit |
| `AUTHOR-1-r2` | `E-N01`, `E-N02` | `elaborate` | Refuse with `EffectSignatureRequired` |
| `AUTHOR-1-r2` | `E-N03`, `E-N16` | `elaborate` | Refuse with `NeedsInput` |

### S089

Distinguish normal payloads from errors even if their types coincide. Check `fail` against the declared error type and the postcondition against the entire outcome. Combined binding consumes an effect and then one result layer. Check propagation at its own return boundary.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P07`, `E-P08`, `E-P09`, `E-P11`, `E-P12`, `E-P13`, `X04`, `X05` | `kernel` | Admit |
| `AUTHOR-1-r2` | `E-N04` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-1-r2` | `E-N05`, `E-N06` | `elaborate` | Refuse with `ReturnProtocolMismatch` |
| `AUTHOR-1-r2` | `E-N07` | `elaborate` | Refuse with `ErrorTypeMismatch` |
| `AUTHOR-1-r2` | `E-N12` | `elaborate` | Refuse with `FailOutsideThrows` |
| `AUTHOR-1-r2` | `E-N13` | `elaborate` | Refuse with `PostInterfaceMismatch` |
| `AUTHOR-1-r2` | `E-N14`, `E-N15` | `elaborate` | Refuse with `ExpectedEff` |

### S090

Keep the canonical pure lift fixed. For other lifts require the selected route, its port labels and its evidence. Equal request types do not merge ports. Failure to prove a chosen route cannot select another.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P14`, `E-P15` | `kernel` | Admit |
| `AUTHOR-1-r2` | `E-N11` | `Routing` | Refuse with `ElaborationFailed` |
| `AUTHOR-1-r2` | `E-N17` | `elaborate` | Refuse with `ExplicitLiftRequired` |
| `AUTHOR-1-r2` | `E-N18` | `elaborate` | Refuse with `MissingDomainEvidence` |

### S091

Check representability at the actual state universe and preserve compile-time arguments. Error postconditions use the state left by the operation, including any loss of authority.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-N08` | `MachineProfile` | Refuse with `StateUniverseExceeded` |
| `AUTHOR-1-r2` | `E-N09` | `elaborate` | Refuse with `StageContractMismatch` |
| `AUTHOR-1-r2` | `E-N10` | `ErrorPost` | Refuse with `ElaborationFailed` |

## Deriving instances

### S092

Select one supported generator explicitly or by fixed policy. Check its declared inputs and conflicts with existing instances. Preserve the algorithm on failure. A valid data declaration need not wait for an unused instance, but the instance requires its own evidence before use.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `D-P01`, `D-P04` | `Derive` | Admit |
| `AUTHOR-1-r2` | `D-N02` | `Derive` | Refuse with `DeriveRecipeAmbiguous` |
| `AUTHOR-1-r2` | `D-N05` | `Derive` | Refuse with `AlgorithmMismatch` |
| `AUTHOR-1-r2` | `D-N06`, `D-N15` | `Derive` | Refuse with `OutsideProfile` |
| `AUTHOR-1-r2` | `D-N07` | `Derive` | Refuse with `InstanceConflict` |
| `AUTHOR-1-r2` | `D-N08` | `Derive` | Refuse with `StageMismatch` |
| `AUTHOR-1-r2` | `X06` | `CoreTyped` | Admit |

### S093

Bind the exact format, schema, layout, field instances and algorithm. Recheck the mapping after a field change. An explicit mapping may preserve the wire order. A new format needs a new identity. Round trips alone do not establish the required encoding or field order.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `D-P02`, `D-P03`, `D-P05`, `D-P06` | `Derive` | Admit |
| `AUTHOR-1-r2` | `D-N01` | `Derive` | Refuse with `CodecFormatRequired` |
| `AUTHOR-1-r2` | `D-N03`, `D-N14` | `Derive` | Refuse with `LayoutBinding` |
| `AUTHOR-1-r2` | `D-N04`, `D-N13` | `Derive` | Refuse with `DeriveTargetMismatch` |
| `AUTHOR-1-r2` | `D-N09`, `D-N11`, `X09` | `Derive` | Refuse with `AlgorithmMismatch` |
| `AUTHOR-1-r2` | `D-N10` | `Derive` | Refuse with `SchemaMismatch` |
| `AUTHOR-1-r2` | `D-N12` | `Derive` | Refuse with `FieldInstanceMismatch` |

## Compatibility and forwarding

### S094

Fix the source edition and computation independently of proof budget. Map public evidence labels to exact slots. Preserve source correspondence, actual entry and unresolved goals throughout delivery.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `X01` | `Profile` | Admit |
| `AUTHOR-1-r2` | `X02` | `SlotMap` | Refuse with `SlotMapRequired` |
| `AUTHOR-1-r2` | `X03` | `Skeleton` | Admit |
| `AUTHOR-1-r2` | `X07` | `DeliveryClosed` | Refuse with `DeliveryClosed` |
| `AUTHOR-1-r2` | `X08` | `SourceCorresponding` | Refuse with `ImplementationCorresponding` |
| `AUTHOR-1-r2` | `X10` | `DeliveryClosed` | Refuse with `Pending` |
| `AUTHOR-1-r2` | `X11` | `SlotMap` | Admit |

### S095

A compatibility wrapper must supply its own source and checked forwarding relation, preserving argument order, dictionaries, preconditions, effects and target predicates. A matching type or an existing postcondition proof is insufficient.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `X12` | `Forward` | Admit |
| `AUTHOR-1-r2` | `X13` | `Forward` | Refuse with `Forward` |
| `AUTHOR-1-r2` | `X14` | `DeliveryClosed` | Refuse with `MissingForward` |
| `AUTHOR-1-r2` | `X15` | `Forward` | Refuse with `CallInterface` |

## Checking a match

### S096

Choose constructors of the actual discriminant family. Distinguish family parameters from implicit constructor slots. Do not mix instantiation modes, shadow existing names or repeat an arm. An effect description has its own family.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT01`, `MT04` | `kernel` | Admit |
| `AUTHOR-1-r2` | `MT02` | `elaborate` | Refuse with `MixedPatternInstantiation` |
| `AUTHOR-1-r2` | `MT03` | `elaborate` | Refuse with `UnknownImplicitSlot` |
| `AUTHOR-1-r2` | `MT05` | `elaborate` | Refuse with `NameShadowing` |
| `AUTHOR-1-r2` | `MT09` | `elaborate` | Refuse with `UnknownConstructorInFamily` |
| `AUTHOR-1-r2` | `MT21` | `elaborate` | Refuse with `DuplicateMatchArm` |

### S097

Evaluate the discriminant once, respecting the return boundary of each expression. Check branches in the resulting state. Earlier equalities and consumed capabilities cannot stand for the new state or for current authority.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT06`, `MT07`, `MT08` | `kernel` | Admit |
| `AUTHOR-1-r2` | `MT10` | `elaborate` | Refuse with `TypeMismatch` |
| `AUTHOR-1-r2` | `MT17` | `Elimination` | Refuse with `ConsumedCapability` |

### S098

Retain dependencies used by the result, guards, facts and control flow. Supply an explicit motive when synthesis cannot express the joint indices. Transport the required values, prove excluded cases impossible and construct the full elimination term.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT11`, `MT26` | `elaborate` | Refuse with `DependentTransportRequired` |
| `AUTHOR-1-r2` | `MT12`, `MT14`, `MT15` | `kernel` | Admit |
| `AUTHOR-1-r2` | `MT13`, `MT16` | `elaborate` | Refuse with `NeedsExplicitMotive` |
| `AUTHOR-1-r2` | `MT27` | `elaborate` | Refuse with `UnprovedUnreachable` |
| `AUTHOR-1-r2` | `MT28` | `Elimination` | Refuse with `IncompleteElimination` |

### S099

Retry proof search only at the fixed goal with its selected dictionaries. Recheck termination on actual recursive arguments and source correspondence after changes of value or control flow.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT18` | `Retry` | Admit |
| `AUTHOR-1-r2` | `MT19` | `elaborate` | Refuse with `Termination` |
| `AUTHOR-1-r2` | `MT20` | `SourceCorresponding` | Refuse with `ImplementationCorresponding` |

### S100

A transport may remain explicit. To reduce a loop of equality proofs by proof irrelevance, first check definitional equality of the endpoints and the conversion steps used by the eliminator. Arbitrary propositional equality is insufficient.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT22`, `MT25` | `Elimination` | Admit |
| `AUTHOR-1-r2` | `MT23` | `Elimination` | Refuse with `UnsupportedConversionProfile` |
| `AUTHOR-1-r2` | `MT24` | `Elimination` | Refuse with `DependentTransportRequired` |

## Calculational proofs

### S101

Begin `calc` with a parenthesized term and at least one step. Parse each relation, endpoint and proof with explicit delimiters. Elaborate each endpoint once before proof production and share it with the next step. Check all side conditions.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A266`, `A267`, `A268`, `A272` | `Calc` | Admit |

### S102

Compose steps from the left using the selected relation instances. For a Boolean comparison form its proposition and apply only the specified reflection rule. Check congruence or preservation of the actual relation and the final conversion or bridge to the required goal.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A269`, `A270`, `A271`, `A273`, `A274` | `Calc` | Admit |

### S103

A complete expansion records the source, frozen choices, branches and obligations. Replay against the same source. Track unresolved proof dependencies separately so that an incomplete attachment cannot certify a theorem or invalidate an independent checked body.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A275` | `Post` | Admit |
| `BASE-A` | `A289` | `FullPrint` | Admit |

## Indexed data and branch evidence

### S104

Preserve constructor roles, visibility, hidden types and universe levels. Cover nested patterns at the actual indices, including open ones. Account for branch exits and prove any exclusion or structural decrease across indices.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A258`, `A259`, `A260`, `A261`, `A262`, `A263`, `A265`, `A276` | `kernel` | Admit |

### S105

Evaluate once and bind a precise snapshot. Replace only occurrences with the same resolved structure and bindings. Abstract the necessary dependent facts in context order, then supply their real proofs. Preserve equality direction, projections, guarded dependencies and pending goals.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A277` | `FullPrint` | Admit |
| `BASE-A` | `A278`, `A279`, `A282`, `A283` | `Elimination` | Admit |
| `BASE-A` | `A280`, `A281` | `kernel` | Admit |

### S106

Check the result family and the entire indexed eliminator, including transports, coverage and every exit payload. Keep branch facts local. Matching on a view requires coverage of the view and a checked connection to the original object for any facts or recursive descent used.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A284`, `A285`, `A287`, `A288` | `kernel` | Admit |
| `BASE-A` | `A286` | `PostReplay` | Admit |

## Parsing, correspondence and inference

### S107

Parse generic arguments, universe arguments, refinements and dependent pairs in the declared syntactic context. Honor expression delimiters within types. Do not switch grammars on error or admit a recovery tree with missing tokens.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A211` | `GenericArgs` | Admit |
| `BASE-A` | `A212`, `A213`, `A225`, `A227`, `A228`, `A229` | `kernel` | Admit |
| `BASE-A` | `A214`, `A44` | `parse` | Refuse with `ParseError` |
| `BASE-A` | `A226`, `A256` | `parse` | Admit |

### S108

Validate the actual source bytes and their interpretation through to the checked core. Bind each result to the input that was loaded. Check stages independently. Printing, sample success, core checking and universal rejection cannot by themselves establish this correspondence and positive coverage.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A04`, `A45`, `A183` | `ValidateFront` | Refuse with `SourceCorresponding` |
| `BASE-A` | `A46` | `Coverage` | Refuse with `MissingPositiveCoverage` |
| `BASE-A` | `A101` | `ValidateFront` | Refuse with `StagePending` |
| `BASE-A` | `A155` | `ValidateFront` | Refuse with `LoadedInputMismatch` |
| `BASE-A` | `A215`, `A217` | `ValidateFront` | Refuse with `FrontCorrespondencePending` |
| `BASE-A` | `A218` | `ValidateFront` | Admit |

### S109

A proposition is a value distinct from its proof. Resolve data arguments, predicates and universes from actual constraints. Do not fill them by guessing, weakening the request or introducing a dummy proof. Check each use at its own universe.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A69` | `DeliveryClosed` | Refuse with `DeliveryClosed` |
| `BASE-A` | `A73`, `A75`, `A81` | `kernel` | Admit |
| `BASE-A` | `A74`, `A76`, `A77`, `A114`, `A189` | `elaborate` | Refuse with `NeedsInput` |

### S110

Check binder modifiers for conflicts. Bind generic arguments, then constraint dictionaries in written order, then ordinary parameters. Preserve the evaluation order of the receiver and written arguments. Keep each compile-time obligation on its original slot, even through an alias.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A78` | `elaborate` | Refuse with `StageContractMismatch` |
| `BASE-A` | `A79`, `A80`, `A116`, `A230`, `A255` | `kernel` | Admit |
| `BASE-A` | `A82` | `elaborate` | Refuse with `UnknownImplicitSlot` |
| `BASE-A` | `A83` | `Elimination` | Refuse with `BlueprintValidated` |
| `BASE-A` | `A231` | `elaborate` | Refuse with `DuplicateBinderModifier` |

## Totality, execution and conversion · C3.1

### S111

A well-typed index need not reduce to a numeral. Check conversion or require transport when comparing indices. Totality, an executable implementation, the core declaration kind and automatic unfolding are separate checks. A pure term may construct an effect description. Conversion cannot run a handler or expose an opaque body.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A133` | `Declaration` | Refuse with `DeclarationKindMismatch` |
| `BASE-A` | `A134`, `A104`, `A105` | `kernel` | Admit |
| `BASE-A` | `A135` | `elaborate` | Refuse with `TypeMismatch` |
| `BASE-A` | `A164` | `Unfold` | Refuse with `DeltaUnavailable` |
| `BASE-A` | `A02` | `Realizes` | Refuse with `ElaborationFailed` |

### S112

Use reflection only for distinctions supported by the selected semantics. Require a valid decision procedure for structural equality. Check specialization and removal of runtime dictionaries on the resulting program. Neither logical totality nor a type label decides whether specialization is finite.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A31` | `Reflection` | Refuse with `ReflectionMismatch` |
| `BASE-A` | `A32` | `StructuralEquality` | Refuse with `NoStructuralDecEq` |
| `BASE-A` | `A33` | `Kernel` | Admit |
| `BASE-A` | `A34` | `Specialize` | Admit |
| `BASE-A` | `A35` | `NoRuntimeDictionary` | Refuse with `ResidualDictionaryDispatch` |
| `BASE-A` | `A54` | `Run` | Admit |
| `BASE-A` | `A117` | `StaticEvaluation` | Admit |
| `BASE-A` | `A167` | `NoRuntimeDictionary` | Admit |

## Theorems and proof irrelevance · C3.2

### S113

For a theorem and its proof body check the instantiated type and universe arguments. Proof irrelevance relates proofs of the same proposition. It can justify a conversion under a recursor by congruence when the required indices agree. Check the recursor’s own computation rule, including any restrictions on fields.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A162`, `A219` | `Irr` | Admit |
| `BASE-A` | `A163` | `Irr` | Refuse with `NeedsInput` |
| `BASE-A` | `A192`, `A194` | `LeanConversion` | Admit |
| `BASE-A` | `A193` | `K` | Refuse with `NotKRecursor` |
| `BASE-A` | `A195` | `Irr` | Refuse with `ProofTypeMismatch` |
| `BASE-A` | `A220`, `A222`, `A223` | `Conversion` | Admit |
| `BASE-A` | `A221` | `Conversion` | Refuse with `ProofTypeMismatch` |

### S114

Check strict positivity and the permitted elimination into data. Existence in the proof universe does not supply an executable witness or fuel bound. Apply only recognized computation rules. Stop a blocked conversion without claiming success.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A84` | `Inductive` | Refuse with `NonPositiveOccurrence` |
| `BASE-A` | `A85`, `A196` | `Elimination` | Refuse with `IllegalElimination` |
| `BASE-A` | `A153` | `Fuel` | Refuse with `IllegalElimination` |
| `BASE-A` | `A197` | `Conversion` | Refuse with `ConversionPending` |
| `BASE-A` | `A224` | `DerivedIota` | Refuse with `iotaNotRecognized` |

## Relevance and erasure · C3.3

### S115

Separate dependency, visibility and runtime relevance. Plan erasure at the instantiated types and calling conventions. Keep live payloads and dictionaries, preserve the time of invocation and check the readback of results. Erased data cannot flow into a live result. Ordinary divergence supplies no proof.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A264` | `Readback` | Admit |
| `BASE-A` | `A166`, `A191` | `elaborate` | Refuse with `ErasedValueUsedAtRuntime` |
| `BASE-A` | `A165`, `A169`, `A188` | `ErasurePlan` | Refuse with `CallingConventionMismatch` |
| `BASE-A` | `A168`, `A186`, `A187`, `A01` | `ErasurePlan` | Admit |
| `BASE-A` | `A190` | `ErasurePlan` | Refuse with `InvocationTimeMismatch` |

## Checks, evidence and local state

### S116

A dynamic check requires a decision procedure on the chosen domain. Supply a proof or a justified negative result for that input. Validate counterexamples in their full context. A branch fact depends on the executed path and the values at the test. Preserve arithmetic semantics even if proof search stops.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A03` | `Decider` | Refuse with `DeciderRequired` |
| `BASE-A` | `A09`, `A11` | `elaborate` | Refuse with `MissingDomainEvidence` |
| `BASE-A` | `A12` | `Counterexample` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A13` | `PostReplay` | Admit |
| `BASE-A` | `A47` | `CheckedInput` | Admit |
| `BASE-A` | `A53` | `FixedArithmetic` | Admit |
| `BASE-A` | `A70` | `Entry` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A108` | `CheckedInput` | Refuse with `ElaborationFailed` |

### S117

Determine the type of a literal and a mutable binding at initialization. State the indexing unit for text. Check UTF-8 boundaries for string slices and use a fixed segmentation version for grapheme clusters.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A15`, `A233` | `elaborate` | Refuse with `LiteralTypeRequired` |
| `BASE-A` | `A16` | `elaborate` | Refuse with `AmbiguousStringIndex` |
| `BASE-A` | `A17` | `Text` | Refuse with `InvalidUTF8Boundary` |
| `BASE-A` | `A18` | `Text` | Refuse with `SegmentationProfileMismatch` |
| `BASE-A` | `A232` | `kernel` | Admit |

### S118

Bind a contract proof to the chosen function, including a choice made at runtime. An implementation must accept the promised domain and satisfy the required result predicate on that domain.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A112` | `ContractedFn` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A113` | `ContractedFn` | Admit |
| `BASE-A` | `A115` | `Refinement` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A130` | `Refinement` | Admit |

### S119

Do not capture mutable locals in a closure or process description. Propagation stays inside its own return boundary. Types, invariants and ranking expressions may read a permitted snapshot but cannot update the surrounding mutable state.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A14`, `A87` | `elaborate` | Refuse with `MutableCapture` |
| `BASE-A` | `A86` | `elaborate` | Refuse with `ReturnProtocolMismatch` |
| `BASE-A` | `A100`, `A103` | `elaborate` | Refuse with `ImpureSnapshot` |

### S120

Use the state after evaluating the guard. Establish the invariant at every loop back edge, including `continue`. In a total function prove descent from the preceding loop head or use a finite iterator with the required progress.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A88`, `A92` | `kernel` | Admit |
| `BASE-A` | `A89`, `A90` | `elaborate` | Refuse with `DescentRequired` |
| `BASE-A` | `A91` | `elaborate` | Refuse with `FiniteIteratorRequired` |
| `BASE-A` | `A207` | `elaborate` | Refuse with `InvariantPreservation` |

### S121

A read uses the container saved before the index expression. An assignment uses the updated container after evaluating its right side and requires bounds evidence at the actual write.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A93`, `A95` | `kernel` | Admit |
| `BASE-A` | `A94` | `elaborate` | Refuse with `IndexEvidenceRequired` |

## Behavioral equality and machine states

### S122

Distinguish equality of descriptions, behavioral equivalence and observations at a given fuel. Account for responses, returns, internal steps and possible blocking as required by the observation. Substitution needs a context that preserves the chosen relation. A finite fuel result is an observation of that run.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A05` | `Eq` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A06` | `Budget` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A07` | `BehEq` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A24` | `BehaviorTest` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A36` | `ExactFuel` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A48` | `RunObservation` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A56`, `A63` | `Respects` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A181` | `Progress` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A182` | `Return` | Refuse with `ElaborationFailed` |

### S123

Compute the state universe from the actual dependent package, bind and machine representation. Check its compatibility with the execution interface. Suspending a fixed machine need not raise the universe on each step.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A08`, `A125`, `A126`, `A154` | `Universe` | Refuse with `ElaborationFailed` |

### S124

Constructing a process does not run its actions. Preserve the continuation of a recursive call. Safety of all finite prefixes, internal descent and conditions on returns do not imply that a monitor advances, that a request receives a response or that execution terminates.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A64`, `A98` | `Progress` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A96`, `A97`, `A102` | `kernel` | Admit |
| `BASE-A` | `A99` | `elaborate` | Refuse with `EffectAdmissionOutsideProc` |
| `BASE-A` | `A119` | `SafeWP` | Refuse with `ElaborationFailed` |

## Classification and representatives · C5.1, C5.2

### S125

A semantic classifier needs a proof that raw observations factor through the class. A content digest alone cannot classify behavior. Show that the actual representative gives the required observations for that class, in the directions required by the relation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A19`, `A51` | `RepresentativeAdequacy` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A20` | `QuotientFactorization` | Refuse with `ElaborationFailed` |

## One decision per production request · C5.3, C5.4, C5.5, C5.6

### S126

Fix the specification, inputs, budget and evidence snapshot. Derive admission, representative and residue from the same decision. An exclusive success or residue form requires a partition. Failure to obtain a representative on this request cannot prove that none exists.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A22` | `LambdaPartition` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A59` | `RepresentativePrecision` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A60` | `AdmissibilitySound` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A21` | `Representability` | Refuse with `ElaborationFailed` |

## Relations across translations · C5.7, C5.8, C5.9

### S127

A comparison used for equality must be faithful to equality. For another observation relation, state it and prove the relation for the actual source, translated object, observation and readback. A proof for a different target cannot justify delivery.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A23` | `RelHopCorrect` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A52` | `RelHopAt` | Refuse with `ElaborationFailed` |

## Composition and effects during translation · C5.10, C5.11

### S128

Compose translations only at the same intermediate object or with a checked conversion. Show that the observation preserves the relation. A skipped component of a product supplies no evidence about its result.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A25` | `PartialHopSeq` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A27` | `ShortProduct` | Refuse with `ElaborationFailed` |

### S129

Check effects during production and execution on the actual prefixes, including prefixes ending in a refusal. A correct final object and a later rejection cannot establish that an earlier action was permitted.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A61` | `ProductionPrefix` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A62` | `CommittedPrefix` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A150` | `ExecutionPrefix` | Refuse with `ElaborationFailed` |

## Execution refinement and bounded observation

### S130

Check result soundness, coverage of required source behavior and the stated totality condition separately. Preserve logical fuel as an input. A uniform bound must cover all allowed responses. Prefix adequacy, exclusive stopping and eventual return need their own justifications.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A147` | `RunRefines.sound` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A148` | `RunRefines.total` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A149`, `A151` | `RunRefines.adequate` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A152` | `LogicalFuel` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A157` | `ExclusiveStop` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A185` | `FuelBound` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A158` | `PrefixAdequacy` | Refuse with `ElaborationFailed` |

### S131

For each budget record the actual outcome, prefix and outstanding request together. Cover all possible observations. Report refusals exactly. A program returning an error is distinct from an observer exhausting its budget.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A198`, `A200`, `A202` | `Milestone.refusal_exact` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A199` | `Milestone.correct` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A201` | `WellFormedMilestoneView` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A203` | `Milestone.complete` | Refuse with `ElaborationFailed` |

## Judgment and evidence identity · C12.1, C12.2

### S132

Use a digest to find candidates. Compare the complete judgment and its dependencies structurally, including the language, universe constraints, binding identities, context, target and actual definitions. Verify the candidate evidence itself before reuse.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A28`, `A216` | `Identity` | Refuse with `immutable` |
| `BASE-A` | `A29` | `EvidenceChecked` | Refuse with `EvidenceMismatch` |
| `BASE-A` | `A30` | `Judgment` | Refuse with `JudgmentMismatch` |

## Program, proof and production identity · C12.3

### S133

Keep program, proof and request identities separate. A fixed goal may have several valid proofs, and the available cache can affect success within a budget. Exact replay must account for the production snapshot and charging rules. Reusing a proof cannot replace an actual effect.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A37`, `A49`, `A55` | `EvidenceChecked` | Admit |
| `BASE-A` | `A38` | `Replay` | Refuse with `ProductionSnapshotMismatch` |
| `BASE-A` | `A50` | `Production` | Refuse with `Exhausted` |
| `BASE-A` | `A122` | `ExecutionCorrespondence` | Refuse with `ElaborationFailed` |

## Checked reuse across contexts · C12.4, C12.5, C12.6

### S134

A derivation must connect checked premises to its exact conclusion. A cycle of candidates supplies no premise. For reuse, preserve dependent types under substitution and include the transitive dependencies of terms, types and definitions. Runtime erasure cannot select the logical context.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A65` | `TypedSubstitution` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A66` | `LogicalContext` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A67` | `Derivation` | Refuse with `UngroundedPremise` |

## Negative results and coverage

### S135

A refutation must include checked evidence against the precise judgment, with its context and quantifiers. Rejecting a proposed proof, or obtaining a negative answer from a one-way check, establishes no such refutation.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A57` | `Refutes` | Refuse with `JudgmentMismatch` |
| `BASE-A` | `A68` | `Refutes` | Refuse with `MissingEvidence` |
| `BASE-A` | `A10` | `NegativeSoundness` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A26` | `Refutes` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A58` | `ClosedNegation` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A72` | `ValidatorCompleteness` | Refuse with `ElaborationFailed` |

### S136

Check the premises of a counterexample again after shrinking it. Finite enumeration proves a universal statement only with evidence of complete coverage and a proof for each element.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A170` | `Coverage` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A171` | `Counterexample` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A172` | `CounterexampleDomain` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A173` | `kernel` | Admit |

## Order in concurrent evaluation

### S137

Use the specified position order for competing failures. Account for scheduling when sharing a budget. Reordering effects needs independence, and changing the grouping of a reduction needs the appropriate algebraic law. Purity alone supplies neither.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A41` | `PositionOrder` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A42` | `BudgetVector` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A43` | `Reassociate` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A71` | `Independent` | Refuse with `ElaborationFailed` |

## Handlers and observations · C8.1, C8.2

### S138

Check a handler against the requested execution model. Relate an observation to an actual event of the run and to the state at which it holds. A response can establish a past fact. Current use requires authority at the relevant state. A changed handler requires a new check or an inclusion proof.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A106` | `WorldIndex` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A107` | `CurrentStart` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A136` | `ActualTrace` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A138` | `Linearization` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A156` | `HandlerInclusion` | Refuse with `ElaborationFailed` |

## Interference and safety · C8.3, C8.4

### S139

Check every allowed finite prefix, including interference, failed attempts and the state at return. Carry the relevant history across composition. To use a fact after environmental steps, justify it under all allowed changes or establish a weaker sufficient condition. Protect the actual commit. Endpoint checks alone cannot exclude a bad intermediate event.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A109` | `CommitSafety` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A118` | `RawPrefix` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A120`, `A132` | `ReturnSafe` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A121` | `MonitorState` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A139`, `A141`, `A161` | `EnvClose` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A140` | `kernel` | Admit |

## Reusing a composition rule · C8.5

### S140

A general frame rule may be reused at each checked instance. Establish what the actual operation can affect, including aliases and session changes. Combine the preserved frame with the local postcondition on each exit.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A208`, `A209` | `Frame` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A210`, `A237` | `Frame` | Admit |

## Suspension, recovery and resource state

### S141

A pure model may branch from a saved state. Advancing a real run requires an atomic check and consumption of its current continuation, with downstream enforcement of the active generation. Resolve an uncertain external commit before retrying an operation whose repetition could change the result.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A39` | `Recover` | Refuse with `UncertainExternalCommit` |
| `BASE-A` | `A40`, `A111` | `MayAdvance` | Refuse with `StaleFrontier` |
| `BASE-A` | `A110` | `MayAdvance` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A128` | `ResumeTyped` | Admit |
| `BASE-A` | `A131` | `Used` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A142` | `AtomicConsume` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A143` | `CurrentFrontier` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A144` | `Downstream` | Refuse with `FenceNotInstalled` |
| `BASE-A` | `A160` | `FenceCut` | Refuse with `ElaborationFailed` |

### S142

Restore the decoded state of the same machine, image and pending request. Check dependent fields, captured values and live resource bindings. Persistence needs an appropriate codec and recovery proof, which may be uniform for the supported domain.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A123` | `ResumeTyped` | Refuse with `BadEnvironment` |
| `BASE-A` | `A124` | `RestoreRel` | Refuse with `ImageMismatch` |
| `BASE-A` | `A127` | `Persistable` | Refuse with `CheckpointCodecRequired` |
| `BASE-A` | `A129` | `Rebind` | Refuse with `BindingExpired` |
| `BASE-A` | `A145` | `RestoreRel` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A146` | `Persistable` | Admit |
| `BASE-A` | `A159` | `Decode` | Admit |

### S143

Identify a request by its occurrence and a handle by its current binding and generation. A reused number cannot revive an earlier permission. Check the protocol state for a walk or release. Preserve uncertain reservations and allocate atomically when external occupancy is unknown.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A137`, `A184` | `RequestOccurrence` | Refuse with `WrongOccurrence` |
| `BASE-A` | `A174`, `A178` | `CurrentPermission` | Refuse with `Expired` |
| `BASE-A` | `A175` | `Generation` | Refuse with `Expired` |
| `BASE-A` | `A176` | `Walk` | Admit |
| `BASE-A` | `A177` | `Walk` | Refuse with `Expired` |
| `BASE-A` | `A179` | `Reservation` | Refuse with `Occupied` |
| `BASE-A` | `A180` | `AtomicAllocation` | Admit |

### S144

Check the resource postcondition for each actual outcome. A protocol error can consume a handle. A transport failure with an unknown outcome cannot create a fresh permission. Distinct branches may establish different postconditions.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A204`, `A205` | `ExitPost` | Refuse with `ElaborationFailed` |
| `BASE-A` | `A206` | `ExitPost` | Admit |

## Binding, propositions and drafts

### S145

A combined bind and propagation evaluates the operand once. Use a fresh temporary, an irrefutable success pattern and the exact error protocol. Preserve the request sequence and early exits of the separate operations.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A234` | `kernel` | Admit |
| `BASE-A` | `A235` | `elaborate` | Refuse with `IrrefutablePatternRequired` |
| `BASE-A` | `A236` | `elaborate` | Refuse with `ErrorTypeMismatch` |

### S146

Parse logical connectives at their declared precedence, with implication associating to the right. Distinguish Boolean values from propositions. To derive a proposition from a comparison or a negative test, use a checked bridge at the same operands and snapshot.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A238`, `A239`, `A257` | `kernel` | Admit |

### S147

Scan a complete hole name before classifying it. Only a single underscore denotes an anonymous hole. Respect reserved words and distinguish holes from postfix propagation and combined binding.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A240`, `A254` | `parse` | Admit |

### S148

Keep every unresolved dependency in a draft, including those in types, universes, proofs and erased positions. Follow actual uses through modules, projections and wrappers. Check independent subterms separately. Filling a hole requires rechecking the affected judgments before delivery.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A241`, `A253` | `elaborate` | Refuse with `NeedsInput` |
| `BASE-A` | `A242`, `A244`, `A245`, `A246`, `A251`, `A252` | `DraftChecked` | Admit |
| `BASE-A` | `A243` | `kernel` | Admit |

### S149

A refinement exposes its predicate through the actual proof projection for that value and version. Revalidate it after assignment or interference. A computational pair field or an unresolved projection cannot justify the predicate.

| Suite | Cases | Gate | Required result |
| --- | --- | --- | --- |
| `BASE-A` | `A247`, `A249` | `kernel` | Admit |
| `BASE-A` | `A248`, `A250` | `elaborate` | Refuse with `NeedsInput` |
