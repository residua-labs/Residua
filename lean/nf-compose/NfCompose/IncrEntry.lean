-- provenance: ours (searched: quench/lean/incr/Engine.lean, AbstractFixtures.lean, BoundedFixtures.lean, lean/nf-compose/NfCompose/Bridge.lean)
import NfCompose.Bridge
import NfCompose.Capabilities
import incr.ImageScoped
import incr.AbstractFixtures
import incr.BoundedFixtures

/-!
Bridged `incrNF` entry points, capability witnesses, and Step-2 controls
(`MSTNF-LAYERS-0` §3, §7.2, §11.3; Review r1 §1 & §8):

- Entry-point bridges:
  * `Node.imageScopedModel`: satisfies full bidirectional `ActiveAgrees` and
    transports to `hasMSTNFProfile`, `RealizesProfile`, and `NamedRefusalProfile`.
  * `Node.mstModel` (unchanged): satisfies weakened one-way `ImageActive` and
    transports to `hasMSTNFProfile`, while preserving identical raw/reachable
    observations on `node.key args`.
- Real positive & residual witnesses from `AbstractFixtures`, `BoundedFixtures`,
  and `Engine.zero_fuel_named`.
- Controls (each with a Lean row where a broken/wrong model fails):
  * **A01:** fuel-zero node is admitted (`admissible = true`), exhausted
    (`sigma = some .exhausted`), and residual-observable
    (`rho = some "[incr_fuel_exhausted]"`), refuting `StrictGateProfile` and
    refuting wrong models that drop the exhausted residue or erase the
    exhausted representative.
  * **A02:** a `MemoKey` with another `fuel` lies outside `node.key`'s image
    although old `Node.mstModel.active` returns `true` while
    `Node.imageScopedModel.active` returns `false`, refuting `ActiveAgrees` on
    `Node.mstModel` and refuting off-image equality of the two total models.
  * **A03:** a constant `FirstOrder` evaluator (`AbstractFixtures.arithmeticMeaning`
    on `.constant 7`) yields the same representative `some (.value 7)` on two
    distinct reachable admitted keys, refuting `SectionProfile` (`→ False`) and
    every candidate `reify : Outcome Nat → List (Outcome Q)`, while satisfying
    `RealizesProfile`.
  * **Off-image & raw-observation control:** `Node.imageScopedModel` preserves
    all raw and `node.key args` observations of `Node.mstModel` while differing
    off-image; broken "activity cleanup" models that over-tighten `active`
    (dropping reachable inputs) or alter `evalClass`/`sigma` fail the control.
-/

namespace NfCompose

open MSTNecessityExecModelMWE
open Residua.RCC.StepExecModel
open Residua.Incr
open Residua.Incr.FirstOrder

/-! ## 1. Bridged `incrNF` entry points and capabilities -/

theorem incr_imageScoped_activeAgrees {α : Type} {n : Nat} (node : Node α n) :
    ActiveAgrees node.imageScopedModel :=
  fun key => Node.keyActive_iff_exists_args node key

theorem incr_imageScoped_imageActive {α : Type} {n : Nat} (node : Node α n) :
    ImageActive node.imageScopedModel :=
  (incr_imageScoped_activeAgrees node).imageActive

theorem incr_imageScoped_pinned_profile {α : Type} {n : Nat} (node : Node α n) :
    hasMSTNFProfile (toPinned node.imageScopedModel) :=
  profile_to_pinned node.imageScopedProfile (incr_imageScoped_imageActive node)

theorem incr_mstModel_imageActive {α : Type} {n : Nat} (node : Node α n) :
    ImageActive node.mstModel :=
  fun _ _ => rfl

theorem incr_mstModel_pinned_profile {α : Type} {n : Nat} (node : Node α n) :
    hasMSTNFProfile (toPinned node.mstModel) :=
  profile_to_pinned node.mstProfile (incr_mstModel_imageActive node)

theorem incr_pinned_raw_observation {α : Type} {n : Nat}
    (node : Node α n) (args : List (Residua.Incr.Outcome Q)) :
    (toPinned node.imageScopedModel).q args = (toPinned node.mstModel).q args ∧
    (toPinned node.imageScopedModel).evalRaw args = (toPinned node.mstModel).evalRaw args ∧
    (toPinned node.imageScopedModel).evalClass (node.key args) =
      (toPinned node.mstModel).evalClass (node.key args) ∧
    (toPinned node.imageScopedModel).admissible (node.key args) =
      (toPinned node.mstModel).admissible (node.key args) ∧
    (toPinned node.imageScopedModel).sigma (node.key args) =
      (toPinned node.mstModel).sigma (node.key args) ∧
    (toPinned node.imageScopedModel).rho (node.key args) =
      (toPinned node.mstModel).rho (node.key args) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Independently specified context-bound execution relation for a `Node`:
    the key's `bodyQ` and `fuel` match the node context, and the returned
    outcome equals stepping `node.machine` for `key.fuel` transitions on
    `key.inputQs`. -/
def incrNodeRealizes {α : Type} {n : Nat}
    (node : Node α n) (key : MemoKey) (out : Residua.Incr.Outcome α) : Prop :=
  key.bodyQ = node.bodyQ ∧
  key.fuel = node.fuel ∧
  out = node.machine.steps key.fuel (node.machine.initial key.inputQs)

theorem incr_imageScoped_realizesProfile {α : Type} {n : Nat} (node : Node α n) :
    RealizesProfile (toPinned node.imageScopedModel) node incrNodeRealizes where
  profile := incr_imageScoped_pinned_profile node
  realizes_on_active := by
    rintro key out ⟨args, rfl⟩ hs
    change some (node.run args) = some out at hs
    have hout : out = node.run args := (Option.some.inj hs).symm
    exact ⟨rfl, rfl, hout⟩

theorem incr_mstModel_realizesProfile {α : Type} {n : Nat} (node : Node α n) :
    RealizesProfile (toPinned node.mstModel) node incrNodeRealizes where
  profile := incr_mstModel_pinned_profile node
  realizes_on_active := by
    rintro key out ⟨args, rfl⟩ hs
    change some (node.run args) = some out at hs
    have hout : out = node.run args := (Option.some.inj hs).symm
    exact ⟨rfl, rfl, hout⟩

/-- Tag-specific attempt-residue predicate defined outside the model:
    `[incr_fuel_exhausted]` states bounded-fuel exhaustion of this attempt,
    not logical falsity of a target proposition. -/
def incrAttemptResidue {α : Type} {n : Nat}
    (node : Node α n) (tag : String) (key : MemoKey) : Prop :=
  if tag = "[incr_fuel_exhausted]" then
    key.bodyQ = node.bodyQ ∧ key.fuel = node.fuel ∧ node.run key.inputQs = .exhausted
  else if tag = "[incr_unobserved_missing]" then
    key.bodyQ = node.bodyQ ∧ key.fuel = node.fuel ∧ node.run key.inputQs = .missing
  else
    False

theorem incr_imageScoped_namedRefusalProfile {α : Type} {n : Nat} (node : Node α n) :
    NamedRefusalProfile (toPinned node.imageScopedModel) (incrAttemptResidue node) where
  profile := incr_imageScoped_pinned_profile node
  named_refusal := by
    rintro key tag ⟨args, rfl⟩ hrho
    change (node.run args).residue = some tag at hrho
    cases hout : node.run args with
    | value v =>
      rw [hout] at hrho
      cases hrho
    | exhausted =>
      rw [hout] at hrho
      change some "[incr_fuel_exhausted]" = some tag at hrho
      have htag : tag = "[incr_fuel_exhausted]" := (Option.some.inj hrho).symm
      subst htag
      change incrAttemptResidue node _ (node.key args)
      simp [incrAttemptResidue, Node.key, hout]
    | missing =>
      rw [hout] at hrho
      change some "[incr_unobserved_missing]" = some tag at hrho
      have htag : tag = "[incr_unobserved_missing]" := (Option.some.inj hrho).symm
      subst htag
      change incrAttemptResidue node _ (node.key args)
      simp [incrAttemptResidue, Node.key, hout]

/-! ## 2. Real positive and bounded-overflow witnesses (`AbstractFixtures`, `BoundedFixtures`) -/

def realNumericSumNode : Node Nat 1 :=
  (⟨"numeric-sum/v1", ⟨.sum, 0⟩, 1, [0]⟩ : Description 1).node
    AbstractFixtures.arithmeticMeaning

def realLogicConjNode : Node Bool 2 :=
  (⟨"conjunction/v1", ⟨.sum, 0⟩, 1, [0, 1]⟩ : Description 2).node
    AbstractFixtures.logicMeaning

def pureBoundedDecode : Q → Bounded.Value
  | "i64_max" => Bounded.ofInt 9223372036854775807
  | "one" => Bounded.ofInt 1
  | "[incr_i64_overflow]" => .overflow
  | _ => Bounded.zero

def realBoundedSumNode : Node Bounded.Value 2 :=
  (CarrierFixtures.description .sum 0 [1, 0] : Description 2).node
    (Bounded.meaning pureBoundedDecode)

theorem incr_real_positive_witnesses :
    (toPinned realNumericSumNode.imageScopedModel).sigma
      (realNumericSumNode.key [.value "0", .value "2"]) = some (.value 2) ∧
    (toPinned realNumericSumNode.imageScopedModel).rho
      (realNumericSumNode.key [.value "0", .value "2"]) = none ∧
    incrNodeRealizes realNumericSumNode
      (realNumericSumNode.key [.value "0", .value "2"]) (.value 2) ∧
    (toPinned realLogicConjNode.imageScopedModel).sigma
      (realLogicConjNode.key [.value "yes", .value "true", .value "true"]) =
        some (.value true) ∧
    (toPinned realLogicConjNode.imageScopedModel).sigma
      (realLogicConjNode.key [.value "yes", .value "false", .value "true"]) =
        some (.value false) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem incr_real_bounded_overflow_witness :
    let args : List (Residua.Incr.Outcome Q) := [.value "zero", .value "i64_max", .value "one"]
    (toPinned realBoundedSumNode.imageScopedModel).sigma (realBoundedSumNode.key args) =
      some (.value .overflow) ∧
    BoundedFixtures.encodeOutcome (.value .overflow) =
      CarrierFixtures.rec [("tag", CarrierFixtures.int 3),
        ("value", CarrierFixtures.str Bounded.overflowName)] ∧
    BoundedFixtures.encodeOutcome .exhausted =
      CarrierFixtures.encodeOutcome CarrierFixtures.encodePayload .exhausted := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 3. Control A01: Fuel-zero node (admitted, exhausted, residue observable) -/

def fuelZeroNumericNode : Node Nat 1 :=
  { realNumericSumNode with fuel := 0 }

/-- A01 positive/residual behavior on real fuel-zero `incrNF` node:
    request is admitted, execution returns `.exhausted` in `sigma`, and
    `rho` observes `"[incr_fuel_exhausted]"`. -/
theorem control_A01_fuel_zero_admitted_exhausted_residue
    (args : List (Residua.Incr.Outcome Q)) :
    let M := toPinned fuelZeroNumericNode.imageScopedModel
    let c := fuelZeroNumericNode.key args
    activeClass M c ∧
    M.admissible c = true ∧
    M.sigma c = some .exhausted ∧
    M.rho c = some "[incr_fuel_exhausted]" ∧
    incrAttemptResidue fuelZeroNumericNode "[incr_fuel_exhausted]" c := by
  refine ⟨⟨args, rfl⟩, rfl, rfl, ?_, ?_⟩
  · exact zero_fuel_named fuelZeroNumericNode args rfl
  · simp [incrAttemptResidue, Node.key, fuelZeroNumericNode, Node.run, Machine.steps]

/-- A01 refutes universal `StrictGateProfile` on fuel-zero `incrNF` nodes
    (both `imageScopedModel` and original `mstModel`). -/
theorem control_A01_refutes_strictGate :
    ¬ StrictGateProfile (toPinned fuelZeroNumericNode.imageScopedModel) ∧
    ¬ StrictGateProfile (toPinned fuelZeroNumericNode.mstModel) := by
  constructor
  · intro hS
    have hnone := hS.admitted_rho_none (c := fuelZeroNumericNode.key []) ⟨[], rfl⟩ rfl
    have hsome : (toPinned fuelZeroNumericNode.imageScopedModel).rho
        (fuelZeroNumericNode.key []) = some "[incr_fuel_exhausted]" :=
      zero_fuel_named fuelZeroNumericNode [] rfl
    cases hsome.symm.trans hnone
  · intro hS
    have hnone := hS.admitted_rho_none (c := fuelZeroNumericNode.key []) ⟨[], rfl⟩ rfl
    have hsome : (toPinned fuelZeroNumericNode.mstModel).rho
        (fuelZeroNumericNode.key []) = some "[incr_fuel_exhausted]" :=
      zero_fuel_named fuelZeroNumericNode [] rfl
    cases hsome.symm.trans hnone

/-- Wrong model for A01: forcing `StrictGateProfile` by erasing `rho` on admitted
    classes loses observable exhaustion residue on fuel-zero runs. -/
def wrongA01DropExhaustedResidue (node : Node α n) : ExecModel :=
  { toPinned node.imageScopedModel with rho := fun _ => none }

def holdsA01Contract (M : ExecModel) (c : M.Class)
    (expectedRep : M.Rep) (expectedRho : M.Residue) : Prop :=
  activeClass M c ∧ M.admissible c = true ∧
  M.sigma c = some expectedRep ∧ M.rho c = some expectedRho

theorem control_A01_wrong_model_fails :
    holdsA01Contract (toPinned fuelZeroNumericNode.imageScopedModel)
      (fuelZeroNumericNode.key []) .exhausted "[incr_fuel_exhausted]" ∧
    StrictGateProfile (wrongA01DropExhaustedResidue fuelZeroNumericNode) ∧
    ¬ holdsA01Contract (wrongA01DropExhaustedResidue fuelZeroNumericNode)
      (fuelZeroNumericNode.key []) .exhausted "[incr_fuel_exhausted]" := by
  refine ⟨⟨⟨[], rfl⟩, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
      · intro _ _ hadm; cases hadm
      · intro _ _ _; exact option_some_ne_none
    · intro c _
      exact ⟨fun _ => ⟨rfl, _, rfl⟩, fun _ => rfl⟩
  · rintro ⟨_, _, _, hrho⟩
    cases hrho

#guard decide ((toPinned fuelZeroNumericNode.imageScopedModel).admissible (fuelZeroNumericNode.key []) = true)
#guard @BEq.beq (Option (Residua.Incr.Outcome Nat)) _
  ((toPinned fuelZeroNumericNode.imageScopedModel).sigma (fuelZeroNumericNode.key [])) (some .exhausted)
#guard @BEq.beq (Option String) _
  ((toPinned fuelZeroNumericNode.imageScopedModel).rho (fuelZeroNumericNode.key []))
  (some "[incr_fuel_exhausted]")
#guard ((wrongA01DropExhaustedResidue fuelZeroNumericNode).rho (fuelZeroNumericNode.key [])).isNone

/-! ## 4. Control A02: `MemoKey` with another `fuel` (outside `q`'s image) -/

def offImageOtherFuelKey : MemoKey :=
  ⟨realNumericSumNode.bodyQ, 2, [.value "0", .value "2"]⟩

/-- A02: `offImageOtherFuelKey` (`fuel = 2 ≠ 1 = realNumericSumNode.fuel`) is
    outside `q`'s image although `mstModel.active` returns `true`, while
    `imageScopedModel.active` returns `false`. -/
theorem control_A02_other_fuel_outside_image :
    ¬ activeClass (toPinned realNumericSumNode.mstModel) offImageOtherFuelKey ∧
    ¬ activeClass (toPinned realNumericSumNode.imageScopedModel) offImageOtherFuelKey ∧
    realNumericSumNode.mstModel.active offImageOtherFuelKey = true ∧
    realNumericSumNode.imageScopedModel.active offImageOtherFuelKey = false := by
  have hoff := Node.offImage_fuel_ne realNumericSumNode offImageOtherFuelKey (by decide)
  exact ⟨hoff.1, hoff.1, hoff.2.2, hoff.2.1⟩

/-- A02 wrong-model / wrong-claim failure: the old `Node.mstModel` fails
    `ActiveAgrees`, and claiming the two total models agree on `active`
    everywhere (including off-image) is false. -/
theorem control_A02_wrong_activeAgrees_and_total_eq_fail :
    ActiveAgrees realNumericSumNode.imageScopedModel ∧
    ¬ ActiveAgrees realNumericSumNode.mstModel ∧
    realNumericSumNode.imageScopedModel.active ≠ realNumericSumNode.mstModel.active := by
  refine ⟨incr_imageScoped_activeAgrees realNumericSumNode, ?_, ?_⟩
  · intro hAgree
    have hact : activeClass (toPinned realNumericSumNode.mstModel) offImageOtherFuelKey :=
      (hAgree offImageOtherFuelKey).mp rfl
    exact control_A02_other_fuel_outside_image.1 hact
  · intro hEq
    have hval := congrFun hEq offImageOtherFuelKey
    rw [control_A02_other_fuel_outside_image.2.2.2,
        control_A02_other_fuel_outside_image.2.2.1] at hval
    cases hval

#guard decide (realNumericSumNode.mstModel.active offImageOtherFuelKey = true)
#guard decide (realNumericSumNode.imageScopedModel.active offImageOtherFuelKey = false)

/-! ## 5. Control A03: Constant result on two reachable keys (no `SectionProfile`) -/

def realConstantSevenNode : Node Nat 0 :=
  (⟨"const-7/v1", ⟨.constant, 7⟩, 1, []⟩ : Description 0).node
    AbstractFixtures.arithmeticMeaning

def constKeyA : MemoKey := realConstantSevenNode.key [.value "1"]
def constKeyB : MemoKey := realConstantSevenNode.key [.value "2"]

/-- A03: two distinct reachable, admitted `MemoKey`s yield the identical result
    representative `some (.value 7)` on a real `FirstOrder` constant node, so
    `SectionProfile` is impossible (`→ False`) while `RealizesProfile` holds. -/
theorem control_A03_constant_result_no_section :
    constKeyA ≠ constKeyB ∧
    activeClass (toPinned realConstantSevenNode.imageScopedModel) constKeyA ∧
    activeClass (toPinned realConstantSevenNode.imageScopedModel) constKeyB ∧
    (toPinned realConstantSevenNode.imageScopedModel).sigma constKeyA = some (.value 7) ∧
    (toPinned realConstantSevenNode.imageScopedModel).sigma constKeyB = some (.value 7) ∧
    RealizesProfile (toPinned realConstantSevenNode.imageScopedModel)
      realConstantSevenNode incrNodeRealizes ∧
    (SectionProfile (toPinned realConstantSevenNode.imageScopedModel) → False) ∧
    (SectionProfile (toPinned realConstantSevenNode.mstModel) → False) := by
  refine ⟨by decide, ⟨[.value "1"], rfl⟩, ⟨[.value "2"], rfl⟩,
    rfl, rfl, incr_imageScoped_realizesProfile realConstantSevenNode, ?_, ?_⟩
  · intro S
    have hEq : constKeyA = constKeyB :=
      S.sigma_injective_on_active ⟨[.value "1"], rfl⟩ ⟨[.value "2"], rfl⟩ rfl rfl
    exact (by decide : constKeyA ≠ constKeyB) hEq
  · intro S
    have hEq : constKeyA = constKeyB :=
      S.sigma_injective_on_active ⟨[.value "1"], rfl⟩ ⟨[.value "2"], rfl⟩ rfl rfl
    exact (by decide : constKeyA ≠ constKeyB) hEq

/-- Any candidate reifier `reify : Outcome Nat → List (Outcome Q)` fails to invert
    both `constKeyA` and `constKeyB` from `some (.value 7)`. -/
theorem control_A03_any_candidate_reify_fails
    (reify : Residua.Incr.Outcome Nat → List (Residua.Incr.Outcome Q)) :
    ¬ (realConstantSevenNode.key (reify (.value 7)) = constKeyA ∧
       realConstantSevenNode.key (reify (.value 7)) = constKeyB) := by
  rintro ⟨hA, hB⟩
  exact (by decide : constKeyA ≠ constKeyB) (hA.symm.trans hB)

#guard decide (constKeyA != constKeyB)
#guard @BEq.beq (Option (Residua.Incr.Outcome Nat)) _
  ((toPinned realConstantSevenNode.imageScopedModel).sigma constKeyA) (some (.value 7))
#guard @BEq.beq (Option (Residua.Incr.Outcome Nat)) _
  ((toPinned realConstantSevenNode.imageScopedModel).sigma constKeyB) (some (.value 7))

/-! ## 6. Off-image activity & raw-observation equivalence control (Review r1 §8) -/

/-- The Step-2 wrapper contract for `node`: bidirectional `ActiveAgrees`, plus
    exact raw and `node.key args` observational agreement with `node.mstModel`. -/
def WrapperObservationContract {α : Type} {n : Nat}
    (node : Node α n) (candidate : Step0)
    (sameRaw : candidate.Raw = List (Residua.Incr.Outcome Q))
    (sameClass : candidate.Class = MemoKey)
    (sameRep : candidate.Rep = Residua.Incr.Outcome α)
    (sameRes : candidate.Residue = String)
    (sameOut : candidate.Outcome = Residua.Incr.Outcome α) : Prop :=
  Profile candidate ∧
  ActiveAgrees candidate ∧
  ∀ args : List (Residua.Incr.Outcome Q),
    Eq.mp sameClass (candidate.q (Eq.mpr sameRaw args)) = node.mstModel.q args ∧
    Eq.mp sameOut (candidate.evalRaw (Eq.mpr sameRaw args)) = node.mstModel.evalRaw args ∧
    Eq.mp sameOut (candidate.evalClass (Eq.mpr sameClass (node.key args))) =
      node.mstModel.evalClass (node.key args) ∧
    candidate.active (Eq.mpr sameClass (node.key args)) =
      node.mstModel.active (node.key args) ∧
    candidate.admissible (Eq.mpr sameClass (node.key args)) =
      node.mstModel.admissible (node.key args) ∧
    candidate.sigma (Eq.mpr sameClass (node.key args)) =
      Eq.mpr (congrArg Option sameRep) (node.mstModel.sigma (node.key args)) ∧
    candidate.rho (Eq.mpr sameClass (node.key args)) =
      Eq.mpr (congrArg Option sameRes) (node.mstModel.rho (node.key args))

theorem control_offImage_wrapper_holds {α : Type} {n : Nat} (node : Node α n) :
    WrapperObservationContract node node.imageScopedModel rfl rfl rfl rfl rfl :=
  ⟨node.imageScopedProfile, incr_imageScoped_activeAgrees node,
    fun args => Node.imageScoped_raw_observation node args⟩

/-- Broken model 1 (over-tightened activity): restricts `active` to `inputQs = []`,
    dropping reachable non-empty runs from the active domain and failing both
    `ImageActive` and raw-observation preservation. -/
def wrongOverTightenedWrapper (node : Node α n) : Step0 :=
  { node.mstModel with
    active := fun key =>
      decide (key.bodyQ = node.bodyQ ∧ key.fuel = node.fuel ∧ key.inputQs = []) }

/-- Broken model 2 (cleanup mutates class evaluation to use `key.fuel + 1`
    instead of `node.fuel`): breaks raw-observation equivalence and quotient
    factorization on reachable keys. -/
def wrongAlteredEvalWrapper (node : Node α n) : Step0 :=
  { node.imageScopedModel with
    evalClass := fun key =>
      node.machine.steps (key.fuel + 1) (node.machine.initial key.inputQs) }

theorem control_offImage_wrong_wrappers_fail :
    ¬ ImageActive (wrongOverTightenedWrapper realNumericSumNode) ∧
    ¬ WrapperObservationContract realNumericSumNode
        (wrongOverTightenedWrapper realNumericSumNode) rfl rfl rfl rfl rfl ∧
    ¬ WrapperObservationContract fuelZeroNumericNode
        (wrongAlteredEvalWrapper fuelZeroNumericNode) rfl rfl rfl rfl rfl ∧
    ¬ hasMSTNFProfile (toPinned (wrongAlteredEvalWrapper fuelZeroNumericNode)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hImg
    have hact : (wrongOverTightenedWrapper realNumericSumNode).active
        (realNumericSumNode.key [.value "0", .value "2"]) = true :=
      hImg _ ⟨[.value "0", .value "2"], rfl⟩
    revert hact
    decide
  · rintro ⟨_, hAgree, _⟩
    have hact : (wrongOverTightenedWrapper realNumericSumNode).active
        (realNumericSumNode.key [.value "0", .value "2"]) = true :=
      (hAgree _).mpr ⟨[.value "0", .value "2"], rfl⟩
    revert hact
    decide
  · rintro ⟨_, _, hObs⟩
    have hEval := (hObs [.value "0", .value "2"]).2.2.1
    revert hEval
    decide
  · intro hPin
    have hQF := hPin.1 [.value "0", .value "2"]
    change Residua.Incr.Outcome.exhausted = .value (2 : Nat) at hQF
    cases hQF

#guard decide ((wrongOverTightenedWrapper realNumericSumNode).active
  (realNumericSumNode.key [.value "0", .value "2"]) = false)
#guard decide (realNumericSumNode.imageScopedModel.active
  (realNumericSumNode.key [.value "0", .value "2"]) = true)

end NfCompose
