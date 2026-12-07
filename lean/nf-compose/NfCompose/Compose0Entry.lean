-- provenance: ours (searched: lean/compose0/Compose0/CheckerNF.lean, RuntimeBinding.lean, Acceptance.lean, RuntimeAcceptance.lean)
import NfCompose.Bridge
import NfCompose.Capabilities
import Compose0.Acceptance
import Compose0.RuntimeAcceptance

/-!
Layer-0 bridged entry-point theorems and real witnesses for `Compose0.CheckerNF.model`
and `Compose0.RuntimeBinding.model` (`MSTNF-LAYERS-0` §3 and §11.3).

Both models use identity quotient `q = id` (`Offer → Offer`), satisfy bidirectional
`ActiveAgrees` and one-way `ImageActive`, and instantiate all four Layer-0
capabilities (`SectionProfile`, `RealizesProfile`, `StrictGateProfile`,
`NamedRefusalProfile`) with real positive and residual witnesses from
`Compose0.Acceptance` and `Compose0.RuntimeAcceptance` (including running
`Lib.Hyper.check` and cached-cut acceptance `cached_acceptance_meaning`).

Also includes the negative control `wrongConstantTagCheckerModel`: labeling
every refusal with one fixed tag (`.contextMismatch`) still satisfies
`hasMSTNFProfile` and `StrictGateProfile`, and fails `NamedRefusalProfile`.
-/

namespace NfCompose

open MSTNecessityExecModelMWE
open Residua.RCC.StepExecModel
open Compose0
open Round2 Round2.Hypergraph

/-! ## 1. `Compose0.CheckerNF.model` entry point, capabilities, and real witnesses -/

theorem checkerNF_activeAgrees {n : Nat} (need : CheckerNF.Need n) :
    ActiveAgrees (CheckerNF.model need) := by
  intro offer
  exact ⟨fun _ => ⟨offer, rfl⟩, fun _ => rfl⟩

theorem checkerNF_imageActive {n : Nat} (need : CheckerNF.Need n) :
    ImageActive (CheckerNF.model need) :=
  (checkerNF_activeAgrees need).imageActive

theorem checkerNF_pinned_profile {n : Nat} (need : CheckerNF.Need n) :
    hasMSTNFProfile (toPinned (CheckerNF.model need)) :=
  profile_to_pinned (CheckerNF.profile need) (checkerNF_imageActive need)

theorem checkerNF_atMostOneAdmit {n : Nat} (need : CheckerNF.Need n) :
    AtMostOneAdmit (toPinned (CheckerNF.model need)) := by
  intro _ r1 r2 h1 h2 _
  exact h1.trans h2.symm

theorem checkerNF_safety_profile {n : Nat} (need : CheckerNF.Need n) :
    hasMSTNFSafetyProfile (toPinned (CheckerNF.model need)) :=
  ⟨checkerNF_pinned_profile need, checkerNF_atMostOneAdmit need⟩

def checkerNF_sectionProfile {n : Nat} (need : CheckerNF.Need n) :
    SectionProfile (toPinned (CheckerNF.model need)) where
  profile := checkerNF_pinned_profile need
  reify := id
  section_law := by
    intro offer rep _ hs
    change CheckerNF.representative need offer = some rep at hs
    unfold CheckerNF.representative at hs
    cases hc : CheckerNF.cause need offer with
    | none =>
      rw [hc] at hs
      exact (Option.some.inj hs).symm
    | some why =>
      rw [hc] at hs
      cases hs

theorem checkerNF_strictGateProfile {n : Nat} (need : CheckerNF.Need n) :
    StrictGateProfile (toPinned (CheckerNF.model need)) where
  profile := checkerNF_pinned_profile need
  strict_gate := by
    intro offer _
    change (CheckerNF.cause need offer).isNone = true ↔
      (CheckerNF.cause need offer = none ∧
        ∃ p, CheckerNF.representative need offer = some p)
    cases hc : CheckerNF.cause need offer with
    | none =>
      simp [CheckerNF.representative, hc]
    | some why =>
      simp [CheckerNF.representative, hc]

/-- Independently specified semantic relation for `CheckerNF`: the representative
    is the accepted offer itself, contexts match, a certificate checks, and the
    goal lies in the least closure `closure need.graph need.base`. -/
def checkerRealizes {n : Nat} (need : CheckerNF.Need n)
    (offer rep : CheckerNF.Offer n) : Prop :=
  rep = offer ∧
  need.context = offer.context ∧
  (∃ cert, offer.certificate = some cert ∧
    check need.graph need.base cert need.goal = true) ∧
  closure need.graph need.base need.goal = true

theorem checkerNF_realizesProfile {n : Nat} (need : CheckerNF.Need n) :
    RealizesProfile (toPinned (CheckerNF.model need)) need checkerRealizes where
  profile := checkerNF_pinned_profile need
  realizes_on_active := by
    intro offer rep _ hs
    change CheckerNF.representative need offer = some rep at hs
    unfold CheckerNF.representative at hs
    cases hc : CheckerNF.cause need offer with
    | none =>
      rw [hc] at hs
      have hrep : rep = offer := (Option.some.inj hs).symm
      obtain ⟨hctx, cert, hcert, hchk⟩ := (CheckerNF.accepted_iff need offer).mp hc
      exact ⟨hrep, hctx, ⟨cert, hcert, hchk⟩,
        CheckerNF.accepted_graph_sound need offer hc⟩
    | some why =>
      rw [hc] at hs
      cases hs

/-- Externally defined tag-specific refusal predicates for `CheckerNF.Residue`. -/
def checkerRefutes {n : Nat} (need : CheckerNF.Need n) :
    CheckerNF.Residue → CheckerNF.Offer n → Prop
  | .contextMismatch => fun offer => need.context ≠ offer.context
  | .certificateMissing => fun offer =>
      need.context = offer.context ∧ offer.certificate = none
  | .certificateInvalid => fun offer =>
      need.context = offer.context ∧
      ∃ cert, offer.certificate = some cert ∧
        check need.graph need.base cert need.goal = false

theorem checkerNF_namedRefusalProfile {n : Nat} (need : CheckerNF.Need n) :
    NamedRefusalProfile (toPinned (CheckerNF.model need)) (checkerRefutes need) where
  profile := checkerNF_pinned_profile need
  named_refusal := by
    intro offer r _ hrho
    change CheckerNF.cause need offer = some r at hrho
    by_cases hctx : need.context = offer.context
    · cases hcert : offer.certificate with
      | none =>
        simp [CheckerNF.cause, hctx, hcert] at hrho
        subst r
        exact ⟨hctx, hcert⟩
      | some cert =>
        cases hchk : check need.graph need.base cert need.goal with
        | true => simp [CheckerNF.cause, hctx, hcert, hchk] at hrho
        | false =>
          simp [CheckerNF.cause, hctx, hcert, hchk] at hrho
          subst r
          exact ⟨hctx, cert, hcert, hchk⟩
    · simp [CheckerNF.cause, hctx] at hrho
      subst r
      exact hctx

/-- Real positive and residual witnesses for `CheckerNF.model` from `Compose0.Acceptance`. -/
theorem checkerNF_real_witnesses :
    let M := toPinned (CheckerNF.model Acceptance.need)
    activeClass M Acceptance.goodOffer ∧
    M.admissible Acceptance.goodOffer = true ∧
    M.sigma Acceptance.goodOffer = some Acceptance.goodOffer ∧
    M.rho Acceptance.goodOffer = none ∧
    M.q ((checkerNF_sectionProfile Acceptance.need).reify Acceptance.goodOffer) =
      Acceptance.goodOffer ∧
    checkerRealizes Acceptance.need Acceptance.goodOffer Acceptance.goodOffer ∧
    M.rho ⟨Acceptance.ctx, none⟩ = some .certificateMissing ∧
    checkerRefutes Acceptance.need .certificateMissing ⟨Acceptance.ctx, none⟩ ∧
    M.rho ⟨Acceptance.ctx, some [Acceptance.e23]⟩ = some .certificateInvalid ∧
    checkerRefutes Acceptance.need .certificateInvalid ⟨Acceptance.ctx, some [Acceptance.e23]⟩ ∧
    M.rho ⟨{ Acceptance.ctx with profileQ := "other" }, Acceptance.goodOffer.certificate⟩ =
      some .contextMismatch ∧
    checkerRefutes Acceptance.need .contextMismatch
      ⟨{ Acceptance.ctx with profileQ := "other" }, Acceptance.goodOffer.certificate⟩ := by
  have hacc := Acceptance.nonempty_nf_acceptance
  have hmiss := Acceptance.nf_missing_certificate_pending
  have hinv := Acceptance.nf_invalid_certificate_refused
  have hmism := Acceptance.context_profile_replay_refused
  refine ⟨⟨Acceptance.goodOffer, rfl⟩, ?_, ?_, hacc, rfl, ?_, hmiss, ?_, hinv, ?_, hmism, ?_⟩
  · change (CheckerNF.cause Acceptance.need Acceptance.goodOffer).isNone = true
    rw [hacc]; rfl
  · change CheckerNF.representative Acceptance.need Acceptance.goodOffer =
      some Acceptance.goodOffer
    simp [CheckerNF.representative, hacc]
  · exact (checkerNF_realizesProfile Acceptance.need).realizes_on_active
      Acceptance.goodOffer Acceptance.goodOffer ⟨Acceptance.goodOffer, rfl⟩
      (by simp [toPinned, CheckerNF.model, CheckerNF.representative, hacc])
  · exact (checkerNF_namedRefusalProfile Acceptance.need).named_refusal
      ⟨Acceptance.ctx, none⟩ .certificateMissing ⟨_, rfl⟩ hmiss
  · exact (checkerNF_namedRefusalProfile Acceptance.need).named_refusal
      ⟨Acceptance.ctx, some [Acceptance.e23]⟩ .certificateInvalid ⟨_, rfl⟩ hinv
  · exact (checkerNF_namedRefusalProfile Acceptance.need).named_refusal
      ⟨{ Acceptance.ctx with profileQ := "other" }, Acceptance.goodOffer.certificate⟩
      .contextMismatch ⟨_, rfl⟩ hmism

/-- Negative control for `NamedRefusalProfile` (`MSTNF-LAYERS-0` §3): a wrong
    model that labels every refusal `.contextMismatch` satisfies `hasMSTNFProfile`
    and `StrictGateProfile`, yet fails `NamedRefusalProfile`. -/
def wrongConstantTagCheckerModel {n : Nat} (need : CheckerNF.Need n) : ExecModel :=
  { toPinned (CheckerNF.model need) with
    rho := fun offer =>
      if (CheckerNF.cause need offer).isNone then none else some .contextMismatch }

theorem wrongConstantTagChecker_satisfies_strictGate_fails_namedRefusal :
    StrictGateProfile (wrongConstantTagCheckerModel Acceptance.need) ∧
    ¬ NamedRefusalProfile (wrongConstantTagCheckerModel Acceptance.need)
        (checkerRefutes Acceptance.need) := by
  constructor
  · refine ⟨?_, ?_⟩
    · refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
      · exact (checkerNF_pinned_profile Acceptance.need).2.1
      · intro offer _ hadm
        change (CheckerNF.cause Acceptance.need offer).isNone = false at hadm
        change (if (CheckerNF.cause Acceptance.need offer).isNone then none
          else some CheckerNF.Residue.contextMismatch) ≠ none
        rw [hadm]
        exact option_some_ne_none
      · exact (checkerNF_pinned_profile Acceptance.need).2.2.2
    · intro offer _
      change (CheckerNF.cause Acceptance.need offer).isNone = true ↔
        ((if (CheckerNF.cause Acceptance.need offer).isNone then none
            else some CheckerNF.Residue.contextMismatch) = none ∧
          ∃ p, CheckerNF.representative Acceptance.need offer = some p)
      cases hc : CheckerNF.cause Acceptance.need offer with
      | none => simp [CheckerNF.representative, hc]
      | some why => simp [CheckerNF.representative, hc]
  · intro hNamed
    have hrho : (wrongConstantTagCheckerModel Acceptance.need).rho ⟨Acceptance.ctx, none⟩ =
        some .contextMismatch := by
      change (if (CheckerNF.cause Acceptance.need ⟨Acceptance.ctx, none⟩).isNone then none
        else some CheckerNF.Residue.contextMismatch) = some .contextMismatch
      rw [Acceptance.nf_missing_certificate_pending]
      rfl
    have href := hNamed.named_refusal ⟨Acceptance.ctx, none⟩ .contextMismatch ⟨_, rfl⟩ hrho
    exact href rfl

/-! ## 2. `Compose0.RuntimeBinding.model` entry point, capabilities, and real witnesses -/

theorem runtimeBinding_activeAgrees {n m : Nat} (need : RuntimeBinding.Need n m) :
    ActiveAgrees (RuntimeBinding.model need) := by
  intro offer
  exact ⟨fun _ => ⟨offer, rfl⟩, fun _ => rfl⟩

theorem runtimeBinding_imageActive {n m : Nat} (need : RuntimeBinding.Need n m) :
    ImageActive (RuntimeBinding.model need) :=
  (runtimeBinding_activeAgrees need).imageActive

theorem runtimeBinding_pinned_profile {n m : Nat} (need : RuntimeBinding.Need n m) :
    hasMSTNFProfile (toPinned (RuntimeBinding.model need)) :=
  profile_to_pinned (RuntimeBinding.profile need) (runtimeBinding_imageActive need)

theorem runtimeBinding_atMostOneAdmit {n m : Nat} (need : RuntimeBinding.Need n m) :
    AtMostOneAdmit (toPinned (RuntimeBinding.model need)) := by
  intro _ r1 r2 h1 h2 _
  exact h1.trans h2.symm

theorem runtimeBinding_safety_profile {n m : Nat} (need : RuntimeBinding.Need n m) :
    hasMSTNFSafetyProfile (toPinned (RuntimeBinding.model need)) :=
  ⟨runtimeBinding_pinned_profile need, runtimeBinding_atMostOneAdmit need⟩

def runtimeBinding_sectionProfile {n m : Nat} (need : RuntimeBinding.Need n m) :
    SectionProfile (toPinned (RuntimeBinding.model need)) where
  profile := runtimeBinding_pinned_profile need
  reify := id
  section_law := by
    intro offer rep _ hs
    change RuntimeBinding.representative need offer = some rep at hs
    unfold RuntimeBinding.representative at hs
    cases hc : RuntimeBinding.cause need offer with
    | none =>
      rw [hc] at hs
      exact (Option.some.inj hs).symm
    | some why =>
      rw [hc] at hs
      cases hs

theorem runtimeBinding_strictGateProfile {n m : Nat} (need : RuntimeBinding.Need n m) :
    StrictGateProfile (toPinned (RuntimeBinding.model need)) where
  profile := runtimeBinding_pinned_profile need
  strict_gate := by
    intro offer _
    change (RuntimeBinding.cause need offer).isNone = true ↔
      (RuntimeBinding.cause need offer = none ∧
        ∃ p, RuntimeBinding.representative need offer = some p)
    cases hc : RuntimeBinding.cause need offer with
    | none => simp [RuntimeBinding.representative, hc]
    | some why => simp [RuntimeBinding.representative, hc]

/-- Independently specified semantic relation for `RuntimeBinding`: the
    representative is the offer itself, `Bound need offer` holds (context,
    key injectivity, exact rule order, well-formed claim, formal check, and
    real `Lib.Hyper.check` runtime replay), `closure` derives `need.goal`, and
    every sound `Authority need meaning` entails `meaning need.goal`. -/
def runtimeRealizes {n m : Nat} (need : RuntimeBinding.Need n m)
    (offer rep : RuntimeBinding.Offer m) : Prop :=
  rep = offer ∧
  RuntimeBinding.Bound need offer ∧
  closure (RuntimeBinding.graph need) (RuntimeBinding.base need) need.goal = true ∧
  ∀ meaning : Fin n → Prop, RuntimeBinding.Authority need meaning → meaning need.goal

theorem runtimeBinding_realizesProfile {n m : Nat} (need : RuntimeBinding.Need n m) :
    RealizesProfile (toPinned (RuntimeBinding.model need)) need runtimeRealizes where
  profile := runtimeBinding_pinned_profile need
  realizes_on_active := by
    intro offer rep _ hs
    change RuntimeBinding.representative need offer = some rep at hs
    unfold RuntimeBinding.representative at hs
    cases hc : RuntimeBinding.cause need offer with
    | none =>
      rw [hc] at hs
      have hrep : rep = offer := (Option.some.inj hs).symm
      exact ⟨hrep, (RuntimeBinding.accepted_iff need offer).mp hc,
        RuntimeBinding.accepted_graph_goal need offer hc,
        fun meaning auth => RuntimeBinding.accepted_meaning need offer meaning auth hc⟩
    | some why =>
      rw [hc] at hs
      cases hs

/-- Named instantiated cached-cut theorem through the pinned `RuntimeBinding.model`:
    any representative emitted under `withCache need cached` establishes
    `meaning need.goal` for the original uncached `need`. -/
theorem runtimeBinding_pinned_cached_meaning {n m : Nat}
    (need : RuntimeBinding.Need n m) (cached : List (Fin n))
    (offer rep : RuntimeBinding.Offer m)
    (meaning : Fin n → Prop) (auth : RuntimeBinding.Authority need meaning)
    (cacheSound : ∀ p ∈ cached,
      closure (RuntimeBinding.graph need) (RuntimeBinding.base need) p = true)
    (hsig : (toPinned (RuntimeBinding.model (RuntimeBinding.withCache need cached))).sigma offer =
      some rep) :
    meaning need.goal := by
  change RuntimeBinding.representative (RuntimeBinding.withCache need cached) offer = some rep at hsig
  unfold RuntimeBinding.representative at hsig
  cases hc : RuntimeBinding.cause (RuntimeBinding.withCache need cached) offer with
  | none =>
    exact RuntimeBinding.cached_acceptance_meaning need cached offer meaning auth cacheSound hc
  | some why =>
    rw [hc] at hsig
    cases hsig

/-- Externally defined tag-specific refusal predicates for `RuntimeBinding.Residue`. -/
def runtimeRefutes {n m : Nat} (need : RuntimeBinding.Need n m) :
    RuntimeBinding.Residue → RuntimeBinding.Offer m → Prop
  | .contextMismatch => fun offer => need.context ≠ offer.context
  | .identityCollision => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = false
  | .edgeMismatch => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = true ∧
      offer.order ≠ RuntimeBinding.encodedOrder need offer
  | .malformedClaim => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = true ∧
      offer.order = RuntimeBinding.encodedOrder need offer ∧
      RuntimeBinding.claimWellFormed offer = false
  | .formalRejected => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = true ∧
      offer.order = RuntimeBinding.encodedOrder need offer ∧
      RuntimeBinding.claimWellFormed offer = true ∧
      RuntimeBinding.formalCheck need offer = false
  | .runtimeRejected => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = true ∧
      offer.order = RuntimeBinding.encodedOrder need offer ∧
      RuntimeBinding.claimWellFormed offer = true ∧
      RuntimeBinding.formalCheck need offer = true ∧
      RuntimeBinding.replay need offer ≠ ""
  | .goalMissing => fun offer =>
      need.context = offer.context ∧ RuntimeBinding.identityCheck need = true ∧
      offer.order = RuntimeBinding.encodedOrder need offer ∧
      RuntimeBinding.claimWellFormed offer = true ∧
      RuntimeBinding.formalCheck need offer = true ∧
      RuntimeBinding.replay need offer = "" ∧
      RuntimeBinding.goalPresent need offer = false

theorem runtimeBinding_namedRefusalProfile {n m : Nat} (need : RuntimeBinding.Need n m) :
    NamedRefusalProfile (toPinned (RuntimeBinding.model need)) (runtimeRefutes need) where
  profile := runtimeBinding_pinned_profile need
  named_refusal := by
    intro offer r _ hrho
    change RuntimeBinding.cause need offer = some r at hrho
    unfold RuntimeBinding.cause at hrho
    by_cases hctx : need.context = offer.context
    · rw [if_pos hctx] at hrho
      cases hk : RuntimeBinding.identityCheck need with
      | false =>
        rw [hk] at hrho; simp at hrho; subst hrho; exact ⟨hctx, hk⟩
      | true =>
        rw [hk] at hrho; simp only [↓reduceIte] at hrho
        by_cases hord : offer.order = RuntimeBinding.encodedOrder need offer
        · rw [if_pos hord] at hrho
          cases hwf : RuntimeBinding.claimWellFormed offer with
          | false =>
            rw [hwf] at hrho; simp at hrho; subst hrho; exact ⟨hctx, hk, hord, hwf⟩
          | true =>
            rw [hwf] at hrho; simp only [↓reduceIte] at hrho
            cases hf : RuntimeBinding.formalCheck need offer with
            | false =>
              rw [hf] at hrho; simp at hrho; subst hrho; exact ⟨hctx, hk, hord, hwf, hf⟩
            | true =>
              rw [hf] at hrho; simp only [↓reduceIte] at hrho
              by_cases hrep : RuntimeBinding.replay need offer = ""
              · rw [if_pos hrep] at hrho
                cases hg : RuntimeBinding.goalPresent need offer with
                | false =>
                  rw [hg] at hrho; simp at hrho; subst hrho
                  exact ⟨hctx, hk, hord, hwf, hf, hrep, hg⟩
                | true =>
                  rw [hg] at hrho; cases hrho
              · rw [if_neg hrep] at hrho; cases hrho
                exact ⟨hctx, hk, hord, hwf, hf, hrep⟩
        · rw [if_neg hord] at hrho; cases hrho
          exact ⟨hctx, hk, hord⟩
    · rw [if_neg hctx] at hrho; cases hrho
      exact hctx

/-- Real positive, warm-cached, and residual witnesses for `RuntimeBinding.model`
    from `Compose0.RuntimeAcceptance` (running `Lib.Hyper.check`). -/
theorem runtimeBinding_real_witnesses :
    let M := toPinned (RuntimeBinding.model RuntimeAcceptance.need)
    let Mwarm := toPinned (RuntimeBinding.model RuntimeAcceptance.warmNeed)
    activeClass M RuntimeAcceptance.offer ∧
    M.admissible RuntimeAcceptance.offer = true ∧
    M.sigma RuntimeAcceptance.offer = some RuntimeAcceptance.offer ∧
    M.rho RuntimeAcceptance.offer = none ∧
    M.q ((runtimeBinding_sectionProfile RuntimeAcceptance.need).reify RuntimeAcceptance.offer) =
      RuntimeAcceptance.offer ∧
    runtimeRealizes RuntimeAcceptance.need RuntimeAcceptance.offer RuntimeAcceptance.offer ∧
    RuntimeAcceptance.meaning RuntimeAcceptance.need.goal ∧
    Mwarm.sigma RuntimeAcceptance.warmOffer = some RuntimeAcceptance.warmOffer ∧
    M.rho RuntimeAcceptance.forgedOffer = some .edgeMismatch ∧
    runtimeRefutes RuntimeAcceptance.need .edgeMismatch RuntimeAcceptance.forgedOffer ∧
    M.rho RuntimeAcceptance.warmOffer = some .formalRejected ∧
    runtimeRefutes RuntimeAcceptance.need .formalRejected RuntimeAcceptance.warmOffer ∧
    M.rho RuntimeAcceptance.wrongValueOffer = some .runtimeRejected ∧
    runtimeRefutes RuntimeAcceptance.need .runtimeRejected RuntimeAcceptance.wrongValueOffer := by
  have hfull := RuntimeAcceptance.full_accepted
  have hwarm := RuntimeAcceptance.cached_accepted
  have hforge := RuntimeAcceptance.unauthenticated_edge_refused
  have hmiss := RuntimeAcceptance.missing_internal_proof_refused
  have hwrong := RuntimeAcceptance.corrupted_value_adapter_refused
  have hsigFull : (toPinned (RuntimeBinding.model RuntimeAcceptance.need)).sigma
      RuntimeAcceptance.offer = some RuntimeAcceptance.offer := by
    change RuntimeBinding.representative RuntimeAcceptance.need RuntimeAcceptance.offer =
      some RuntimeAcceptance.offer
    simp [RuntimeBinding.representative, hfull]
  have hsigWarm : (toPinned (RuntimeBinding.model RuntimeAcceptance.warmNeed)).sigma
      RuntimeAcceptance.warmOffer = some RuntimeAcceptance.warmOffer := by
    change RuntimeBinding.representative RuntimeAcceptance.warmNeed RuntimeAcceptance.warmOffer =
      some RuntimeAcceptance.warmOffer
    simp [RuntimeBinding.representative, hwarm]
  have hreal := (runtimeBinding_realizesProfile RuntimeAcceptance.need).realizes_on_active
      RuntimeAcceptance.offer RuntimeAcceptance.offer ⟨RuntimeAcceptance.offer, rfl⟩ hsigFull
  have hcachedGoal : RuntimeAcceptance.meaning RuntimeAcceptance.need.goal :=
    runtimeBinding_pinned_cached_meaning
      RuntimeAcceptance.need RuntimeAcceptance.cached
      RuntimeAcceptance.warmOffer RuntimeAcceptance.warmOffer
      RuntimeAcceptance.meaning RuntimeAcceptance.arithmetic_authority
      RuntimeAcceptance.cache_was_derived hsigWarm
  refine ⟨⟨RuntimeAcceptance.offer, rfl⟩, ?_, hsigFull, hfull, rfl, hreal, hcachedGoal,
    hsigWarm, hforge, ?_, hmiss, ?_, hwrong, ?_⟩
  · change (RuntimeBinding.cause RuntimeAcceptance.need RuntimeAcceptance.offer).isNone = true
    rw [hfull]; rfl
  · exact (runtimeBinding_namedRefusalProfile RuntimeAcceptance.need).named_refusal
      RuntimeAcceptance.forgedOffer .edgeMismatch ⟨_, rfl⟩ hforge
  · exact (runtimeBinding_namedRefusalProfile RuntimeAcceptance.need).named_refusal
      RuntimeAcceptance.warmOffer .formalRejected ⟨_, rfl⟩ hmiss
  · exact (runtimeBinding_namedRefusalProfile RuntimeAcceptance.need).named_refusal
      RuntimeAcceptance.wrongValueOffer .runtimeRejected ⟨_, rfl⟩ hwrong

end NfCompose
