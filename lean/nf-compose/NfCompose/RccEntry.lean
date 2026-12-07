-- provenance: ours (searched: lean/hyper/algorithms/ResiduaConfluxMSTNFComposition.lean, lean/hyper/Round2/MSTNF*.lean, lean/nf-compose/NfCompose/Dispatch.lean)
import NfCompose.Bridge
import NfCompose.Capabilities
import NfCompose.Dispatch
import Round2.MSTNF
import Round2.MSTNFWitnesses
import Round2.Authority

/-!
RCC `ProfileFamily` per-kind conversion and consumer audit (`MSTNF-LAYERS-0` §11.3).

1. **Per-kind conversion under image activity:**
   `rccKindStepModel F k := ProfileFamily.componentModel F k` converts each role
   `k : ProfileKind` of `F : ProfileFamily` into `StepExecModel.Model` (`Step0`).
   Under the one-way image hypothesis `∀ k x, F.active k (F.q k x) = true`,
   `ImageActive (rccKindStepModel F k)` holds and `Bridge.profile_to_pinned`
   yields `hasMSTNFProfile (toPinned (rccKindStepModel F k))` (and likewise for
   `ProfileFamily.compositeModel F`, weakening `Dispatch.compositeProfile_pinned`'s
   two-way `ActiveAgrees` premise).
2. **Non-redundancy of `∀ k x, F.active k (F.q k x) = true`:**
   `Round2.Authority.inactiveFamily` (`Round2/Authority.lean:95-103`) is a valid
   `ProfileFamily` with `active := false`, `admissible := false`, `rho := none`,
   `sigma := none`; it violates `∀ k x, F.active k (F.q k x) = true` and every
   per-kind pinned projection fails `hasMSTNFProfile`.
3. **Consumer census & decision (`origin/main` at `9c812984ba`):**
   `ResiduaConfluxMSTNFComposition.lean:15-17` is explicitly parametric. Exhaustive
   search of `origin/main` finds only two `ProfileFamily` values:
   - `Round2.MSTNFWitnesses.family` (`Round2/MSTNFWitnesses.lean:16-41`), a
     `Bool`/`Unit` toy across all five `ProfileKind`s; and
   - `Round2.Authority.inactiveFamily` (`Round2/Authority.lean:95-103`), the
     `active = false` counterexample.
   Zero concrete inhabitants exist on `origin/main` for `Round2.AdmissionGraph.Pinned`,
   `SeamInterface`, or `ResiduaLiveBinding`, and zero production/runtime consumers
   use `ProfileFamily`. Therefore, per `MSTNF-LAYERS-0` §11.3 ("and one real
   inhabited family that has a consumer. The unit names that family, or drops
   the RCC entry point with the reason"), the per-kind conversion theorem is
   proved below, while RCC `ProfileFamily` is **dropped as a claimed real-consumer
   entry point** rather than counting the `Bool`/`Unit` toy `MSTNFWitnesses.family`
   as a real consumer.
-/

namespace NfCompose

open MSTNecessityExecModelMWE
open Residua.RCC.StepExecModel
open Residua.Conflux.MSTNFComposition

/-- Per-kind conversion from `ProfileFamily` to `StepExecModel.Model` (`Step0`). -/
abbrev rccKindStepModel (F : ProfileFamily) (k : ProfileKind) : Step0 :=
  ProfileFamily.componentModel F k

theorem rccKind_stepProfile (F : ProfileFamily) (k : ProfileKind) :
    Profile (rccKindStepModel F k) :=
  ProfileFamily.componentProfile F k

/-- Under `∀ k x, F.active k (F.q k x) = true`, every per-kind model satisfies `ImageActive`. -/
theorem rccKind_imageActive (F : ProfileFamily)
    (h : ∀ (k : ProfileKind) (x : F.Raw k), F.active k (F.q k x) = true)
    (k : ProfileKind) :
    ImageActive (rccKindStepModel F k) := by
  rintro c ⟨x, rfl⟩
  exact h k x

/-- Per-kind pinned MST-NF profile transported via `Bridge.profile_to_pinned`. -/
theorem rccKind_pinned_profile (F : ProfileFamily)
    (h : ∀ (k : ProfileKind) (x : F.Raw k), F.active k (F.q k x) = true)
    (k : ProfileKind) :
    hasMSTNFProfile (toPinned (rccKindStepModel F k)) :=
  profile_to_pinned (rccKind_stepProfile F k) (rccKind_imageActive F h k)

/-- Composite pinned MST-NF profile under the same one-way image hypothesis. -/
theorem rccComposite_imageActive (F : ProfileFamily)
    (h : ∀ (k : ProfileKind) (x : F.Raw k), F.active k (F.q k x) = true) :
    ImageActive (ProfileFamily.compositeModel F) := by
  rintro ⟨k, c⟩ ⟨⟨k', x⟩, hq⟩
  have hk : k' = k := congrArg Sigma.fst hq
  cases hk
  have hc : F.q k x = c := sigma_eq_snd hq
  cases hc
  exact h k x

theorem rccComposite_pinned_profile_of_image (F : ProfileFamily)
    (h : ∀ (k : ProfileKind) (x : F.Raw k), F.active k (F.q k x) = true) :
    hasMSTNFProfile (toPinned (ProfileFamily.compositeModel F)) :=
  profile_to_pinned (ProfileFamily.compositeProfile F) (rccComposite_imageActive F h)

/-- Logical consistency of the hypothesis on `Round2.MSTNFWitnesses.family`
    (recorded strictly as a `Bool`/`Unit` algebraic witness, NOT a consumer entry point). -/
theorem rccToyWitnessFamily_image_active :
    ∀ (k : ProfileKind) (x : Round2.MSTNFWitnesses.family.Raw k),
      Round2.MSTNFWitnesses.family.active k (Round2.MSTNFWitnesses.family.q k x) = true :=
  fun _ _ => rfl

theorem rccToyWitnessFamily_kind_pinned (k : ProfileKind) :
    hasMSTNFProfile (toPinned (rccKindStepModel Round2.MSTNFWitnesses.family k)) :=
  rccKind_pinned_profile Round2.MSTNFWitnesses.family rccToyWitnessFamily_image_active k

/-- Non-redundancy control: `Round2.Authority.inactiveFamily` is a valid
    `ProfileFamily` that fails `∀ k x, F.active k (F.q k x) = true`, and every
    per-kind pinned model fails `hasMSTNFProfile`. -/
theorem rccInactiveFamily_fails_image_active :
    ¬ (∀ (k : ProfileKind) (x : Round2.Authority.inactiveFamily.Raw k),
        Round2.Authority.inactiveFamily.active k
          (Round2.Authority.inactiveFamily.q k x) = true) := by
  intro h
  have hfalse : Round2.Authority.inactiveFamily.active .task
      (Round2.Authority.inactiveFamily.q .task false) = true := h .task false
  cases hfalse

theorem rccInactiveFamily_kind_not_pinned (k : ProfileKind) :
    ¬ hasMSTNFProfile (toPinned (rccKindStepModel Round2.Authority.inactiveFamily k)) := by
  intro h
  have hact : activeClass (toPinned (rccKindStepModel Round2.Authority.inactiveFamily k)) false :=
    ⟨false, rfl⟩
  exact h.2.2.1 false hact rfl rfl

end NfCompose
