-- provenance: ours (searched: lean/nf-compose/NfCompose/Axioms.lean, Round1Axioms.lean, Round2Axioms.lean)
import NfCompose.Bridge
import NfCompose.Capabilities
import NfCompose.IncrEntry
import NfCompose.Compose0Entry
import NfCompose.RccEntry
import Lean
import Lean.Util.CollectAxioms

/-! Complete transitive `#print axioms` and `collectAxioms` audit for Step-2 Layer-0
    declarations (`Bridge`, `Capabilities`, `incr.ImageScoped`, `IncrEntry`,
    `Compose0Entry`, `RccEntry`). -/

-- Bridge.lean
#print axioms NfCompose.ActiveAgrees.imageActive
#print axioms NfCompose.profile_to_pinned
#print axioms NfCompose.profile_of_pinned
#print axioms NfCompose.badStep_profile
#print axioms NfCompose.badStep_not_imageActive
#print axioms NfCompose.badStep_not_pinned

-- Capabilities.lean
#print axioms NfCompose.SectionProfile.admitted_has_section
#print axioms NfCompose.SectionProfile.sigma_injective_on_active
#print axioms NfCompose.RealizesProfile.admitted_realizes
#print axioms NfCompose.StrictGateProfile.admitted_rho_none
#print axioms NfCompose.StrictGateProfile.rho_some_inadmissible
#print axioms NfCompose.StrictGateProfile.rho_some_sigma_none
#print axioms NfCompose.prod_strictGate
#print axioms NfCompose.NamedRefusalProfile.inadmissible_has_named_refusal
#print axioms NfCompose.vacuousNoSigma_bare_implication
#print axioms NfCompose.vacuousNoSigma_no_sectionProfile

-- quench/lean/incr/ImageScoped.lean
#print axioms Residua.Incr.Node.imageScopedProfile
#print axioms Residua.Incr.Node.keyActive_iff_exists_args
#print axioms Residua.Incr.Node.keyActive_on_key
#print axioms Residua.Incr.Node.imageScoped_raw_observation
#print axioms Residua.Incr.Node.offImage_fuel_ne
#print axioms Residua.Incr.Node.offImage_bodyQ_ne

-- IncrEntry.lean (entry point + witnesses + controls A01-A03 + off-image)
#print axioms NfCompose.incr_imageScoped_activeAgrees
#print axioms NfCompose.incr_imageScoped_imageActive
#print axioms NfCompose.incr_imageScoped_pinned_profile
#print axioms NfCompose.incr_mstModel_imageActive
#print axioms NfCompose.incr_mstModel_pinned_profile
#print axioms NfCompose.incr_pinned_raw_observation
#print axioms NfCompose.incr_imageScoped_realizesProfile
#print axioms NfCompose.incr_mstModel_realizesProfile
#print axioms NfCompose.incr_imageScoped_namedRefusalProfile
#print axioms NfCompose.incr_real_positive_witnesses
#print axioms NfCompose.incr_real_bounded_overflow_witness
#print axioms NfCompose.control_A01_fuel_zero_admitted_exhausted_residue
#print axioms NfCompose.control_A01_refutes_strictGate
#print axioms NfCompose.control_A01_wrong_model_fails
#print axioms NfCompose.control_A02_other_fuel_outside_image
#print axioms NfCompose.control_A02_wrong_activeAgrees_and_total_eq_fail
#print axioms NfCompose.control_A03_constant_result_no_section
#print axioms NfCompose.control_A03_any_candidate_reify_fails
#print axioms NfCompose.control_offImage_wrapper_holds
#print axioms NfCompose.control_offImage_wrong_wrappers_fail

-- Compose0Entry.lean (CheckerNF.model + RuntimeBinding.model + real witnesses + control)
#print axioms NfCompose.checkerNF_activeAgrees
#print axioms NfCompose.checkerNF_imageActive
#print axioms NfCompose.checkerNF_pinned_profile
#print axioms NfCompose.checkerNF_atMostOneAdmit
#print axioms NfCompose.checkerNF_safety_profile
#print axioms NfCompose.checkerNF_sectionProfile
#print axioms NfCompose.checkerNF_strictGateProfile
#print axioms NfCompose.checkerNF_realizesProfile
#print axioms NfCompose.checkerNF_namedRefusalProfile
#print axioms NfCompose.checkerNF_real_witnesses
#print axioms NfCompose.wrongConstantTagChecker_satisfies_strictGate_fails_namedRefusal
#print axioms NfCompose.runtimeBinding_activeAgrees
#print axioms NfCompose.runtimeBinding_imageActive
#print axioms NfCompose.runtimeBinding_pinned_profile
#print axioms NfCompose.runtimeBinding_atMostOneAdmit
#print axioms NfCompose.runtimeBinding_safety_profile
#print axioms NfCompose.runtimeBinding_sectionProfile
#print axioms NfCompose.runtimeBinding_strictGateProfile
#print axioms NfCompose.runtimeBinding_realizesProfile
#print axioms NfCompose.runtimeBinding_pinned_cached_meaning
#print axioms NfCompose.runtimeBinding_namedRefusalProfile
#print axioms NfCompose.runtimeBinding_real_witnesses

-- RccEntry.lean
#print axioms NfCompose.rccKind_stepProfile
#print axioms NfCompose.rccKind_imageActive
#print axioms NfCompose.rccKind_pinned_profile
#print axioms NfCompose.rccComposite_imageActive
#print axioms NfCompose.rccComposite_pinned_profile_of_image
#print axioms NfCompose.rccToyWitnessFamily_image_active
#print axioms NfCompose.rccToyWitnessFamily_kind_pinned
#print axioms NfCompose.rccInactiveFamily_fails_image_active
#print axioms NfCompose.rccInactiveFamily_kind_not_pinned

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `NfCompose.Bridge, `NfCompose.Capabilities,
    `incr.ImageScoped, `NfCompose.IncrEntry,
    `NfCompose.Compose0Entry, `NfCompose.RccEntry]
  let mut audited : Std.HashMap Name Nat := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless targets.contains modName do continue
    if info.isUnsafe then continue
    audited := audited.insert modName (audited.getD modName 0 + 1)
    let axioms ← liftCoreM <| Lean.collectAxioms name
    for ax in axioms do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "FORBIDDEN_AXIOM {ax} in {name}"
  for modName in targets do
    let count := audited.getD modName 0
    if count == 0 then throwError "empty axiom audit for {modName}"
    logInfo m!"{modName}: audited {count} safe declarations"
