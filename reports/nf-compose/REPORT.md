# nf-compose

Card: MST-NF composition against the pinned `ExecModel`.
Seat: grok-nfcompose. Date: 2026-11-21.

closure_claim is not written into `gaps/cc.tsv` (that path is not this seat's).
The closure counter for this card is named `grok-nfcompose.txt`.
No `proto/check` family for this card was found under `contracts/`.

## Recipe

```
cd lean/nf-compose && lake build
```

Host command:

```
remote-run --host auto --class lean --wall 120 --wait 150 --name nfcompose-r8 -- sh -c 'cd lean/nf-compose && lake build'
```

Accepting run: job `nfcompose-r8-20261121-104745-49879`, host mini, rc=0.
HEAD at the run: `57a1c7d0b17158041b811c2fcb1592bf73f8e4d2` (fast-forward of origin/main).
The tree was dirty with `lean/nf-compose/` and `reports/nf-compose/`.
Gate: class=lean, outcome=ok, wall=5s, peak=143MiB, budget=4096MiB.
Local round_wall=99s.
Toolchain: `leanprover/lean4:v4.14.0`.
`pinSha` is an `extraDepTarget`. A mismatch of the vendored pin fails the build.

Earlier green run of the same Lean sources, before the fast-forward:
job `nfcompose-r7-20261121-104457-21506`, HEAD `e8f3002cac0fbb85f9ca9d5afa5c109ec86e9bd3`, rc=0, gate wall=4s, peak=138MiB.
`git diff --stat e8f3002cac 57a1c7d0b1 -- lean/hyper/algorithms/ResiduaRCCStepExecModel.lean lean/hyper/algorithms/ResiduaConfluxMSTNFComposition.lean lean/hyper/algorithms/ResiduaRCCFormalCore.lean` is empty.

## Pin

residua-labs/MST-NF `4432a34a62fade06d98e33b29b13b18e57604f9b`.
File: `lean/nf-compose/pinned/MSTNecessityExecModelMWE.lean`.
sha256 `3949bccb8b940250c130f4a1ee7dc16af237d46200fd90b9fb8607663ffb0758`.
Import path: `MSTNecessityExecModelMWE`. The proofs do not restate `ExecModel`.

## Theorems

Bridge (`NfCompose/Bridge.lean`):

- `profile_to_pinned` : Step `Profile` plus `ActiveAgrees` (`active c = true ↔ activeClass`) gives `hasMSTNFProfile` of `toPinned`.
- `profile_of_pinned` : the other direction. The Bool decider is an argument.
- `badStep_profile` and `badStep_not_pinned` : a Step `Profile` whose `active` is false on the one class in the image of `q` is not a pinned profile. `#guard` on `badStep.active`, `badStep.admissible`, `badStepRho`, `badStepClass`.

Sum (`NfCompose/Sum.lean`, `NfCompose/Dispatch.lean`):

- `sum_profile` : `hasMSTNFProfile` of the tagged `Sigma` sum, from the component profiles, no extra hypothesis.
- `sum_active_iff`.
- `compositeProfile_pinned` : `ProfileFamily.compositeProfile` transported by `profile_to_pinned`, hypothesis `ActiveAgrees` per component.
- `dispatch_q`, `dispatch_evalRaw`, `dispatch_evalClass`, `dispatch_admissible`, `dispatch_rho`, `dispatch_sigma` : `rfl`. `toPinned` of `compositeModel` is `sumModel` of the pinned components.

Sequential (`NfCompose/Seq.lean`):

- `seq_profile` : stage 2's raw is `feed : M1.Rep → M2.Raw` (a function of stage 1's representative). No extra hypothesis. A refusal is tagged `.stage1` or `.stage2`.
- `seqObserve_profile` : a raw observation `M1.Raw → M2.Raw` needs `RespectsClasses` (a `classRaw` such that `M2.q (observe r) = M2.q (classRaw (M1.q r))`). That is the extra hypothesis for item 3.
- `observe_does_not_factor`, `observe_no_respects`, with `observeM1_profile` and `observeM2_profile` : both profiles hold, two raws share a class, and no class-indexed observation agrees. `#guard` on `observeClass`, `ORaw.a ≠ ORaw.b`, `observeEval`, `observeImageClass`.

Product (`NfCompose/Prod.lean`):

- `prod_profile` : both must admit. A single refusal keeps that stage's residue. Both refusals keep both residues (`.both`). No extra hypothesis.
- `prod_active_iff`.

`AtMostOneAdmit` (`NfCompose/AtMostOne.lean`), three settlements:

- Sum is equivalent to every component (`sum_atMost_iff`). `two_sum_profile` holds and `two_sum_not_atMost` : `admitPoint` beside the pin's `witnessModel`. `#guard` on `twoSumClass .primary = twoSumClass .duplicate = .canonical` and the sum admissible bit.
- Sequential: stage 1 is enough (`seq_atMost_of_stage1`). Stage 2 is not (`seq_stage2_collision_stays`, source `witnessModel_not_atMostOneAdmit`). The converse fails when stage 2 refuses the collided class (`seq_stage1_collision_blocked`).
- Product: both are enough (`prod_atMost`). One is not, when the other admits nothing (`prod_atMost_while_left_fails`).

## Axioms

`#print axioms` from `NfCompose/Axioms.lean` in job `nfcompose-r8-20261121-104745-49879`.
Union: `{propext}`. Inside `{propext, Quot.sound}`.
`Quot.sound`, `Classical.choice`, `funext`, and `sorryAx` do not appear.

No axioms: `profile_to_pinned`, `profile_of_pinned`, `badStep_not_pinned`, `sum_active_iff`, `prod_active_iff`, `sum_atMost_iff`, `two_sum_not_atMost`, `composite_active_agrees`, `dispatch_q`, `dispatch_evalRaw`, `dispatch_evalClass`, `dispatch_admissible`, `dispatch_rho`, `dispatch_sigma`.

`propext` only: `badStep_profile`, `sum_profile`, `seq_profile`, `seqObserve_profile`, `observe_does_not_factor`, `observe_no_respects`, `observeM1_profile`, `observeM2_profile`, `prod_profile`, `seq_atMost_of_stage1`, `prod_atMost`, `seq_stage2_collision_stays`, `seq_stage1_collision_blocked`, `prod_atMost_while_left_fails`, `two_sum_profile`, `compositeProfile_pinned`.

## Not checked

- No `proto/check` collector was run. No family name for this card is in `contracts/`.
- `gaps/cc.tsv` row `nf_composition_overclaimed` was not edited.
- `semantics/Effect/AdmissionNF.lean` on this head is a monitor instance of the pinned `ExecModel`. It is not a composition theorem and was not used.
- Jig was not run.
- The root lakefile does not build this package. compose0 is the same shape: a standalone package.
