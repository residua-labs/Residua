# SPECS — the specification set

One row per specification the shipped artifacts depend on. Columns:
name, version, file, commit, sha256, status, governs. `commit` is the
provenance revision. Release-head digests bind the exported files.
Re-check every digest against the tag. FROZEN marks a file pinned by
content digest. STATED marks prose or a statement with no proof claim.
GATED marks a file whose mechanical gate can be reproduced at the tag.

name	version	file	commit	sha256	status	governs
S4	evalLF	lean/rsd-cert/Residua/Bootstrap/Semantics.lean	release-head	d7ce3845a9713f4de808ba0c2fa505d05051088d4dcb96b2f146ada801619864	FROZEN	the scm layer's semantics (evalLF / evalBoot); what `.scm`/`.rscm` programs mean
S5	r2	semantics/Lrc/Sem.rsd	release-head	d2eb7d8a4093183dcb52eb3cb06dff52c81c711f5c2b222ce9eec744ef8ff11e	FROZEN	the lambda-RC intermediate language (r2 text: the r2 datatype declarations live in lib/lrc/Ir.rsd; r1 q 05eceed6… was read at 8771db1e0 and is superseded)
S6	r2	semantics/Wasm0/Sem.rsd	release-head	74d2754c05220d1f3261bc1075d377070b368d6b80e13a345fb029ccf90f097b	FROZEN	the wasm0 instruction set of the committed seeds and of every emitted module
S7	rsx->scm	semantics/Rsx/Lower.rsd	release-head	012d93608327ded010edacf5f65c9f899faa455dbb453115fcd0265e6fe46aaa	STATED	the adequacy statement of the reference lowering rsx to scm ; no proof claimed
S7	lambda-RC->wasm0	semantics/Wasm0/Hop.rsd	release-head	141d72a2d306f26b805603339bb4cc145721a752151f1390b07e6512d6870835	STATED	the hop statement lambda-RC to wasm0 ; no proof claimed
S7	per-hop gate	gates/semalign/Check.rsd	release-head	eb653bba4331c85629be85d3ff043a4c52c7adb918e3ca6cf070a5dc6e15f6c0	GATED	the rscm-vs-evalLF differential gate over gates/semalign/CORPUS.tsv; METHOD.md records the protocol, rerun at the tag
S12	0.1	docs/LANGUAGE.md	release-head	67a004b0894d0a2e6aca55aa1107fcf102ee5283defdf3a7c98cd2af373c99e4	GATED	the fixed grammar: what the shipped rsdc front edge accepts and refuses; measured against the probe corpus (repository-side)
W	v2	docs/EMITTER.md	release-head	d216ddb556addb7d864ec8a6023fde1b81f8f816263db5b02fc4bb64e2754d2d	STATED	the RSCM wire format (the scm layer's binary form, `.rscm`); its `52 53 43 4d` + version header is emitted in `rsdc/Compile.rsd` and read in `rsc/rsc.rsd`
W	v2	lib/RscBase.rsd	release-head	cd15b546d48ea05561925fdb05df8cfbd7d6ade22301b5ce7cbcb492a9b68bf7	STATED	the calling convention and the wire op set the emitter writes and the loader reads (WIRE-SEQ-0 revision 2)
B	stage-14274	bootstrap/seed/stage-14274/README.md	release-head	64e6c4ca17c879f352b295dbb6e3f8c4c57284170b272f449db1b601a7df7a73	STATED	the [seed](GLOSSARY.md) format and the rebuild recipe with member verification and a mutation check on Linux x86-64 and macOS arm64
B	stage-14274	bootstrap/seed/stage-14274/SOURCE-MEMBERS-SHA256SUMS	release-head	add187a7e5e20b81bd747cbe557c25fd53cd350cee8a338e43a302e4ba96467b	STATED	the 58 source members used to cut the seeds
D	sha256	bootstrap/seed/stage-14274/SHA256SUMS	release-head	2395cc5a350d3d553cb48375ef58bda6172ce11fb7dcc04d741bbc9ec2844eb2	STATED	SHA-256 digests of the 0.41 seed pair and the source snapshots. Row Q gives the typed content-address format.

Q	v1	docs/QFORMAT.md	release-head	20e227e2ad302e9df7d36fb7dc43a4deeb0f11a2f7faa57fc8a312ba898a1daf	STATED	the typed content address: digest vs q, preimage grammar, kind registry v1, comparison rule
S10	class	semantics/Syntax/Class.rsd	release-head	ada9fd3a711d07c8d06c0efaac014e93584363151a8f0a3693c5dfc082c556dc	FROZEN	the grammar class the syntax engine is closed over (`SynSpec.Grammar`, `Parses`, `refParses` with soundness); acceptance evidence repository-side
E0–E4	r3	semantics/Effect/Judgment.lean	release-head	5a4a077475ea6faa72ab92c98e2fc2c57c90a461d6f6a503e63db75cd895aa82	FROZEN	the effect-boundary semantics: wire format, admission and seal judgments, conformance classifier, recorded transport (all 37 files of `semantics/Effect/` pinned per file in `release/SOURCE-ROLES.tsv`)

NF	4432a34	lean/nf-compose/pinned/MSTNecessityExecModelMWE.lean	release-head	3949bccb8b940250c130f4a1ee7dc16af237d46200fd90b9fb8607663ffb0758	FROZEN	the pinned `ExecModel` instance the MST-NF composition theorems are proved over (vendored from `github.com/residua-labs/MST-NF` @ `4432a34`, which holds the proofs)

Not in this set (own versions later): the rsx/R-CIC specs
(S1–S3), modules (S16.md), Lean IR (S22.md).

