# VERIFY-RELEASE — checking a release archive

What a reader or automated agent can check with only the release files,
`sha256sum` (`shasum -a 256` on macOS), `cmp`, `tar`, `sed`, `awk`,
`grep` and `diff` — plus a C11 toolchain and `curl` for the full
bootstrap and example run. All digests below are SHA-256 (FIPS 180-4).

The shipped digest tables under `bootstrap/seed/stage-14274/` are:
- `SHA256SUMS` — the two committed [seed](GLOSSARY.md) modules and the two whole-module source snapshots
- `SOURCE-MEMBERS-SHA256SUMS` — the compiler source members at the time this seed was cut (0.4.2); the files under `lib/`, `rsc/` and `rsdc/` have moved on since, so the list describes the two snapshots in `sources/` (section 3), not those files
- `SEED-HOST-SHA256SUMS` — the C11 host bridge `seed-host.c`
- `REBUILT-SHA256SUMS` — the recipe's four rebuilt outputs (`rsdc.rscm`, `rsc.rscm`, `rsdc.wasm`, `rsc.wasm`)
- `WASMTIME-SHA256SUMS` and `BINARYEN-SHA256SUMS` — the pinned runtime and `wasm-opt` archives downloaded by the recipe
- `CUT.tsv` — cut identity, both entry ordinals, construction word `14274` and seed digests

Specification digests are listed in `docs/SPECS.md`, and the typed
content-address checks ship under `release/checks/qformat/`.

## 1. Archive digest and extraction

The archive's SHA-256 travels beside it:

```sh
sha256sum -c rsd-src.tar.sha256    # macOS: shasum -a 256 -c rsd-src.tar.sha256
```

The archive writes its members at the top level (`bootstrap/`,
`release/`, `lib/`, `glue/`, `examples/`, `rsdc/`, `rsc/`, …) with no
leading directory. Extract into a fresh directory outside any `.git`
tree:

```sh
mkdir rsd-src && tar -xf rsd-src.tar -C rsd-src && cd rsd-src
```

All remaining commands run at this extraction root. Cross-check the
member list against the `release-source-archive` rows in
`release/BUILD-INPUTS.tsv`. The `rsd-0.4` rows in
`release/PRIOR-SHIP-SETS.tsv` should all appear in the archive inventory.

```sh
work=$(mktemp -d)
awk -F'\t' '$1 == "release-source-archive" { print $2 }' \
    release/BUILD-INPUTS.tsv \
  | LC_ALL=C sort > "$work/archive.want"
tar -tf ../rsd-src.tar | sed '\|/$|d' | LC_ALL=C sort > "$work/archive.have"
diff "$work/archive.want" "$work/archive.have"
awk -F'\t' '$1 == "rsd-0.4" { print $2 }' release/PRIOR-SHIP-SETS.tsv \
  | LC_ALL=C sort > "$work/prior.want"
test "$(wc -l < "$work/prior.want" | tr -d ' ')" = 639
LC_ALL=C comm -23 "$work/prior.want" "$work/archive.have" > "$work/prior.missing"
test ! -s "$work/prior.missing"
```

## 2. Seed and host digests

```sh
( cd bootstrap/seed/stage-14274 && sha256sum -c SHA256SUMS )
sha256sum -c bootstrap/seed/stage-14274/SEED-HOST-SHA256SUMS
```

Expected: every line `OK`. The four seed and snapshot digests are
listed in `SHA256SUMS`. The host digest is listed in
`SEED-HOST-SHA256SUMS`.

Until 0.4.5 this section also checked `SOURCE-MEMBERS-SHA256SUMS`
against the files of the archive. That check fails since 0.4.3, because
those files have changed and the seed has not. The sources that the seed
rebuilds are the two snapshots covered by `SHA256SUMS`; section 3
compares the member list with them.

The compiler in `bootstrap/seed/rsx/` has its own check: the first part
of the quick start in the `README.md` lets it compile its own closure
and compares the result with the shipped module byte for byte.

### What changed in the 0.4 seed host

`lib/RscBase.rsd` emits an immutable `__heap_base` WebAssembly global
above closed static objects in the data segment when that segment is
present. That segment starts at address `65536`. The
`seed-host.c` reads and validates `__heap_base` before writing input,
using that address for capacity, the initial allocation cursor and
live-byte counters; modules without `__heap_base` retain base `65536`.

## 3. Member-to-bundle assembly

The recipe compiles `bootstrap/seed/stage-14274/sources/{rsdc,rsc}.rsd`.
Each bundle section is wrapped in `RscSourceModule_<member sha256>`
markers matching `SOURCE-MEMBERS-SHA256SUMS`. The common `lib/Tarjan.rsd`
member occurs in both bundles:

```sh
d=bootstrap/seed/stage-14274
awk '{ print $1 }' "$d/SOURCE-MEMBERS-SHA256SUMS" | sort > /tmp/members.want
cat "$d/sources/rsdc.rsd" "$d/sources/rsc.rsd" \
  | grep -o 'RscSourceModule_[0-9a-f]\{64\}' \
  | sed 's/.*RscSourceModule_//' | sort -u > /tmp/members.have
diff /tmp/members.want /tmp/members.have    # expect: no output
```

## 4. Seed reproduction and measured 0.4 timings

Run the recipe in `bootstrap/seed/stage-14274/README.md` under
`env -i PATH=/usr/bin:/bin bash --noprofile --norc` on Linux x86-64 or
macOS arm64. It fetches pinned `wasmtime` v50.0.1 and `binaryen`
`version_133` (`wasm-opt --translate-to-exnref`), verifies their SHA-256
pins, compiles `seed-host.c`, rebuilds both compilers in Wasm, checks
all four `REBUILT-SHA256SUMS` digests, compares the Wasm outputs byte
for byte, and verifies refusal of a 1-byte seed mutation before compiler
execution.

Measured 0.4 clean-archive acceptance runs:
- **Linux x86-64**: compiler rebuild `105 s`, full recipe including
  `examples/app04` compilation and 16 verification cases `193 s`, peak
  process RSS `5,978,144 KiB`, 4/4 seed comparisons, 16/16 `app04` cases.
- **macOS arm64**: compiler rebuild `191 s`, full recipe `337 s`, peak
  process RSS `6,058,592 KiB`, 4/4 seed comparisons, 16/16 `app04` cases.

## 5. End-to-end program compilation and execution (`examples/app04`)

Using the Quick start commands in [`README.md`](../README.md), the
rebuilt compilers and the C11 `Proc` host (`glue/host/procwt.c`) compile
and run the three-module CLI `examples/app04/{Stats,Table,Main}.rsd`
(with `lib/Proc{Bytes,,9}.rsd` and `glue/std/{Str,Proc,Args,Files}.rsd`):
- `rsdc` discovers `main` dynamically (`f151`) via `\0RSDC-ENTRIES\n`;
- `rsdc` and `rsc` emit deterministic `app04.rscm` and `app04.wasm`;
- `procwt` executes `app04.wasm`, reading an input file of floating-point
  numbers, computing `count`, `min`, `max`, `mean` and population
  `variance` with `Float`, and writing a formatted `String` summary
  table to an output file (verified across 16 cases up to 100,000 lines
  against stock Lean 4.14.0).

## 6. RSCM header and further checkable surfaces

- **RSCM v1 header**: `od -A x -t x1 -N 5 "$out/rebuilt/rsc.rscm"`
  prints `52 53 43 4d 01` (`RSCM` + version `1`).
- **Typed content address ([q](GLOSSARY.md) format v1)**:
  `release/checks/qformat/README.md` recomputes six published vectors
  and two negative controls against `release/checks/qformat/VECTORS.tsv`
  using `printf` and `sha256sum`.
- **`rsd` tool planted-row checks**: `release/checks/rsd-tool/README.md`
  runs under stock Lean 4.14.0 where a Lean toolchain is installed.

## 7. Open limits

See `release/GAPS.tsv` for what is not runnable from this archive alone:
building `rsd`'s full native compiler worker without repository-side
`.lean` glue, `lake build` on `lean/nf-compose/` without `../hyper`,
`semantics/Effect/AdmissionNF.lean`'s repository-side imports, separate
`RMOD1` compilation of cross-module `Proc`/`Float` programs in a C-only
shell without `import` stripping, and proof checking (`R-CIC`).
