# benchmarks/langs — PERF-RECORD-0 r2: reference language columns

The reference columns of the version performance record
(`contracts/interfaces/PERF-RECORD-0.md` revision 2): the six suite
programs — rbtree, rbtree-ck, nqueens, cfold, deriv, binarytrees —
compiled and run under the record's rules (one t2d-standard-4 VM,
`taskset -c 3`, timecell median of five, whole-process wall, peak RSS,
code bytes) in every language the pinned third-party suites ship them in.

## Sources (vendored verbatim, unmodified)

- `src/koka/test/bench/{cpp,haskell,java,ocaml,swift}/` — the Perceus
  suite from `koka-lang/koka` commit `facb7932ce6871fdb063f762a304bd8238f35fba`
  (tag `v3.2.9`, the Koka column's own pin). Six programs per language;
  `java/rbtreeck.java` keeps its upstream name.
- `src/lean4/tests/bench/` — `binarytrees.lean`, `const_fold.lean` (the
  suite's cfold), `deriv.lean`, `rbmap.lean` (rbtree),
  `rbmap_checkpoint.lean` (rbtree-ck), with their `.args` and
  `.expected.out`, from `leanprover/lean4` tag `v4.14.0` commit
  `410fab7284703f41660ca2454218dcca9b2ec896`. The Lean column has no
  nqueens program (none in the pinned suite): an empty cell.
- Rust: `benchmarks/rust/{rbtree,rbtreeck,nqueens,binarytrees,cfold,deriv}.rs`
  already on main — the references PERF-PLAN used (rustc
  `-C opt-level=3 -C codegen-units=1`); not vendored again.

## Run

The VM job script is the untracked `bo-perflangs/job.sh` of the run
(fable's bo-inputs convention; its text is recorded in
`reports/perf-record/0.1/langs/<runtag>/job.txt`). Per VM:

```sh
remote-run --host gcp --class burst --shape timing \
  --mem 14336 --wall 10800 --wait 300 --who swe-koka-table-langs \
  --lock-class langs1 \
  --copy-back benchmarks/langs/state \
  <worktree> -- bash bo-perflangs/job.sh <runtag>
```

The job installs the pinned toolchains under `$HOME/.cache/perf-langs`
(versions in each run's `pins.txt`), compiles every (language, program)
pair, then measures serially: `timecell.c` from `benchmarks/koka/`,
5 reps on pinned core 3, `ulimit -s unlimited`, one value check per cell
(the program's printed numbers against the suite's canonical values).
Cells and raw reps land in `benchmarks/langs/state/<runtag>/cells/` and
are copied back. Two runs on two VMs; a cell differing by more than 10
percent between them is re-run.

`state/` is generated and untracked. Never commit a build output,
a toolchain, or a downloaded archive. closure_claim = 0.
