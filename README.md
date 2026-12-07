# residua

residua is the `rsd` programming toolchain: checked `.rsd` sources, a
content-addressed build cache, and a compiler chain that can execute the same
program through its portable runtime or through the Bend-2-style CPU/GPU
backend.

## GPU and parallel CPU execution

One command emits the Bend-target C, compiles it, and runs it:

```sh
raisin gpu run metal benchmarks/bend/gameoflife.rsd gameoflife 0,1
# prints: 801430971
```

Replace `metal` with `seq` for one CPU thread or `par` for parallel CPU
execution:

```sh
raisin gpu run seq benchmarks/bend/gameoflife.rsd gameoflife 0,1
raisin gpu run par benchmarks/bend/gameoflife.rsd gameoflife 0,1
```

The three modes use these runtime configurations:

| mode | compile step | run flags |
| --- | --- | --- |
| `seq` | `cc -std=c11 -O3` when `cc` is Clang, otherwise `clang` | `+RTS --threads 1 --gpu off` |
| `par` | `cc -std=c11 -O3` when `cc` is Clang, otherwise `clang` | `+RTS --threads 32 --gpu off` |
| `metal` | `clang` with the Metal and Foundation frameworks on macOS | `+RTS --gpu 2GB` |

The source is standalone (no imports), the entry is its function name, and the
comma-separated values are compile-time arguments. Generated C and binaries
are reused by the q of their input closure under the store. Missing compilers,
missing runtime files, unavailable Metal, malformed arguments and absent
entries are named refusals rather than crashes.

See `docs/user/COMMANDS.md` for the full command reference and
`benchmarks/bend/` for the thirteen measured example programs.

## Status

rsd 0.43 records the closure of `rcic_corpora`. [Release notes](release/notes/0.43.md).
