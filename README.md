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

## Releases

| Version | Date | Archive SHA-256 | Notes |
|---|---|---|---|
| [0.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1) | 2026-11-19 | `59d0956e…` | first public release: minimal self-bootstrapping closure |
| [0.1.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.1) | 2026-11-19 | `165690af…` | patch: performance record ships, attribution completed |
| [0.1.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.2) | 2026-11-19 | `a3185221…` | patch: benchmark and differential test suites shipped |
| [0.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.2) | 2026-11-20 | `151bfd4f…` | q format v1, syntax engine, effect semantics |
| [0.3](https://github.com/residua-labs/Residua/releases/tag/rsd-0.3) | 2026-11-24 | `b07ae731…` | rsd build tool, UInt64, recut seed, restored suites, open-source docs |
| [0.4](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4) | 2026-11-25 | `d25d1c17…` | modules, Proc file/CLI I/O, Float (binary64), app04 example, smaller/faster seed, Apache-2.0 map |
| [0.41](https://github.com/residua-labs/Residua/releases/tag/rsd-0.41) | 2026-11-30 | `10cacce4…` | process entry point closed, numeric command-line arguments by declared type, Linux and macOS suite measurements |
| [0.42](https://github.com/residua-labs/Residua/releases/tag/rsd-0.42) | 2026-12-01 | `6e053e4d…` | R-CIC kernel premise closed: the kernel built by the chain admits every definition and explicit-term proof of the chain's own sources |
| [0.43](https://github.com/residua-labs/Residua/tree/rsd-0.43) | 2026-12-07 | [`d4f3086f5a110da01bc9e6ae14cc614e10f2e933a5a019fa38a1859d5ab0fdd3`](release/artifacts/0.43/rsd-src.tar) | [Release notes](release/notes/0.43.md) |

Full history: [CHANGELOG.md](CHANGELOG.md).
