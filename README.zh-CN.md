# Residua

[English](README.md) | 中文

Residua 是一个可以逐字节核对自身构建的编译器：提交的 WebAssembly [seed](docs/GLOSSARY.zh-CN.md) 只需 C 编译器就能从源码重建工具链，每个产物按其内容哈希寻址，而非按生产者署名。

它存在的原因：可验证软件真正昂贵的部分不是检查，而是信任工具链。署着生产者名或编译器版本号的结果，在互不信任的各方之间无法安全地比较与复用。内容寻址加上经 seed 验证的工具链，把这些假设去掉。

更长远的设计是一门语言：程序与证明是同一依赖类型论中的项；本版本交付的是该设计的编译与命令行/文件执行部分，以及由同一条链编译出的证明检查内核（R-CIC）。

## 状态

rsd 0.4.6 带来 0.4.3 以来的第一个新编译器。它修复了此前每个版本都有的一处错误编译；它与编译出它的闭包一同发布，因此只需一个 C 编译器就能重建自己。由同一源码构建的原生命令行编译器（归档中没有它的构建产物）在比较的 26177 行基本数据中，有 26177 行与官方 Lean `4.14.0` 结果相同。在这些行之外，已知有七个操作会给出错误结果且没有任何提示，发布说明逐一列出。[发布说明](release/notes/0.4.6.zh-CN.md)。

## 快速开始

下面两次运行只需要本归档、一个 C 编译器和网络。第一次，本版本的编译器重建它自己；第二次，较早的 seed 重建读取 `.rsd` 文本的两个编译器，并用它们编译一个命令行程序。两者都不需要 Lean、Node、Python 或 OCaml。

在任意非 `.git` 目录下校验并解压源码归档：

```sh
sha256sum -c rsd-src.tar.sha256       # macOS：shasum -a 256 -c rsd-src.tar.sha256
mkdir rsd-src && tar -xf rsd-src.tar -C rsd-src && cd rsd-src
```

### 编译器从自己的闭包重建自己

`bootstrap/seed/rsx/` 以编译器所编译的形式存放编译器自身：全部定义的内核项（`n_stripped.rsxb2`）、说明这些定义如何执行的绑定（`n_bindings.rsxb2`），以及按内容指明这两个文件的回执（`w11.receipt`）。三者合称它的闭包。旁边是编译器由这个闭包产出的 WebAssembly 模块（`SELF1.wasm.gz`；`SELF1.abi` 描述其入口）。脚本让该模块再次编译这个闭包，并把新模块与随附模块逐字节比较。

需要 C11 编译器（`cc`）、POSIX `sh`、`curl`、`grep`、`cmp`、`gzip`、`tar`（支持 `xz`），以及 `sha256sum` 或 `shasum`。C 编译器只用来编译把模块载入 Wasmtime 的宿主程序。重建在 Linux x86-64 上用时 `1,389 s`、内存 `3.6 GiB`。在 macOS arm64 上重建得到同一个模块；我们没有在空闲的机器上记录它的用时。其中几乎全部是编译时间，编译结束之前不会打印任何内容。

在解压后的归档根目录以干净环境（`env -i PATH=/usr/bin:/bin /bin/sh -eu`）运行：

```sh
set -eu
export LC_ALL=C
pins=$PWD/bootstrap/seed/stage-14274
out=$PWD/out/self-run
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) sdk=wasmtime-v50.0.1-x86_64-linux-c-api; LDL=-ldl ;;
    Darwin-arm64) sdk=wasmtime-v50.0.1-aarch64-macos-c-api; LDL= ;;
    *) printf 'unsupported host: %s\n' "$(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
mkdir -p "$out/tools" "$out/seed"
command -v sha256sum > /dev/null || {
    printf '#!/bin/sh\nexec shasum -a 256 "$@"\n' > "$out/tools/sha256sum"
    chmod +x "$out/tools/sha256sum"
    PATH=$PATH:$out/tools
}

# 1. 下载固定版本的 Wasmtime，编译 C 宿主
[ -f "$out/tools/$sdk.tar.xz" ] || curl -fsSL --retry 3 -o "$out/tools/$sdk.tar.xz" \
    "https://github.com/bytecodealliance/wasmtime/releases/download/v50.0.1/$sdk.tar.xz"
grep " $sdk.tar.xz\$" "$pins/WASMTIME-SHA256SUMS" > "$out/tools/pin"
( cd "$out/tools" && sha256sum -c pin && tar -xf "$sdk.tar.xz" )
cc -O0 -std=c11 -I "$out/tools/$sdk/include" reports/frontend-boot/SeedWasmtime.c \
    "$out/tools/$sdk/lib/libwasmtime.a" -lpthread -lm $LDL -o "$out/runner"

# 2. 把编译器解压到它的闭包旁边
for f in SELF1.abi n_stripped.rsxb2 n_bindings.rsxb2 w11.receipt; do
    cp "bootstrap/seed/rsx/$f" "$out/seed/$f"
done
gzip -dc bootstrap/seed/rsx/SELF1.wasm.gz > "$out/seed/SELF1.wasm"

# 3. 编译器编译自己的闭包，并逐字节比较结果
sh reports/rsx-entry/seed-rsx-entry.recipe rebuild "$out/runner" "$out/seed" "$out/rebuilt"
cat "$out/rebuilt/self.log" "$out/rebuilt/inputs-products.sha256"
```

两个模块相同时，运行打印 `seed_rsx_entry fixpoint=1`；不同时以 `seed_rsx_entry_refusal=rebuild_byte_difference` 停止。最后几行是摘要，`SELF1.wasm` 与 `SELF2.wasm` 的摘要都是 `f307ccf44f2c976ba535ac65545a7cf6459b84d1f95139a7c49051231f579995`。要再运行一次，先删除 `out/self-run/rebuilt`。

这说明归档中的模块正是编译器由自己的闭包得到的结果，并不说明闭包本身正确。在本归档中，闭包是编译器的权威形式；`lib/lrc/`、`semantics/Rsx/` 和 `reports/rsx-lrc/` 下的 `.rsd` 与 `.lean` 文件是产生它的文本。

### 读取文本的编译器与 `examples/app04`

需要 C11 编译器（`cc`）、POSIX `sh`、`awk`、`curl`、`tar`（支持 `xz`）及 `sha256sum`（macOS 为 `shasum -a 256`）。不需要 Lean、Node、Python 或 OCaml。0.4 版的快速开始在 Linux x86-64 上用时约 `193 s`，在 macOS arm64 上用时约 `337 s`。

这份 seed 自 0.4.2 起随附，内容未变。切出它的源码是 `bootstrap/seed/stage-14274/sources/` 中的两个文件，由 `SHA256SUMS` 覆盖。`lib/`、`rsc/` 和 `rsdc/` 下的文件在那之后已经改动，因此成员清单 `SOURCE-MEMBERS-SHA256SUMS` 不再描述它们，脚本也不再检查它。这份 seed 也不含本版本的修复，见[发布说明](release/notes/0.4.6.zh-CN.md)。

在解压后的归档根目录以干净环境（`env -i PATH=/usr/bin:/bin /bin/sh -eu`）运行以下脚本，从 seed 重建 `rsdc` 与 `rsc`、核对逐字节不动点，并编译与运行 `examples/app04`：

```sh
set -eu
export LC_ALL=C
seed=$PWD/bootstrap/seed/stage-14274
out=$PWD/out/app04-run
platform=$(uname -s)-$(uname -m)
case "$platform" in
    Linux-x86_64)
        SHASUM=sha256sum
        binaryen_tar=binaryen-version_133-x86_64-linux.tar.gz
        wasmtime_tar=wasmtime-v50.0.1-x86_64-linux-c-api.tar.xz
        LDL=-ldl ;;
    Darwin-arm64)
        SHASUM="shasum -a 256"
        binaryen_tar=binaryen-version_133-arm64-macos.tar.gz
        wasmtime_tar=wasmtime-v50.0.1-aarch64-macos-c-api.tar.xz
        LDL= ;;
    *) printf 'unsupported host: %s\n' "$platform" >&2; exit 1 ;;
esac

mkdir -p "$out/tools" "$out/translated" "$out/rebuilt" "$out/app"
( cd "$seed" && $SHASUM -c SHA256SUMS )
$SHASUM -c "$seed/SEED-HOST-SHA256SUMS"

[ -f "$out/tools/$binaryen_tar" ] || curl -fsSL --retry 3 -o "$out/tools/$binaryen_tar" \
    "https://github.com/WebAssembly/binaryen/releases/download/version_133/$binaryen_tar"
[ -f "$out/tools/$wasmtime_tar" ] || curl -fsSL --retry 3 -o "$out/tools/$wasmtime_tar" \
    "https://github.com/bytecodealliance/wasmtime/releases/download/v50.0.1/$wasmtime_tar"
grep " $binaryen_tar\$" "$seed/BINARYEN-SHA256SUMS" > "$out/tools/pins"
grep " $wasmtime_tar\$" "$seed/WASMTIME-SHA256SUMS" >> "$out/tools/pins"
( cd "$out/tools" && $SHASUM -c pins && tar -xf "$binaryen_tar" && tar -xf "$wasmtime_tar" )

wasmopt=$out/tools/binaryen-version_133/bin/wasm-opt
capi=""
for d in "$out/tools"/wasmtime-v50.0.1-*-c-api; do
    if [ -d "$d" ]; then capi=$d; fi
done

# 1. 将 seed Wasm 模块转译为 exnref，编译 C11 seed 宿主与 procwt 宿主
"$wasmopt" --all-features "$seed/rsdc.wasm" --translate-to-exnref -o "$out/translated/rsdc.wasm" &
p1=$!
"$wasmopt" --all-features "$seed/rsc.wasm" --translate-to-exnref -o "$out/translated/rsc.wasm" &
p2=$!
wait "$p1" "$p2"

cc -O2 -std=c11 -Wall -Wextra -Werror -I "$capi/include" -c "$seed/seed-host.c" -o "$out/seed-host.o"
cc "$out/seed-host.o" "$capi/lib/libwasmtime.a" -lpthread -lm $LDL -o "$out/run"
cc -O2 -std=c11 -Wall -Wextra -Werror -I "$capi/include" \
    glue/host/procwt.c "$capi/lib/libwasmtime.a" -lpthread -lm $LDL -o "$out/procwt"

rsdc_entry=$(awk -F'\t' '$1=="rsdc_entry"{print $2}' "$seed/CUT.tsv")
rsc_entry=$(awk -F'\t' '$1=="rsc_entry"{print $2}' "$seed/CUT.tsv")

# 2. 用 seed 从源码重建 rsdc 与 rsc，并核对逐字节不动点
"$out/run" rsdc "$rsdc_entry" "$out/translated/rsdc.wasm" \
    "$seed/sources/rsdc.rsd" "$out/rebuilt/rsdc.rscm" 0 cons
"$out/run" rsc "$rsc_entry" "$out/translated/rsc.wasm" \
    "$out/rebuilt/rsdc.rscm" "$out/rebuilt/rsdc.raw.wasm" 14274 cons
cmp -s "$seed/rsdc.wasm" "$out/rebuilt/rsdc.raw.wasm"
"$wasmopt" --all-features "$out/rebuilt/rsdc.raw.wasm" --translate-to-exnref -o "$out/rebuilt/rsdc.wasm"

"$out/run" rsdc "$rsdc_entry" "$out/translated/rsdc.wasm" \
    "$seed/sources/rsc.rsd" "$out/rebuilt/rsc.rscm" 0 cons
"$out/run" rsc "$rsc_entry" "$out/translated/rsc.wasm" \
    "$out/rebuilt/rsc.rscm" "$out/rebuilt/rsc.raw.wasm" 14274 cons
cmp -s "$seed/rsc.wasm" "$out/rebuilt/rsc.raw.wasm"
( cd "$out/rebuilt" && grep "\.rscm\$" "$seed/REBUILT-SHA256SUMS" | $SHASUM -c - )
"$wasmopt" --all-features "$out/rebuilt/rsc.raw.wasm" --translate-to-exnref -o "$out/rebuilt/rsc.wasm"

# 3. 用重建出的编译器与 procwt 编译并运行多模块 app04 命令行程序
awk '/^import / {next} {print}' \
    lib/ProcBytes.rsd lib/Proc.rsd lib/Proc9.rsd \
    glue/std/Str.rsd glue/std/Proc.rsd glue/std/Args.rsd glue/std/Files.rsd \
    examples/app04/Stats.rsd examples/app04/Table.rsd examples/app04/Main.rsd \
    > "$out/app/app04.rsd"

printf '\000RSDC-ENTRIES\n' | cat - "$out/app/app04.rsd" > "$out/app/app04.ent.in"
"$out/run" rsdc "$rsdc_entry" "$out/rebuilt/rsdc.wasm" \
    "$out/app/app04.ent.in" "$out/app/app04.entries" 0 cons
app_entry=$(awk -F'\t' '$1=="entry" && $3=="main" {print "f"$2}' "$out/app/app04.entries")

"$out/run" rsdc "$rsdc_entry" "$out/rebuilt/rsdc.wasm" \
    "$out/app/app04.rsd" "$out/app/app04.rscm" 0 cons
"$out/run" rsc "$rsc_entry" "$out/rebuilt/rsc.wasm" \
    "$out/app/app04.rscm" "$out/app/app04.raw.wasm" 14274 cons
"$wasmopt" --all-features "$out/app/app04.raw.wasm" --translate-to-exnref -o "$out/app/app04.wasm"

printf -- '-2.5\n0.0\n1.25\n2.75\n10.25\n' > "$out/app/numbers.txt"
"$out/procwt" "$out/app/app04.wasm" "$app_entry" auto 4000000000000000 "" "" - \
    "$out/app/numbers.txt" "$out/app/summary.txt"
cat "$out/app/summary.txt"
```

更高层的 `rsd` 构建与运行动词见 [docs/BUILD.zh-CN.md](docs/BUILD.zh-CN.md)。

## 示例

```rust
enum Tree<T> { leaf, node(Tree<T>, T, Tree<T>) }

fn sum(t: Tree<Nat>) -> Nat {
  match t {
    Tree::leaf => 0,
    Tree::node(l, x, r) => sum(l) + x + sum(r)
  }
}

fn mirror<T>(t: Tree<T>) -> Tree<T> {
  match t {
    Tree::leaf => Tree::leaf,
    Tree::node(l, x, r) => Tree::node(mirror(r), x, mirror(l))
  }
}

theorem sum_mirror(t: Tree<Nat>): sum(mirror(t)) = sum(t) by {
  induction t with
  | leaf => rfl
  | node l x r hl hr => simp [sum, mirror, hl, hr]; omega
}
```

程序和关于它的定理写在同一种语言里：`sum_mirror` 对每棵树都成立，证明由内核检查。写法是 Rust 的，含义是类型论的：值不可变，每个 `match` 覆盖所有情形，每个函数都终止。

在这里含义会不同的 Rust 写法，按名拒绝并给出该写的形式：

| 写下的形式 | 拒绝名 | 改写为 |
|---|---|---|
| `let mut x = 1;` | `closed_mut` | `let x = 1;` |
| `f(&x)` | `closed_borrow` | `f(x)` |
| `return x` | `closed_return` | `x`，作为块的末尾表达式 |
| `for y in xs { … }` | `closed_loop` | 递归或折叠 |
| `if b { 1 }` | `if_without_else` | `if b { 1 } else { 0 }` |
| `Nat` 上的 `a - b` | `nat_subtraction` | `Nat::sub(a, b)`，到 0 为止 |
| `Int` 上的 `a / b` | `int_division` | `Int::tdiv(a, b)`（截断）或 `Int::ediv(a, b)`（欧几里得） |

**状态。** 这套 Rust 拼写的证明表面语法还在开发中，不在本版归档里。目前它是 Lean 4.14 的语法扩展：由原版 Lean 繁饰，上面的例子与其 Lean 写法的内核项相同。本版的编译器读的是自举表面，即 Lean 4.14 的子集（[docs/LANGUAGE.md](docs/LANGUAGE.md)）；编译器自身源码与快速开始中的多模块 `examples/app04/` 命令行程序均以它写成：

```lean
-- examples/app04/Main.rsd（入口节选）
def main : Proc := do {
  let rawArgs <- argvP 0;
  let out <- appDispatchArgs rawArgs;
  out
}
```

## 参考目标

编译链把目标选择同语言及其检查器分开。本归档支持的参考目标是 WebAssembly 与可移植的命令行/文件运行时。the GPU/parallel-CPU backend 只是另一个参考目标：实验性后端为顺序 CPU、并行 CPU 和 Metal 执行生成 C 代码，其测量结果是发布证据，而不是 Residua 的定义。其他目标实验使用同一边界，因此可以比较或替换目标而不改变源程序含义。

## 文档

入口 [docs/INDEX.zh-CN.md](docs/INDEX.zh-CN.md)：首次构建、校验版本、运行测试套件、语言子集、词汇表、架构说明——以英文为主，多数文档附中文镜像。

## 贡献

见 [CONTRIBUTING.zh-CN.md](CONTRIBUTING.zh-CN.md)。开发在项目的私有工作区进行；公开仓库通过 GitHub 接收 issue 与提案。

## 版本

| 版本 | 日期 | 归档 SHA-256 | 说明 |
|---|---|---|---|
| [0.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1) | 2026-11-19 | `59d0956e…` | 首个公开版本：最小自举闭包 |
| [0.1.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.1) | 2026-11-19 | `165690af…` | 补丁：性能记录随附，署名补全 |
| [0.1.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.2) | 2026-11-19 | `a3185221…` | 补丁：基准与差分测试套件随附 |
| [0.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.2) | 2026-11-20 | `151bfd4f…` | q 格式 v1、语法引擎、效应语义 |
| [0.3](https://github.com/residua-labs/Residua/releases/tag/rsd-0.3) | 2026-11-24 | `b07ae731…` | rsd 构建工具、UInt64、重切 seed、恢复套件、开源文档 |
| [0.4](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4) | 2026-11-25 | `d25d1c17…` | 模块、Proc 文件/命令行 I/O、Float（binary64）、app04 示例、更小更快的 seed、Apache-2.0 映射表 |
| [0.4.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.1) | 2026-11-30 | `10cacce4…` | 进程入口闭合、数值命令行参数按声明类型传递、Linux 与 macOS 测试套件测量 |
| [0.4.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.2) | 2026-12-01 | `6e053e4d…` | R-CIC 内核前提闭合：本链编译出的内核接受本链全部源码的每个定义与显式项证明 |
| [0.4.3](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.3) | 2026-12-07 | `d4f3086f…` | R-CIC 语料一致性闭合：承载 1,132/1,132 条回执和 15,089/15,089 个语料组，变异控制被捕获 |
| [0.4.4](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.4) | 2026-12-15 | `f6800f28…` | 补丁：修复 0.4.3 的发布记录；实现不变 |
| [0.4.5](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.5) | 2026-12-17 | `c0b52796…` | RSD 0.4.1 表层语言规格、playground 数据和验收摘要；编译链不变 |
| [0.4.6](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4.6) | 2026-12-25 | `26296b43…` | 新编译器，可从自己的闭包重建自己；修复一处错误编译；用同一源码的原生命令行编译器，在 26177 行上与官方 Lean 比较基本数据。在这些行之外，已知有七个操作会给出错误结果且没有任何提示，发布说明逐一列出。 |

完整历史：[CHANGELOG.zh-CN.md](CHANGELOG.zh-CN.md)。

## 安全

通过 GitHub 私密渠道报告漏洞；见 [SECURITY.md](SECURITY.md)。

## 许可证

Apache License 2.0。见 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。
