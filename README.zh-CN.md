# residua

residua 是 `rsd` 编程工具链：受检查 `.rsd` 源程序、按内容寻址的构建缓存，
以及同一条编译链；程序既可以通过可移植运行时执行，也可以通过
Bend-2 风格的 CPU/GPU 后端执行。

## GPU 与并行 CPU 执行

一个命令即可完成 Bend 目标 C 代码生成、编译和运行：

```sh
raisin gpu run metal benchmarks/bend/gameoflife.rsd gameoflife 0,1
# 输出：801430971
```

把 `metal` 换成 `seq` 使用单线程 CPU，换成 `par` 使用并行 CPU：

```sh
raisin gpu run seq benchmarks/bend/gameoflife.rsd gameoflife 0,1
raisin gpu run par benchmarks/bend/gameoflife.rsd gameoflife 0,1
```

三种模式的编译与运行参数如下：

| 模式 | 编译步骤 | 运行参数 |
| --- | --- | --- |
| `seq` | 当 `cc` 是 Clang 时使用 `cc -std=c11 -O3`，否则使用 `clang` | `+RTS --threads 1 --gpu off` |
| `par` | 当 `cc` 是 Clang 时使用 `cc -std=c11 -O3`，否则使用 `clang` | `+RTS --threads 32 --gpu off` |
| `metal` | macOS 上使用带 Metal 和 Foundation 框架的 `clang` | `+RTS --gpu 2GB` |

源程序必须是独立文件（没有 imports），入口是函数名，逗号分隔的值是编译期
参数。生成的 C 与二进制按输入闭包的 q 在 store 中复用。编译器缺失、运行时
文件缺失、Metal 不可用、参数格式错误和入口不存在都会给出命名拒绝，而不是
崩溃。

完整命令说明见 `docs/user/COMMANDS.md`；十三个已测量示例程序见
`benchmarks/bend/`。

## 状态

rsd 0.43 对应前提 `rcic_corpora` 的闭合。 [发布说明](release/notes/0.43.zh-CN.md).

## 版本

| 版本 | 日期 | 归档 SHA-256 | 说明 |
|---|---|---|---|
| [0.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1) | 2026-11-19 | `59d0956e…` | 首个公开版本：最小自举闭包 |
| [0.1.1](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.1) | 2026-11-19 | `165690af…` | 补丁：性能记录随附，署名补全 |
| [0.1.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.1.2) | 2026-11-19 | `a3185221…` | 补丁：基准与差分测试套件随附 |
| [0.2](https://github.com/residua-labs/Residua/releases/tag/rsd-0.2) | 2026-11-20 | `151bfd4f…` | q 格式 v1、语法引擎、效应语义 |
| [0.3](https://github.com/residua-labs/Residua/releases/tag/rsd-0.3) | 2026-11-24 | `b07ae731…` | rsd 构建工具、UInt64、重切 seed、恢复套件、开源文档 |
| [0.4](https://github.com/residua-labs/Residua/releases/tag/rsd-0.4) | 2026-11-25 | `d25d1c17…` | 模块、Proc 文件/命令行 I/O、Float（binary64）、app04 示例、更小更快的 seed、Apache-2.0 映射表 |
| [0.41](https://github.com/residua-labs/Residua/releases/tag/rsd-0.41) | 2026-11-30 | `10cacce4…` | 进程入口闭合、数值命令行参数按声明类型传递、Linux 与 macOS 测试套件测量 |
| [0.42](https://github.com/residua-labs/Residua/releases/tag/rsd-0.42) | 2026-12-01 | `6e053e4d…` | R-CIC 内核前提闭合：本链编译出的内核接受本链全部源码的每个定义与显式项证明 |
| [0.43](https://github.com/residua-labs/Residua/tree/rsd-0.43) | 2026-12-07 | [`d4f3086f5a110da01bc9e6ae14cc614e10f2e933a5a019fa38a1859d5ab0fdd3`](release/artifacts/0.43/rsd-src.tar) | [发布说明](release/notes/0.43.zh-CN.md) |

完整历史：[CHANGELOG.zh-CN.md](CHANGELOG.zh-CN.md)。
