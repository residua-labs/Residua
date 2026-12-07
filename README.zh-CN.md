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
