# 如何阅读 RSD 程序

[English](OVERVIEW.md) · [RSD 0.4.1 参考手册](README.zh-CN.md)

下面的函数取自然数的前驱，并把零映射到零。

```rsd
fn previous(n : Nat) -> Nat {
  match n returning (|i| Nat) {
    .Zero => 0,
    .Succ(x) => x
  }
}
```

## 阅读声明

输入与结果的类型都是 `Nat`。点号要求检查器根据 `n` 的类型解析构造子。只有后继分支引入了 `x`，另一分支返回字面量零。

`returning` 后的函数是消去动机，给出被匹配值所对应的结果类型。这里它忽略参数，因此每个分支都必须返回自然数。把动机里的 `Nat` 改成 `Bool` 后，程序仍能解析，但类型检查会失败。

## 跟踪计算

计算 `previous(3)` 时，后继分支将 `x` 绑定到 2。计算 `previous(0)` 时，零分支返回 0。普通纯函数通过归约已检查的项进行计算。过程可能依赖环境的应答，因此用轨迹描述其行为。

## 参考章节

* [RSD 0.4.1 语法](SYNTAX.zh-CN.md)
* [静态语义](STATIC.zh-CN.md)
* [展开与证明义务](ELABORATION.zh-CN.md)
* [动态语义](DYNAMIC.zh-CN.md)
