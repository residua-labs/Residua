# Reading an RSD program

[简体中文](OVERVIEW.zh-CN.md) · [RSD 0.4.1 reference](README.md)

Consider a function that takes the predecessor of a natural number, with zero mapped to zero.

```rsd
fn previous(n : Nat) -> Nat {
  match n returning (|i| Nat) {
    .Zero => 0,
    .Succ(x) => x
  }
}
```

## Reading the declaration

The input and result both have type `Nat`. The dot asks the checker to resolve each constructor from the type of `n`. Only the successor arm introduces `x`. The other arm returns the literal zero.

The function following `returning` is the motive. It maps the value under inspection to the required result type. Here it ignores its argument, so each arm must return a natural number. Replacing `Nat` in the motive with `Bool` breaks the type check even though the program still parses.

## Following a computation

For `previous(3)` the successor arm binds `x` to 2. For `previous(0)` the zero arm returns 0. An ordinary pure function computes by reduction of its checked term. A procedure may instead depend on replies from its environment, so its behavior is described by a trace.

## Reference chapters

* [Syntax of RSD 0.4.1](SYNTAX.md)
* [Static semantics](STATIC.md)
* [Elaboration and proof obligations](ELABORATION.md)
* [Dynamic semantics](DYNAMIC.md)
