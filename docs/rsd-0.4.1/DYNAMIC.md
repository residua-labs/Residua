# Dynamic semantics

[简体中文](DYNAMIC.zh-CN.md) · [RSD 0.4.1 reference](README.md)

## Pure computations

A well-typed pure expression denotes its elaborated term in the checked Lean environment, with its free variables interpreted in the surrounding context. Its type and its definitional equalities are those of Lean's kernel. Apply functions by substitution, reduce a local definition by substituting its value, and select a recursor equation when the scrutinee exposes a constructor. Unfold definitions as allowed by the kernel. An opaque declaration can remain unreduced.

For example, `previous(3)` selects the successor branch with `x = 2`. The kernel accepts its result as definitionally equal to `2`. The zero branch gives `previous(0) = 0`. Both comparisons use the term produced from the example in [Reading an RSD program](OVERVIEW.md).

Preconditions and postconditions give proof obligations at the points specified in the elaboration rules. A proof of propositional equality can justify a rewrite even when the terms do not reduce to the same form. Stating a postcondition does not install a reduction rule or initiate a host operation.

## Observing a procedure

A procedure constructs a computation. A step can return a value, make an internal transition `τ`, or issue a request `q` with a continuation expecting a response of type `Response(q)`. A handler with state `s` can supply a pair `(r, s′)` or leave the request pending. An error value in a declared `throws` result follows the procedure's error path. A failure to deliver a host reply has a separate meaning.

The bounded observer spends one step on each return, internal transition or request. With no steps left it retains the current state and handler cursor. A return ends the observation. An internal transition records `τ`. An answered request records `(q, r)` and resumes at `s′`. A pending request stores its continuation, remaining steps and unchanged cursor. Supplying its answer later records the pair once and consumes no second step for the request.

Assume `Meter` accepts natural numbers and returns natural numbers. The imported computation `nextReading` requests `2`. The handler adds `5` to the request and advances its cursor by one.

```rsd
proc sample() -> Nat effects Meter {
  let n <- nextReading;
  n
}
```

Starting with three steps and cursor `0` gives the observations `[(2, 7), τ]`, result `7`, no steps left and cursor `1`. The internal step transfers control to the body of the binding. If the handler initially withholds the answer, the event list is empty. Resuming with the answer and no extra steps gives exactly the same report as uninterrupted execution.

## Meaning of a host effect

An effectful program denotes the set of finite event traces it can produce against admissible stateful environments, called oracles. Fix a program `P`, its continuation dispatch, a context `C` and an initial oracle state `s₀`. The context fixes the namespace, profile, plan, device resolution, and bounds on invocation, continuations and host steps. For an oracle `O`, the observable behavior is given by

```text
Beh(P, C, O, s₀) = { (t, f) | ∃ s′, Run(P, C, O, start(P, C), s₀, t, f, s′) }
```

Here `t` is the ordered trace and `f` describes where the observation ends. Project onto `t` for the trace set. Vary the admissible oracle and its initial state when they are unspecified. One host primitive call accounts for one event when its observation is supplied. Internal steps such as `τ` contribute no host event. Lean `IO` can express the calls. The host implements them as 9P exchanges.

A request `a` consists of the resolved device, the identities of its contract and configuration, and the complete request frame. An observation `o` is a connection failure or an ordered list of read events. Each read can deliver data, report end of stream or signal a fault. The oracle consults its current state and the complete request. The following four rules generate the finite executions.

1. A stopped computation contributes the empty trace, its terminal outcome and the unchanged oracle state. Terminals include success, refusal, a failed invocation, a transport fault and exhausted execution bounds.
2. A read cut contributes the empty suffix, the request and the counts of bytes received and still needed. The oracle state at the cut is unchanged.
3. At an issued request `a`, if `O(s, a)` has no observation, stop with an empty suffix at that request. This is a suspension.
4. If `O(s, a) = (o, s₁)` and delivering `o` yields the next boundary, run from that boundary with `s₁`. Prepend `(a, o)` to its trace and retain its final position and state. An inconsistent recording that cannot be delivered supplies no such derivation.

Protocol admission further constrains the exchanges. The 9P message signature determines the permitted shapes. Session state, file identifiers and transaction tags constrain their order. For example, an outstanding tag identifies which request a reply can complete. A replay comparison alone cannot establish protocol admission.

## Replay of a version exchange

Consider an independent host example. A client sends a 19-byte `Tversion` request to a file service, with tag `65535`, maximum message size `8192` and version `9P2000`. The client accepts the corresponding `Rversion` with these same parameters. The first read gives the four bytes `13 00 00 00` in hexadecimal, the little-endian length of the reply. The second read gives the remaining 15 bytes.

| Observation supplied | Events | End of observation |
| --- | ---: | --- |
| None | 0 | Waiting for the issued request |
| Length only | 1 | Reading, 4 bytes received and 15 still needed |
| Length and remaining bytes | 1 | Success, exit code 0 and empty output |
| Connection failure | 1 | Transport unavailable |

For fixed program and context, the ordered observations of a valid execution determine both its requests and its final position. Replay reconstructs each request and compares it with the record before delivering the recorded observation. A complete replay requires a terminal outcome and exact exhaustion of the record. A prefix can instead expose a pending request or partial read. No operation is sent again.

Changing the recorded request or its device configuration causes a mismatch. Surplus events or surplus reads after completion are rejected. Changing only the reply can lead to a different computation. For example, this client refuses a frame containing the request type in place of the reply type.

To establish correctness of a translation, show that every compiled trace is allowed by the source under the same oracle and corresponding context. The typed procedure and the 9P client above illustrate the two observation levels independently. Relating a particular handler to its host implementation requires an additional argument. Replay alone gives no guarantee of at-most-once delivery across crashes. That requires a separate discipline such as idempotency keys and fencing.
