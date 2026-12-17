# Syntax of RSD 0.4.1

[简体中文](SYNTAX.zh-CN.md) · [RSD 0.4.1 reference](README.md)

A source unit is a sequence of declarations. The following unit declares a total function with one argument.

```rsd
fn inc(x : Nat) -> Nat { x + 1 }
```

Start at `command` and follow `param`, `type` and `block`. The body ends with an `expr`. At the outermost level the reader separates declarations, checks which entry points are available and normalizes the syntax before elaboration. For example, parentheses group a pattern without adding a constructor. An attached final `?` can be separated from an identifier for error propagation.

## Reading the grammar

Each numbered line gives a parser production. The next line gives its role and a complete example for that category. A fragment may contain unbound names. Parsing the example establishes its shape only. The declaration checker determines whether it can be used in a program.

* A **declaration** can start an author command. A **request** belongs to the separate binding, evidence or delivery interface. A **diagnostic** form recognizes a mistake so that the checker can explain it.
* A **fragment** belongs inside another form. A **proof** is available in a tactic sequence. An **isolated** form has a category parser but no path from an author command. The isolated contract productions do not extend the clauses accepted in a function header.
* Quoted strings are tokens. Juxtaposition is sequence. Parentheses group, `|` separates alternatives and `?`, `*` and `+` mean optional, zero or more and one or more. A quoted operator always denotes the literal token.
* The number after the category on the left is the binding power of the production. A number on the right is the minimum binding power required at that occurrence. Omission means zero. A suffix rule starts with its left operand. For example, `expr:65 "+" expr:66` makes addition associate to the left. The host parser resolves overlapping entries by token, precedence, input consumed and parser priority. The order printed here serves as an index.
* `ident`, `num`, `str` and `char` use Lean's identifier, numeral, string and character lexers. `rawIdent` scans an identifier before the keyword check. `noWs` requires adjacency. `raw(">")` consumes one closing angle bracket and skips trailing whitespace, so two nested applications can close with `>>`.
* `&` and `~` before a quoted word both match that exact word without reserving it globally. The first also registers an identifier as a possible initial token. `ahead(p)` tests `p` without consuming it. `try(p)` restores the input position on failure.
* `stop(t, p)` sets the forbidden token for `p`. In particular a brace can start a loop body without being taken as a record suffix. `open(p)` clears the restriction locally.
* `tacticSeqBracketed` delegates a braced proof to Lean's tactic parser. The host `term` category embeds ordinary Lean terms such as `Nat` for proof scripts and syntax quotations. Host quotations and elaborator adapters are outside the author language.
* The field shorthand example includes its surrounding record to supply the required delimiter. In a declaration header, enclose a block used as a type in parentheses, as in `-> ({ Nat })`. The grammar check verifies both parse trees for this example. The reader selects the grouped type before type checking.

## Productions by category

### `command`

```text
P001  command:1022 ::= &"spec" &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type (&"throws" type)? ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [diagnostic] spec proc work() -> Nat {}
P002  command:1022 ::= &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? (&"effects" type)? (&"throws" type)? ("where" where ("," where)*)? (clause)* block
      [declaration] proc work() -> Nat effects E { 0 }
P003  command:1022 ::= &"proc" ident ":" path ((&"effects" type | &"throws" type))+ block
      [diagnostic] proc work : P effects E { 0 }
P004  command:1022 ::= &"proc" ident ":" path (clause)+ block
      [diagnostic] proc work : P requires h : p; { 0 }
P005  command:1022 ::= &"proc" ident ":" path "->" type block
      [diagnostic] proc work : P -> Nat { 0 }
P006  command:1022 ::= &"proc" ident ":" path block
      [declaration] proc work : P { 0 }
P007  command:1022 ::= &"spec" &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type &"effects" type (&"throws" type)? ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [declaration] spec proc work() -> Nat effects E {}
P008  command:1024 ::= "enum" ident "{" (ctor ("," ctor)*)? "}"
      [declaration] enum Color { red, blue }
P009  command:1024 ::= "enum" ident "<" ident ("," ident)* ">" "{" (ctor ("," ctor)*)? "}"
      [declaration] enum Opt<T> { nil, just(T) }
P010  command:1024 ::= "impl" ident "for" type "{" (item (";" item)*)? "}"
      [declaration] impl HasSize for Box { fn size(x : Box) -> Nat { 1 } }
P011  command:1022 ::= "prove" path "by" tacticSeqBracketed
      [declaration] prove f::ok by { rfl }
P012  command:1024 ::= "struct" ident "{" (field ("," field)*)? "}"
      [declaration] struct Box { val : Nat }
P013  command:1024 ::= "struct" ident "<" ident ("," ident)* ">" "{" (field ("," field)*)? "}"
      [declaration] struct Box<T> { val : T }
P014  command:1024 ::= "trait" ident "(" param ("," param)* ")" "{" (item (";" item)*)? "}"
      [declaration] trait HasSize(T : Type) { fn size(x : T) -> Nat }
P015  command:1024 ::= "trait" ident "{" (item (";" item)* ";"?)? "}"
      [declaration] trait HasSize { fn size(x : Self) -> Nat; }
P016  command:1024 ::= "struct" ident ~"derives" derive ("," derive)* "{" ((try(field (";" | ","))))* (field)? "}"
      [declaration] struct Box derives Eq { val : Nat }
P017  command:1024 ::= "enum" ident ~"derives" derive ("," derive)* "{" ctor ("," ctor)* "}"
      [diagnostic] enum Color derives Eq { red, blue }
P018  command:1022 ::= &"bind" ident "for" ident "::" ident ":=" expr ("," expr)*
      [request] bind b for f::ok := x
P019  command:1022 ::= &"deliver" ident "for" ident ~"image" num ~"entry" ident ~"provenance" str (~"entryOnly")?
      [request] deliver b for f image 7 entry f provenance "example"
P020  command:1022 ::= &"witness" ident "for" ident "::" ident "by" tacticSeqBracketed
      [request] witness b for f::ok by { rfl }
P021  command:1022 ::= "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? ("where" where ("," where)*)? (clause)* (claim)+ block
      [diagnostic] fn f() -> Nat satisfies ok(y) : True; { 1 }
P022  command:1022 ::= "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? ("where" where ("," where)*)? (clause)* block
      [declaration] fn inc(x : Nat) -> Nat { x + 1 }
P023  command:1022 ::= "fn" ident ":" path (clause)+ block
      [diagnostic] fn f : P requires h : p; { 0 }
P024  command:1022 ::= "fn" ident ":" path "->" type block
      [diagnostic] fn f : P -> Nat { 0 }
P025  command:1022 ::= "fn" ident ":" path block
      [declaration] fn f : P { 0 }
P026  command:1022 ::= &"spec" "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [declaration] spec fn f(x : Nat) -> Nat { ensures ok(y) : y = x; }
```

### `arm`

```text
P027  arm:1022 ::= pat "=>" expr
      [fragment] just(x) => x
```

### `block`

```text
P028  block:1024 ::= "{" (statement)* "}"
      [fragment] { let x = 1; }
P029  block:1024 ::= "{" (statement)* expr "}"
      [fragment] { let x = 1; x }
```

### `calc_step`

```text
P030  calc_step:1022 ::= relation expr ("by" tacticSeqBracketed)? ";"
      [fragment] == y by { rfl };
```

### `callee`

```text
P031  callee:1024 ::= "(" expr ")"
      [fragment] (f)
P032  callee:1022 ::= path (universes)? ("::<" type ("," type)* ","? raw(">"))?
      [fragment] Ns::f::<Nat>
```

### `claim`

```text
P033  claim:1022 ::= &"satisfies" ident "(" ident ")" (~"given" "(" given ("," given)* ","? ")")? ":" type ";"
      [fragment] satisfies ok(y) given (h : True) : True;
```

### `clause`

```text
P034  clause:1022 ::= &"checked" "=" ~"true" ";"
      [diagnostic] checked = true;
P035  clause:1024 ::= "ensures" (~"on" "return")? post_head (~"assuming" ident ("," ident)*)? ":" prop ";"
      [fragment] ensures ok(y) : y = x;
P036  clause:1024 ::= "requires" req ("by" tacticSeqBracketed)? ";"
      [fragment] requires pos : x > 0;
```

### `contract`

```text
P037  contract:1024 ::= "ensures" ident "(" ident ")" ":" prop ";"
      [isolated] ensures ok(y) : y = x;
P038  contract:1024 ::= "requires" ident ":" prop ";"
      [isolated] requires pos : x > 0;
```

### `ctor`

```text
P039  ctor:1022 ::= ident ("(" type ("," type)* ")")?
      [fragment] just(T)
```

### `derive`

```text
P040  derive:1022 ::= path ("(" derive_arg ("," derive_arg)* ","? ")")? (~"using" path)?
      [fragment] Eq(key = x) using eqKey
```

### `derive_arg`

```text
P041  derive_arg:1022 ::= ident "=" expr
      [fragment] key = x
```

### `expr`

```text
P042  expr:1024 ::= "(" "<-" expr ")"
      [fragment] (<- read())
P043  expr:1024 ::= "do" open(block)
      [fragment] do { 0 }
P044  expr:1024 ::= &"explicit" callee "(" expr ("," expr)* ","? ")"
      [fragment] explicit f(x, y)
P045  expr:1024 ::= expr:1024 universes
      [fragment] f@<u>
P046  expr:1024 ::= expr:1024 "::<" type ("," type)* ","? raw(">")
      [fragment] f::<Nat>
P047  expr:1024 ::= "||" expr
      [fragment] || 0
P048  expr:1024 ::= num noWs ~"nat"
      [fragment] 1nat
P049  expr:1024 ::= &"proc" open(block)
      [fragment] proc { 0 }
P050  expr:1022 ::= "while" stop("{", expr) (&"invariant" ident ":" expr ("by" tacticSeqBracketed)? ";")* &"decreases" expr ("by" tacticSeqBracketed)? ";" block
      [fragment] while c invariant i : p; decreases n; { 0 }
P051  expr:1024 ::= "using" ident "=" expr
      [fragment] using x = y
P052  expr:1024 ::= "match" "with" "(" expr ")" "{" (arm ("," arm)* ","?)? "}"
      [fragment] match with (x) { just(y) => y }
P053  expr:65 ::= expr:65 "+" expr:66
      [fragment] x + y
P054  expr:35 ::= expr:35 "&&" expr:36
      [fragment] p && q
P055  expr:1024 ::= "(" expr ":" type ")"
      [fragment] (x : Nat)
P056  expr:65 ::= expr:65 "++" expr:66
      [fragment] xs ++ ys
P057  expr:50 ::= expr:51 "=" expr:51
      [fragment] x = y
P058  expr:1024 ::= "&" expr:1024
      [fragment] &x
P059  expr:1024 ::= "&" "mut" expr:1024
      [fragment] &mut x
P060  expr:1024 ::= expr:1024 "(" open((expr ("," expr)* ","?)?) ")"
      [fragment] f(x)
P061  expr:58 ::= expr:58 "^" expr:59
      [fragment] x ^ y
P062  expr:60 ::= expr:60 "as" type
      [fragment] x as Nat
P063  expr:1024 ::= char
      [fragment] 'a'
P064  expr:70 ::= expr:70 "/" expr:71
      [fragment] x / y
P065  expr:50 ::= expr:51 "==" expr:51
      [fragment] x == y
P066  expr:1024 ::= expr:1024 "." ident
      [fragment] x .field
P067  expr:1022 ::= "for" ident "in" stop("{", expr) block
      [fragment] for x in xs { f(x) }
P068  expr:50 ::= expr:51 ">=" expr:51
      [fragment] x >= y
P069  expr:50 ::= expr:51 ">" expr:51
      [fragment] x > y
P070  expr:1024 ::= ident
      [fragment] x
P071  expr:1022 ::= "if" stop("{", expr) block "else" block
      [fragment] if c { x } else { y }
P072  expr:1022 ::= "if" stop("{", expr) block "else" ahead("if") expr
      [fragment] if c { x } else if d { y } else { z }
P073  expr:1022 ::= "if" stop("{", expr) block
      [fragment] if c { x }
P074  expr:1024 ::= expr:1024 "[" expr "]"
      [fragment] xs[i]
P075  expr:20 ::= "|" lparam ("," lparam)* ","? "|" expr:20
      [fragment] |x : Nat| x
P076  expr:50 ::= expr:51 "<=" expr:51
      [fragment] x <= y
P077  expr:1024 ::= "{" (statement)+ expr "}"
      [fragment] { let x = 1; x }
P078  expr:1024 ::= "[" (expr ("," expr)*)? "]"
      [fragment] [x, y]
P079  expr:1022 ::= &"loop" block
      [fragment] loop { break; }
P080  expr:50 ::= expr:51 "<" expr:51
      [fragment] x < y
P081  expr:1024 ::= "match" stop("{", expr) "{" (arm ("," arm)* ","?)? "}"
      [fragment] match x { just(y) => y, _ => 0 }
P082  expr:70 ::= expr:70 "%" expr:71
      [fragment] x % y
P083  expr:70 ::= expr:70 "*" expr:71
      [fragment] x * y
P084  expr:50 ::= expr:51 "!=" expr:51
      [fragment] x != y
P085  expr:75 ::= "-" expr:75
      [fragment] -x
P086  expr:1024 ::= "!" expr:1024
      [fragment] !p
P087  expr:1024 ::= "null"
      [fragment] null
P088  expr:1024 ::= num
      [fragment] 42
P089  expr:30 ::= expr:30 "||" expr:31
      [fragment] p || q
P090  expr:1024 ::= "(" open(expr) ")"
      [fragment] (x)
P091  expr:1024 ::= expr:1024 "::" ident
      [fragment] Ns::x
P092  expr:1024 ::= "{" fieldval ("," fieldval)* "}"
      [diagnostic] { val : x }
P093  expr:1024 ::= expr:1024 try("{" fieldval) ((try("," fieldval)))* (",")? "}"
      [fragment] Box { val : x }
P094  expr:1022 ::= "return" expr
      [fragment] return x
P095  expr:75 ::= expr:75 "<<" expr:76
      [fragment] x << n
P096  expr:75 ::= expr:75 ">>" expr:76
      [fragment] x >> n
P097  expr:1024 ::= str
      [fragment] "hello"
P098  expr:50 ::= expr:51 "===" expr:51
      [fragment] x === y
P099  expr:50 ::= expr:51 "!==" expr:51
      [fragment] x !== y
P100  expr:65 ::= expr:65 "-" expr:66
      [fragment] x - y
P101  expr:1024 ::= expr:1024 "?"
      [fragment] f(x)?
P102  expr:1024 ::= expr:1024 "." num
      [fragment] pair.0
P103  expr:1022 ::= "while" stop("{", expr) block
      [fragment] while c { f(x) }
P104  expr:1024 ::= "?" noWs rawIdent
      [fragment] ?answer
P105  expr:28 ::= expr:28 "and" expr:29
      [fragment] p and q
P106  expr:26 ::= expr:27 "implies" expr:26
      [fragment] p implies q
P107  expr:29 ::= &"not" expr:29
      [fragment] not p
P108  expr:27 ::= expr:27 "or" expr:28
      [fragment] p or q
P109  expr:1024 ::= num noWs ~"u64"
      [fragment] 1u64
P201  expr:1024 ::= ("Type" | "Sort") "<" level raw(">")
      [fragment] Sort<succ(0)>
P202  expr:1024 ::= ("Type" | "Prop")
      [fragment] Prop
P203  expr:25 ::= ("forall" | "exists") "(" (ident | "_") ":" type ")" "," expr:25
      [fragment] exists (n : Nat), Eq(n,n)
P204  expr:1024 ::= "match" stop("{", expr) ~"returning" "(" expr ")" "{" (arm ("," arm)* ","?)? "}"
      [fragment] match x returning (|a| Nat) { .Zero => 0, .Succ(n) => n }
```

### `field`

```text
P110  field:1022 ::= ident ":" type
      [fragment] val : Nat
```

### `fieldval`

```text
P111  fieldval:1022 ::= try(ident ahead(("," | "}")))
      [fragment] Box { val }
P112  fieldval:1022 ::= ".." expr
      [fragment] ..other
P113  fieldval:1022 ::= ident ":" expr
      [fragment] val : x
```

### `generic`

```text
P114  generic:1022 ::= (mode)* ident (":" type)?
      [fragment] implicit T : Type
```

### `given`

```text
P115  given:1022 ::= ident ":" type
      [fragment] h : True
```

### `item`

```text
P116  item:1022 ::= "fn" ident "(" (param ("," param)*)? ")" "->" type block
      [fragment] fn size(x : Box) -> Nat { 1 }
P117  item:1022 ::= "fn" ident ":" type
      [fragment] fn size : Nat
P118  item:1022 ::= "fn" ident "(" (param ("," param)*)? ")" "->" type
      [fragment] fn size(x : T) -> Nat
```

### `statement`

```text
P119  statement:1024 ::= "let" pat "<-" expr ";"
      [fragment] let x <- read();
P120  statement:1024 ::= "let" pat "<-?" expr ";"
      [fragment] let x <-? read();
P121  statement:1024 ::= "break" ";"
      [fragment] break;
P122  statement:1024 ::= "continue" ";"
      [fragment] continue;
P123  statement:1024 ::= "fail" expr ";"
      [fragment] fail err;
P124  statement:1022 ::= "for" ident "in" stop("{", expr) block
      [fragment] for x in xs { f(x) }
P125  statement:1024 ::= "let" "_" "=" expr ";"
      [fragment] let _ = f(x);
P126  statement:1022 ::= "while" stop("{", expr) (&"invariant" ident ":" expr ("by" tacticSeqBracketed)? ";")* &"decreases" expr ("by" tacticSeqBracketed)? ";" block
      [fragment] while c decreases n; { f(x) }
P127  statement:1024 ::= "return" ";"
      [fragment] return;
P128  statement:1022 ::= "while" stop("{", expr) block
      [fragment] while c { f(x) }
P129  statement:1022 ::= try(ident ":=" expr ";")
      [fragment] x := y;
P130  statement:1024 ::= "let" "mut" ident (":" type)? "=" expr ";"
      [fragment] let mut x : Nat = 0;
P131  statement:1024 ::= "let" ident (":" type)? "=" expr ";"
      [fragment] let x = 0;
P132  statement:1024 ::= "let*" ident "=" expr ";"
      [fragment] let* x = f();
P133  statement:1022 ::= try(expr ";")
      [fragment] f(x);
```

### `level`

```text
P134  level:1022 ::= ident ("(" level ("," level)* ")")?
      [fragment] max(u, v)
P135  level:1022 ::= num
      [fragment] 0
```

### `lparam`

```text
P136  lparam:1022 ::= ident
      [fragment] x
P137  lparam:1022 ::= ident ":" type
      [fragment] x : Nat
```

### `mode`

```text
P138  mode:1022 ::= (&"implicit" | (&"comptime" | (&"retained" | &"erased")))
      [fragment] implicit
```

### `path`

```text
P139  path:1022 ::= ident (("::" ident))*
      [fragment] Ns::x
```

### `param`

```text
P140  param:1022 ::= ident ":" type
      [fragment] x : Nat
P141  param:1022 ::= ident
      [fragment] x
P142  param:1022 ::= "requires" ident ":" prop
      [fragment] requires h : p
P143  param:1022 ::= (mode)+ (ident | "_")
      [diagnostic] implicit x
P144  param:1022 ::= "_" ":" type
      [fragment] _ : Nat
P145  param:1022 ::= (mode)+ (ident | "_") ":" type
      [fragment] implicit x : Nat
```

### `pat`

```text
P146  pat:1024 ::= &"explicit" path "(" (pat ("," pat)* ","?)? ")"
      [fragment] explicit Opt::just(T, x)
P147  pat:1024 ::= &"explicit" path universes "(" (pat ("," pat)* ","?)? ")"
      [fragment] explicit Opt::just@<u>(T, x)
P148  pat:1022 ::= path "::<" slot_binding ("," slot_binding)* ">" ("(" (pat ("," pat)* ","?)? ")")?
      [fragment] Opt::just::<T = U>(x)
P149  pat:1024 ::= path universes ("(" (pat ("," pat)* ","?)? ")")?
      [fragment] Opt::just@<u>(x)
P150  pat:1022 ::= "." ident ("(" (pat ("," pat)* ","?)? ")")?
      [fragment] .just(x)
P151  pat:1022 ::= "." ident "::<" slot_binding ("," slot_binding)* ">" ("(" (pat ("," pat)* ","?)? ")")?
      [fragment] .just::<U>(x)
P152  pat:1024 ::= path "(" (pat ("," pat)* ","?)? ")"
      [fragment] Opt::just(x)
P153  pat:1024 ::= path
      [fragment] x
P154  pat:1024 ::= num
      [fragment] 1
P155  pat:1024 ::= "_"
      [fragment] _
P205  pat:1024 ::= "(" pat ")"
      [fragment] (.some(x))
```

### `post_head`

```text
P156  post_head:1022 ::= (ident)? "(" ident ")"
      [fragment] ok(y)
```

### `prop`

```text
P157  prop:1022 ::= expr:51 "=" expr:51
      [fragment] x = y
P158  prop:1022 ::= expr
      [fragment] p
```

### `relation`

```text
P159  relation:1022 ::= ("==" | ("!=" | ("<" | ("<=" | (">" | ">=")))))
      [fragment] ==
P160  relation:1022 ::= path (universes)? ("::<" expr:51 ("," expr:51)* ">")?
      [fragment] Eq@<u>::<T>
P161  relation:1024 ::= "(" expr ")"
      [fragment] (rel)
```

### `req`

```text
P162  req:1022 ::= prop
      [fragment] p
P163  req:1022 ::= ident ":" prop
      [fragment] h : p
```

### `slot_binding`

```text
P164  slot_binding:1022 ::= (try(ident "="))? (ident | "_")
      [fragment] T = U
```

### `type`

```text
P165  type:1024 ::= "fn" "(" (type ("," type)* ","?)? ")" "->" type:25
      [fragment] fn(Nat) -> Nat
P166  type:1024 ::= type:1024 "(" expr ("," expr)* ","? ")"
      [fragment] (F)(x)
P167  type:1024 ::= "(" "{" type "}" ")"
      [fragment] ({Nat})
P168  type:1024 ::= path "<|" lparam ("," lparam)* ","? "|" expr:51 (("," type))* raw(">")
      [fragment] F<|x| x>
P169  type:1024 ::= block
      [fragment] { x }
P170  type:1024 ::= "do" block
      [fragment] do { x }
P171  type:1024 ::= path "::<" type ("," type)* ","? raw(">")
      [fragment] F::<Nat>
P172  type:1024 ::= "|" lparam ("," lparam)* ","? "|" expr:51
      [fragment] |x| x
P173  type:1024 ::= path universes (("<" | "::<") type ("," type)* ","? raw(">"))?
      [fragment] F@<u><Nat>
P174  type:1024 ::= (num | (str | char))
      [fragment] 1
P175  type:1024 ::= "||" expr:51
      [fragment] || x
P176  type:1024 ::= "(" expr:61 "as" type ")"
      [fragment] (x as Nat)
P177  type:1024 ::= path "<" type ("," type)* ","? raw(">")
      [fragment] List<Nat>
P178  type:25 ::= type:26 "->" type:25
      [fragment] Nat -> Nat
P179  type:1022 ::= "&" type
      [fragment] &Nat
P180  type:1022 ::= "&" "mut" type
      [fragment] &mut Nat
P181  type:25 ::= "(" ident ":" type ")" "->" type:25
      [fragment] (x : Nat) -> Fin(x)
P182  type:1024 ::= path
      [fragment] Nat
P183  type:1024 ::= "(" type ")"
      [fragment] (Nat)
P184  type:1024 ::= "Prop"
      [fragment] Prop
P185  type:1024 ::= "Type"
      [fragment] Type
P186  type:1024 ::= "?" noWs rawIdent
      [fragment] ?result
P187  type:25 ::= &"sigma" "(" (ident | "_") ":" type ")" "->" type:25
      [fragment] sigma (x : Nat) -> Fin(x)
P188  type:1024 ::= &"refine" "(" (ident | "_") ":" type ")" block
      [fragment] refine (x : Nat) { x > 0 }
P189  type:1024 ::= path "(" (expr ("," expr)* ","?)? ")"
      [fragment] Fin(x)
P190  type:1024 ::= &"pi" "(" ident ":" type ")" "->" type:25
      [fragment] pi (x : Nat) -> Fin(x)
P191  type:1024 ::= ("Type" | "Sort") "<" (ident | num) raw(">")
      [fragment] Type<u>
P192  type:28 ::= type:28 "and" type:29
      [fragment] P and Q
P193  type:26 ::= type:27 "implies" type:26
      [fragment] P implies Q
P194  type:29 ::= &"not" type:29
      [fragment] not P
P195  type:27 ::= type:27 "or" type:28
      [fragment] P or Q
P206  type:1024 ::= ("Type" | "Sort") "<" ident "(" level ("," level)* ")" raw(">")
      [fragment] Type<max(u, v)>
P207  type:25 ::= ("forall" | "exists") "(" (ident | "_") ":" type ")" "," type:25
      [fragment] forall (x : Nat), Eq(x,x)
```

### `universes`

```text
P196  universes:1022 ::= "@<" level ("," level)* raw(">")
      [fragment] @<u, 0>
```

### `where`

```text
P197  where:1022 ::= ident ":" type
      [fragment] T : C
```

### `tactic`

```text
P198  tactic:1022 ::= ~"arith"
      [proof] arith
P199  tactic:1024 ::= ~"calc" "(" expr ")" "{" (calc_step)* "}"
      [proof] calc (x) { == x by { rfl }; }
P200  tactic:1022 ::= ~"?" noWs rawIdent
      [proof] ?goal
```

### `term`

Host category. The syntax and binding powers come from the surrounding Lean proof language. The parser check reads `Nat` here and verifies that it is an identifier.

## Comparison with the surface design

The 0.4.1 design contains 311 lines of productions. One line quotes both `Record` and `FieldInit`. The comparison groups repeated definitions by their 155 distinct left sides. The numbered rules above define the accepted syntax. A reference below points to the relevant alternatives and their restrictions.

* `Function`, `OrdinaryFunction`, `BodyOnlyFunction`, `BlueprintFunction` (P022, P025) — Both the full header and the header borrowed from a specification start with `fn`. A colon selects the latter.
* `Procedure`, `OrdinaryProcedure`, `BodyOnlyProcedure`, `BlueprintProcedure` (P002, P006) — The same distinction applies to `proc`. A full header can omit its result and effects.
* `FnParams`, `FnParameter`, `SimpleParameter`, `Params`, `ParamsGroup`, `Binder`, `BinderName`, `ValueBinder` (P140, P141, P142, P143, P144, P145) — The shared parameter parser also recognizes bare names, `requires` parameters and missing types after modifiers. Each declaration checks its own admissible subset. A modified parameter requires a type.
* `FnReturn`, `ProcNormalReturn`, `ProcResult` (P002, P022) — The optional result includes the arrow. A specification always needs an explicit result.
* `BlueprintRef`, `Path` (P139) — A path is one or more identifiers separated by `::`. The path alone does not introduce a module declaration.
* `EffectsClause`, `ThrowsClause`, `HeaderEffect`, `HeaderType` (P002, P007, P022, P026) — Types after `effects` and `throws` use the same category as the result. The parser has a separate diagnostic entry for a procedure specification without effects.
* `BlueprintSourceDecl`, `BlueprintFunctionSource`, `BlueprintProcedureSource`, `FunctionSpecBlock`, `ProcedureSpecBlock` (P026, P007, P033) — A specification block has clauses followed by claims. It has no computation tail.
* `BinderModifier`, `Relevance` (P138) — All four modifiers share a category. Repetition and ordering reach the binder checks.
* `UniverseParams`, `GenericParams`, `GenericParam` (P022, P114) — Universe parameters are names. The parser permits an untyped generic even after modifiers. Type and mode checks follow.
* `WhereClause`, `WhereConstraint`, `TraitPath` (P197, P010) — A constraint takes a type on the right. The trait head in an implementation is a single identifier. There is no separate trait-path parser.
* `Contract`, `ProcContract`, `RequiresClause`, `RequiresHead` (P036, P162, P163) — Both declarations share clause syntax. A precondition may be anonymous. The policy, if present, precedes the semicolon.
* `FnPostClause`, `ProcPostClause`, `ProcLegacyPostClause`, `PostClause`, `PostHead`, `Assuming` (P035, P156) — The shared parser accepts the two postcondition heads and optional assumptions. Only procedures may use `on return`.
* `ByPolicy`, `ProofAttachment` (P011, P036) — The host parses a braced tactic sequence after `by`. An attachment names a path.
* `ContractExpr` (P157, P158) — A proposition contains an expression or a separately parsed equality. Its logical type is checked later.
* `GoalClause`, `GivenClause`, `GivenParam`, `GoalType` (P033, P115) — A claim names its result binder. Its optional nonempty `given` list is separate from the call arguments. The target is a type.
* `EffectAdmission`, `ProcExpr`, `DoExpr`, `ExprAtom` (P042, P043, P049) — The arrow form is parenthesized. The two block forms reset the outer token restriction. Other atoms occur directly in the expression category.
* `Record`, `FieldInit`, `ShorthandFieldName`, `PunName` (P092, P093, P111, P112, P113) — A headed record parses after an expression. A bare record is diagnosed. A pun needs a simple identifier and a following comma or closing brace. The parser also recognizes a base introduced by `..`.
* `RelativeCtorRef`, `RelativeCtorHead`, `OrdinaryCtorHead`, `OrdinaryCtorRef`, `CtorPath`, `CtorRef` (P139, P149, P150, P151, P152) — A path may have a single segment. An initial dot selects a relative constructor. That form has no explicit universe list.
* `GadtCtorPattern`, `GadtFullCtorPattern`, `PatternArgs` (P146, P147, P148, P149, P150, P151, P152) — The full form takes an optional argument list inside required parentheses. The plain path form also permits empty parentheses. The relative, level and slot forms may omit parentheses entirely. Pattern lists allow a final comma.
* `PatternInstantiation`, `PositionalPatternInstantiation`, `NamedPatternInstantiation`, `NamedPatternBinding`, `PatternBinder` (P148, P151, P164) — A slot may have a label. The grammar parses slots uniformly. Resolution checks positional versus named discipline, freshness and arity.
* `DerivesClause`, `DeriveRequest`, `DeriveArgs`, `NamedArgument`, `GeneratorOverride` (P016, P017, P040, P041) — The compact structure form accepts named arguments and a generator path. Comma and semicolon separators are allowed, including a trailing one. The corresponding enum form is diagnostic.
* `Statement` (P119, P120, P121, P122, P123, P124, P125, P126, P127, P128, P129, P130, P131, P132, P133) — The statement category distinguishes plain, mutable, discarded, starred and effectful bindings. Plain binding takes a name. Effectful binding accepts a pattern.
* `τ` — The type algebra used to describe inference is a model. Its variables are not tokens in source programs.
* `Level`, `UniverseArgs`, `Sort` (P134, P135, P184, P185, P191, P196, P201, P202, P206) — Level syntax allows a name with arguments. Checking resolves the operator and its arity. The parser also accepts plain `Type` and expression forms of sorts.
* `Lambda`, `LambdaParams`, `LambdaParam` (P047, P075, P136, P137) — Lambda parameters are names, optionally typed. There is a separate token for the nullary form. Binder modifiers and anonymous binders are unavailable here.
* `ConstRef`, `ExprPath` (P045, P046, P070, P091) — A qualified expression grows by one segment at a time. Both a universe application and a generic application attach to an expression.
* `GenericArgs`, `GenericInstantiation`, `TypeInstantiation`, `TypePath`, `TypePathSegment` (P046, P139, P168, P171, P173, P177) — A type path takes its arguments at the end. Generic arguments use the type category. A tightly joined first lambda has a dedicated alternative because `<|` is one token.
* `TypeSyntax`, `TypeExpr`, `TypeAnnotation` (P055, P140, P165, P178, P181, P182, P183) — Types use a precedence grammar. The parser also accepts plain and dependent arrows, in addition to the keyword forms. Each enclosing form supplies its own colon.
* `Pi`, `SigmaType`, `FunctionType`, `TypeList` (P165, P181, P187, P190) — The domain of `pi` needs a typed name. The domain of `sigma` may also use a typed underscore. Neither domain accepts modifiers. The function list permits a trailing comma.
* `TypeQuantifier`, `ExprQuantifier` (P203, P207) — A quantifier binds one typed name or underscore without modifiers. Its body must denote a proposition.
* `TypeImplies`, `TypeOr`, `TypeAnd`, `TypeNot` (P105, P106, P107, P108, P192, P193, P194, P195) — Implication associates to the right. Disjunction and conjunction associate to the left. The expression and type categories have parallel rules.
* `TypeApplication`, `TypeAtom` (P166, P169, P170, P174, P176, P179, P180, P182, P183, P189) — An application of a path can have empty parentheses. The postfix alternative requires an argument. Blocks, literals, borrows and a parenthesized cast also have parser entries.
* `RefineType`, `DelimitedBlock`, `PureSpecBlock` (P028, P029, P188) — A refinement takes one plain typed binder and an ordinary block. Purity and the predicate type are checked separately.
* `GenericArg`, `GenericLambda`, `GenericLambdaBody` (P168, P172, P174, P175) — A generic lambda has a body of precedence at least 51. Parentheses allow a less tightly bound expression. Literals have their own type entry.
* `ProofExpr`, `Ascription` (P055, P157, P158) — A type ascription is parenthesized. Proof positions use the expression or proposition form required by the enclosing clause.
* `Inst`, `Call`, `Args`, `Arg`, `Callee`, `ExplicitCall` (P031, P032, P044, P046, P051, P060) — An ordinary call permits an empty list. An explicit call needs at least one argument. Both accept a final comma. `using` is parsed as an expression and checked in argument position.
* `Match`, `WithMatch`, `GadtPattern`, `GadtMatchArm`, `GadtMatchArms` (P027, P052, P081, P153, P154, P155, P204, P205) — A match without a motive selects automatic elimination. `returning` selects explicit elimination, restricted to flat arms without a control transfer. `match with` has its own entry. Empty lists parse. Coverage is checked later.
* `CalcProof`, `CalcStep`, `CalcRelation`, `CalcBoolOp`, `CalcEvidence`, `CalcRhs` (P030, P159, P160, P161, P199) — An empty calculation parses and then fails with `CalcEmpty`. A step has an expression as its right side. A path relation admits universe arguments and an optional list of expressions with a lower precedence bound.
* `Block`, `Loop`, `If` (P028, P029, P071, P072, P073, P077, P079) — The alternatives separate blocks with and without a tail. A block expression with statements requires a tail. The parser also recognizes `loop`, a missing `else` and a chained `else if`.
* `While`, `Invariant`, `Decreases` (P050, P103, P126, P128) — A plain loop omits both annotations. The annotated form requires a decrease measure and allows zero or more invariants. Each annotation may supply a proof policy.
* `For` (P067, P124) — Only a single name can follow `for`. There is no invariant list on this form.
* `MethodCall`, `FieldCall` (P046, P060, P066, P090) — Both forms compose projection and call. Grouping the projection before the call selects the function stored in the field.
* `Place` (P057, P066, P074, P129) — Assignment by `:=` takes a single name. Field selection and subscripting are expression forms. The infix `=` has its own expression entry.
* `Inductive`, `ConstructorDecl` (P008, P009, P039) — The enum entries accept a name, optional type parameter names and a comma-separated constructor list. Constructors take positional types. An indexed constructor signature with a colon has no entry.
* `Mutual`, `Node`, `Hop`, `Residue` — The author grammar has no declaration forms introduced by `mutual`, `node`, `hop` or `residue`.
* `Impl` (P010, P116, P117, P118) — An implementation takes a trait name, a type and a braced list of items. There is no computed body introduced by `from comptime`.
* `DraftHole` (P104, P186, P200) — A question mark must touch its label. The same spelling occurs in expressions, types and proofs. It is distinct from a postfix question mark.

## How the grammar is checked

The check reads the registered parser descriptions, including suffixes, separators, lookahead and precedence. It compares the author and request entry sets with the roles, parses the examples for the 207 productions and checks the resulting nodes. It accounts for the 33 categories above and the host `term` interface. It then compares both editions with the generated pages byte for byte.

Surface design digest `sha256:c1c41068f83650ed35ee1f53cd3bd6ecca8d353d416f0ac9304a8b0c14130118`
