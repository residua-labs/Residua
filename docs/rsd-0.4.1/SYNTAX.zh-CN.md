# RSD 0.4.1 语法

[English](SYNTAX.md) · [RSD 0.4.1 参考手册](README.zh-CN.md)

源程序单元由一系列声明组成。下面的单元声明了一元全函数。

```rsd
fn inc(x : Nat) -> Nat { x + 1 }
```

从 `command` 出发，依次查阅 `param`、`type` 和 `block`。函数体末尾是一个 `expr`。最外层的读取器分隔各个声明，检查可用入口，在展开前规范化语法。例如，给模式加括号只改变分组，不会增加构造子。标识符末尾紧邻的 `?` 可以分离出来，表示错误传播。

## 如何阅读文法

每个编号行给出一条解析器产生式。下一行给出该式的用途和对应语法类别的完整示例。片段中可以含有未绑定的名字。示例通过解析仅说明形状符合文法，能否在程序中使用由声明检查决定。

* **声明**可作为作者命令的起点。**请求**属于单独的绑定、证据或交付接口。**诊断**形式识别特定错误，供检查器解释。
* **片段**嵌套在其他形式中。**证明**可用于策略序列。**独立**形式有类别解析器，但不能从作者命令进入。独立的契约产生式不扩展函数头允许的子句。
* 引号内是词元。并列表示顺序，圆括号表示分组，`|` 分隔可选分支，`?`、`*` 和 `+` 分别表示可选、零次或多次、一次或多次。引号中的运算符一律表示字面词元。
* 左侧类别后的数字是产生式的结合强度，右侧类别后的数字则是该位置要求的最低结合强度。省略时为零。后缀规则以左操作数开头。例如 `expr:65 "+" expr:66` 让加法左结合。候选重叠时，宿主解析器根据词元、优先级、消耗的输入长度和解析器优先级处理。这里的排列顺序仅供查阅。
* `ident`、`num`、`str` 和 `char` 分别使用 Lean 的标识符、数字、字符串和字符词法。`rawIdent` 在检查关键字前扫描标识符。`noWs` 要求相邻。`raw(">")` 只消费一个右尖括号，再跳过尾随空白，因而两层嵌套的应用可以用 `>>` 收尾。
* 引号前的 `&` 和 `~` 都要求精确匹配该词，并且不把它设为全局保留字。前者还把标识符登记为可能的起始词元。`ahead(p)` 探看 `p`，不消耗输入。`try(p)` 在失败时恢复输入位置。
* `stop(t, p)` 为 `p` 设置禁用词元。例如，循环体的左花括号就不会被当作记录后缀。`open(p)` 在局部解除限制。
* `tacticSeqBracketed` 将花括号包围的证明交给 Lean 的策略解析器。宿主 `term` 类别可为证明脚本和语法引用嵌入 `Nat` 等普通 Lean 项。宿主的语法引用及展开适配器不属于作者语言。
* 字段简写的示例带有外围记录，以提供所需的分隔符。在声明头中，用作类型的块须加圆括号，如 `-> ({ Nat })`。文法检查会核对这个例子的两棵语法树。读取器在类型检查前选定类型分组的读法。

## 按类别查阅产生式

### `command`

```text
P001  command:1022 ::= &"spec" &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type (&"throws" type)? ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [诊断] spec proc work() -> Nat {}
P002  command:1022 ::= &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? (&"effects" type)? (&"throws" type)? ("where" where ("," where)*)? (clause)* block
      [声明] proc work() -> Nat effects E { 0 }
P003  command:1022 ::= &"proc" ident ":" path ((&"effects" type | &"throws" type))+ block
      [诊断] proc work : P effects E { 0 }
P004  command:1022 ::= &"proc" ident ":" path (clause)+ block
      [诊断] proc work : P requires h : p; { 0 }
P005  command:1022 ::= &"proc" ident ":" path "->" type block
      [诊断] proc work : P -> Nat { 0 }
P006  command:1022 ::= &"proc" ident ":" path block
      [声明] proc work : P { 0 }
P007  command:1022 ::= &"spec" &"proc" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type &"effects" type (&"throws" type)? ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [声明] spec proc work() -> Nat effects E {}
P008  command:1024 ::= "enum" ident "{" (ctor ("," ctor)*)? "}"
      [声明] enum Color { red, blue }
P009  command:1024 ::= "enum" ident "<" ident ("," ident)* ">" "{" (ctor ("," ctor)*)? "}"
      [声明] enum Opt<T> { nil, just(T) }
P010  command:1024 ::= "impl" ident "for" type "{" (item (";" item)*)? "}"
      [声明] impl HasSize for Box { fn size(x : Box) -> Nat { 1 } }
P011  command:1022 ::= "prove" path "by" tacticSeqBracketed
      [声明] prove f::ok by { rfl }
P012  command:1024 ::= "struct" ident "{" (field ("," field)*)? "}"
      [声明] struct Box { val : Nat }
P013  command:1024 ::= "struct" ident "<" ident ("," ident)* ">" "{" (field ("," field)*)? "}"
      [声明] struct Box<T> { val : T }
P014  command:1024 ::= "trait" ident "(" param ("," param)* ")" "{" (item (";" item)*)? "}"
      [声明] trait HasSize(T : Type) { fn size(x : T) -> Nat }
P015  command:1024 ::= "trait" ident "{" (item (";" item)* ";"?)? "}"
      [声明] trait HasSize { fn size(x : Self) -> Nat; }
P016  command:1024 ::= "struct" ident ~"derives" derive ("," derive)* "{" ((try(field (";" | ","))))* (field)? "}"
      [声明] struct Box derives Eq { val : Nat }
P017  command:1024 ::= "enum" ident ~"derives" derive ("," derive)* "{" ctor ("," ctor)* "}"
      [诊断] enum Color derives Eq { red, blue }
P018  command:1022 ::= &"bind" ident "for" ident "::" ident ":=" expr ("," expr)*
      [请求] bind b for f::ok := x
P019  command:1022 ::= &"deliver" ident "for" ident ~"image" num ~"entry" ident ~"provenance" str (~"entryOnly")?
      [请求] deliver b for f image 7 entry f provenance "example"
P020  command:1022 ::= &"witness" ident "for" ident "::" ident "by" tacticSeqBracketed
      [请求] witness b for f::ok by { rfl }
P021  command:1022 ::= "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? ("where" where ("," where)*)? (clause)* (claim)+ block
      [诊断] fn f() -> Nat satisfies ok(y) : True; { 1 }
P022  command:1022 ::= "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" ("->" type)? ("where" where ("," where)*)? (clause)* block
      [声明] fn inc(x : Nat) -> Nat { x + 1 }
P023  command:1022 ::= "fn" ident ":" path (clause)+ block
      [诊断] fn f : P requires h : p; { 0 }
P024  command:1022 ::= "fn" ident ":" path "->" type block
      [诊断] fn f : P -> Nat { 0 }
P025  command:1022 ::= "fn" ident ":" path block
      [声明] fn f : P { 0 }
P026  command:1022 ::= &"spec" "fn" ident ("@<" ident ("," ident)* ">")? ("<" generic ("," generic)* ","? ">")? "(" (param ("," param)* ","?)? ")" "->" type ("where" where ("," where)*)? "{" (clause)* (claim)* "}"
      [声明] spec fn f(x : Nat) -> Nat { ensures ok(y) : y = x; }
```

### `arm`

```text
P027  arm:1022 ::= pat "=>" expr
      [片段] just(x) => x
```

### `block`

```text
P028  block:1024 ::= "{" (statement)* "}"
      [片段] { let x = 1; }
P029  block:1024 ::= "{" (statement)* expr "}"
      [片段] { let x = 1; x }
```

### `calc_step`

```text
P030  calc_step:1022 ::= relation expr ("by" tacticSeqBracketed)? ";"
      [片段] == y by { rfl };
```

### `callee`

```text
P031  callee:1024 ::= "(" expr ")"
      [片段] (f)
P032  callee:1022 ::= path (universes)? ("::<" type ("," type)* ","? raw(">"))?
      [片段] Ns::f::<Nat>
```

### `claim`

```text
P033  claim:1022 ::= &"satisfies" ident "(" ident ")" (~"given" "(" given ("," given)* ","? ")")? ":" type ";"
      [片段] satisfies ok(y) given (h : True) : True;
```

### `clause`

```text
P034  clause:1022 ::= &"checked" "=" ~"true" ";"
      [诊断] checked = true;
P035  clause:1024 ::= "ensures" (~"on" "return")? post_head (~"assuming" ident ("," ident)*)? ":" prop ";"
      [片段] ensures ok(y) : y = x;
P036  clause:1024 ::= "requires" req ("by" tacticSeqBracketed)? ";"
      [片段] requires pos : x > 0;
```

### `contract`

```text
P037  contract:1024 ::= "ensures" ident "(" ident ")" ":" prop ";"
      [独立] ensures ok(y) : y = x;
P038  contract:1024 ::= "requires" ident ":" prop ";"
      [独立] requires pos : x > 0;
```

### `ctor`

```text
P039  ctor:1022 ::= ident ("(" type ("," type)* ")")?
      [片段] just(T)
```

### `derive`

```text
P040  derive:1022 ::= path ("(" derive_arg ("," derive_arg)* ","? ")")? (~"using" path)?
      [片段] Eq(key = x) using eqKey
```

### `derive_arg`

```text
P041  derive_arg:1022 ::= ident "=" expr
      [片段] key = x
```

### `expr`

```text
P042  expr:1024 ::= "(" "<-" expr ")"
      [片段] (<- read())
P043  expr:1024 ::= "do" open(block)
      [片段] do { 0 }
P044  expr:1024 ::= &"explicit" callee "(" expr ("," expr)* ","? ")"
      [片段] explicit f(x, y)
P045  expr:1024 ::= expr:1024 universes
      [片段] f@<u>
P046  expr:1024 ::= expr:1024 "::<" type ("," type)* ","? raw(">")
      [片段] f::<Nat>
P047  expr:1024 ::= "||" expr
      [片段] || 0
P048  expr:1024 ::= num noWs ~"nat"
      [片段] 1nat
P049  expr:1024 ::= &"proc" open(block)
      [片段] proc { 0 }
P050  expr:1022 ::= "while" stop("{", expr) (&"invariant" ident ":" expr ("by" tacticSeqBracketed)? ";")* &"decreases" expr ("by" tacticSeqBracketed)? ";" block
      [片段] while c invariant i : p; decreases n; { 0 }
P051  expr:1024 ::= "using" ident "=" expr
      [片段] using x = y
P052  expr:1024 ::= "match" "with" "(" expr ")" "{" (arm ("," arm)* ","?)? "}"
      [片段] match with (x) { just(y) => y }
P053  expr:65 ::= expr:65 "+" expr:66
      [片段] x + y
P054  expr:35 ::= expr:35 "&&" expr:36
      [片段] p && q
P055  expr:1024 ::= "(" expr ":" type ")"
      [片段] (x : Nat)
P056  expr:65 ::= expr:65 "++" expr:66
      [片段] xs ++ ys
P057  expr:50 ::= expr:51 "=" expr:51
      [片段] x = y
P058  expr:1024 ::= "&" expr:1024
      [片段] &x
P059  expr:1024 ::= "&" "mut" expr:1024
      [片段] &mut x
P060  expr:1024 ::= expr:1024 "(" open((expr ("," expr)* ","?)?) ")"
      [片段] f(x)
P061  expr:58 ::= expr:58 "^" expr:59
      [片段] x ^ y
P062  expr:60 ::= expr:60 "as" type
      [片段] x as Nat
P063  expr:1024 ::= char
      [片段] 'a'
P064  expr:70 ::= expr:70 "/" expr:71
      [片段] x / y
P065  expr:50 ::= expr:51 "==" expr:51
      [片段] x == y
P066  expr:1024 ::= expr:1024 "." ident
      [片段] x .field
P067  expr:1022 ::= "for" ident "in" stop("{", expr) block
      [片段] for x in xs { f(x) }
P068  expr:50 ::= expr:51 ">=" expr:51
      [片段] x >= y
P069  expr:50 ::= expr:51 ">" expr:51
      [片段] x > y
P070  expr:1024 ::= ident
      [片段] x
P071  expr:1022 ::= "if" stop("{", expr) block "else" block
      [片段] if c { x } else { y }
P072  expr:1022 ::= "if" stop("{", expr) block "else" ahead("if") expr
      [片段] if c { x } else if d { y } else { z }
P073  expr:1022 ::= "if" stop("{", expr) block
      [片段] if c { x }
P074  expr:1024 ::= expr:1024 "[" expr "]"
      [片段] xs[i]
P075  expr:20 ::= "|" lparam ("," lparam)* ","? "|" expr:20
      [片段] |x : Nat| x
P076  expr:50 ::= expr:51 "<=" expr:51
      [片段] x <= y
P077  expr:1024 ::= "{" (statement)+ expr "}"
      [片段] { let x = 1; x }
P078  expr:1024 ::= "[" (expr ("," expr)*)? "]"
      [片段] [x, y]
P079  expr:1022 ::= &"loop" block
      [片段] loop { break; }
P080  expr:50 ::= expr:51 "<" expr:51
      [片段] x < y
P081  expr:1024 ::= "match" stop("{", expr) "{" (arm ("," arm)* ","?)? "}"
      [片段] match x { just(y) => y, _ => 0 }
P082  expr:70 ::= expr:70 "%" expr:71
      [片段] x % y
P083  expr:70 ::= expr:70 "*" expr:71
      [片段] x * y
P084  expr:50 ::= expr:51 "!=" expr:51
      [片段] x != y
P085  expr:75 ::= "-" expr:75
      [片段] -x
P086  expr:1024 ::= "!" expr:1024
      [片段] !p
P087  expr:1024 ::= "null"
      [片段] null
P088  expr:1024 ::= num
      [片段] 42
P089  expr:30 ::= expr:30 "||" expr:31
      [片段] p || q
P090  expr:1024 ::= "(" open(expr) ")"
      [片段] (x)
P091  expr:1024 ::= expr:1024 "::" ident
      [片段] Ns::x
P092  expr:1024 ::= "{" fieldval ("," fieldval)* "}"
      [诊断] { val : x }
P093  expr:1024 ::= expr:1024 try("{" fieldval) ((try("," fieldval)))* (",")? "}"
      [片段] Box { val : x }
P094  expr:1022 ::= "return" expr
      [片段] return x
P095  expr:75 ::= expr:75 "<<" expr:76
      [片段] x << n
P096  expr:75 ::= expr:75 ">>" expr:76
      [片段] x >> n
P097  expr:1024 ::= str
      [片段] "hello"
P098  expr:50 ::= expr:51 "===" expr:51
      [片段] x === y
P099  expr:50 ::= expr:51 "!==" expr:51
      [片段] x !== y
P100  expr:65 ::= expr:65 "-" expr:66
      [片段] x - y
P101  expr:1024 ::= expr:1024 "?"
      [片段] f(x)?
P102  expr:1024 ::= expr:1024 "." num
      [片段] pair.0
P103  expr:1022 ::= "while" stop("{", expr) block
      [片段] while c { f(x) }
P104  expr:1024 ::= "?" noWs rawIdent
      [片段] ?answer
P105  expr:28 ::= expr:28 "and" expr:29
      [片段] p and q
P106  expr:26 ::= expr:27 "implies" expr:26
      [片段] p implies q
P107  expr:29 ::= &"not" expr:29
      [片段] not p
P108  expr:27 ::= expr:27 "or" expr:28
      [片段] p or q
P109  expr:1024 ::= num noWs ~"u64"
      [片段] 1u64
P201  expr:1024 ::= ("Type" | "Sort") "<" level raw(">")
      [片段] Sort<succ(0)>
P202  expr:1024 ::= ("Type" | "Prop")
      [片段] Prop
P203  expr:25 ::= ("forall" | "exists") "(" (ident | "_") ":" type ")" "," expr:25
      [片段] exists (n : Nat), Eq(n,n)
P204  expr:1024 ::= "match" stop("{", expr) ~"returning" "(" expr ")" "{" (arm ("," arm)* ","?)? "}"
      [片段] match x returning (|a| Nat) { .Zero => 0, .Succ(n) => n }
```

### `field`

```text
P110  field:1022 ::= ident ":" type
      [片段] val : Nat
```

### `fieldval`

```text
P111  fieldval:1022 ::= try(ident ahead(("," | "}")))
      [片段] Box { val }
P112  fieldval:1022 ::= ".." expr
      [片段] ..other
P113  fieldval:1022 ::= ident ":" expr
      [片段] val : x
```

### `generic`

```text
P114  generic:1022 ::= (mode)* ident (":" type)?
      [片段] implicit T : Type
```

### `given`

```text
P115  given:1022 ::= ident ":" type
      [片段] h : True
```

### `item`

```text
P116  item:1022 ::= "fn" ident "(" (param ("," param)*)? ")" "->" type block
      [片段] fn size(x : Box) -> Nat { 1 }
P117  item:1022 ::= "fn" ident ":" type
      [片段] fn size : Nat
P118  item:1022 ::= "fn" ident "(" (param ("," param)*)? ")" "->" type
      [片段] fn size(x : T) -> Nat
```

### `statement`

```text
P119  statement:1024 ::= "let" pat "<-" expr ";"
      [片段] let x <- read();
P120  statement:1024 ::= "let" pat "<-?" expr ";"
      [片段] let x <-? read();
P121  statement:1024 ::= "break" ";"
      [片段] break;
P122  statement:1024 ::= "continue" ";"
      [片段] continue;
P123  statement:1024 ::= "fail" expr ";"
      [片段] fail err;
P124  statement:1022 ::= "for" ident "in" stop("{", expr) block
      [片段] for x in xs { f(x) }
P125  statement:1024 ::= "let" "_" "=" expr ";"
      [片段] let _ = f(x);
P126  statement:1022 ::= "while" stop("{", expr) (&"invariant" ident ":" expr ("by" tacticSeqBracketed)? ";")* &"decreases" expr ("by" tacticSeqBracketed)? ";" block
      [片段] while c decreases n; { f(x) }
P127  statement:1024 ::= "return" ";"
      [片段] return;
P128  statement:1022 ::= "while" stop("{", expr) block
      [片段] while c { f(x) }
P129  statement:1022 ::= try(ident ":=" expr ";")
      [片段] x := y;
P130  statement:1024 ::= "let" "mut" ident (":" type)? "=" expr ";"
      [片段] let mut x : Nat = 0;
P131  statement:1024 ::= "let" ident (":" type)? "=" expr ";"
      [片段] let x = 0;
P132  statement:1024 ::= "let*" ident "=" expr ";"
      [片段] let* x = f();
P133  statement:1022 ::= try(expr ";")
      [片段] f(x);
```

### `level`

```text
P134  level:1022 ::= ident ("(" level ("," level)* ")")?
      [片段] max(u, v)
P135  level:1022 ::= num
      [片段] 0
```

### `lparam`

```text
P136  lparam:1022 ::= ident
      [片段] x
P137  lparam:1022 ::= ident ":" type
      [片段] x : Nat
```

### `mode`

```text
P138  mode:1022 ::= (&"implicit" | (&"comptime" | (&"retained" | &"erased")))
      [片段] implicit
```

### `path`

```text
P139  path:1022 ::= ident (("::" ident))*
      [片段] Ns::x
```

### `param`

```text
P140  param:1022 ::= ident ":" type
      [片段] x : Nat
P141  param:1022 ::= ident
      [片段] x
P142  param:1022 ::= "requires" ident ":" prop
      [片段] requires h : p
P143  param:1022 ::= (mode)+ (ident | "_")
      [诊断] implicit x
P144  param:1022 ::= "_" ":" type
      [片段] _ : Nat
P145  param:1022 ::= (mode)+ (ident | "_") ":" type
      [片段] implicit x : Nat
```

### `pat`

```text
P146  pat:1024 ::= &"explicit" path "(" (pat ("," pat)* ","?)? ")"
      [片段] explicit Opt::just(T, x)
P147  pat:1024 ::= &"explicit" path universes "(" (pat ("," pat)* ","?)? ")"
      [片段] explicit Opt::just@<u>(T, x)
P148  pat:1022 ::= path "::<" slot_binding ("," slot_binding)* ">" ("(" (pat ("," pat)* ","?)? ")")?
      [片段] Opt::just::<T = U>(x)
P149  pat:1024 ::= path universes ("(" (pat ("," pat)* ","?)? ")")?
      [片段] Opt::just@<u>(x)
P150  pat:1022 ::= "." ident ("(" (pat ("," pat)* ","?)? ")")?
      [片段] .just(x)
P151  pat:1022 ::= "." ident "::<" slot_binding ("," slot_binding)* ">" ("(" (pat ("," pat)* ","?)? ")")?
      [片段] .just::<U>(x)
P152  pat:1024 ::= path "(" (pat ("," pat)* ","?)? ")"
      [片段] Opt::just(x)
P153  pat:1024 ::= path
      [片段] x
P154  pat:1024 ::= num
      [片段] 1
P155  pat:1024 ::= "_"
      [片段] _
P205  pat:1024 ::= "(" pat ")"
      [片段] (.some(x))
```

### `post_head`

```text
P156  post_head:1022 ::= (ident)? "(" ident ")"
      [片段] ok(y)
```

### `prop`

```text
P157  prop:1022 ::= expr:51 "=" expr:51
      [片段] x = y
P158  prop:1022 ::= expr
      [片段] p
```

### `relation`

```text
P159  relation:1022 ::= ("==" | ("!=" | ("<" | ("<=" | (">" | ">=")))))
      [片段] ==
P160  relation:1022 ::= path (universes)? ("::<" expr:51 ("," expr:51)* ">")?
      [片段] Eq@<u>::<T>
P161  relation:1024 ::= "(" expr ")"
      [片段] (rel)
```

### `req`

```text
P162  req:1022 ::= prop
      [片段] p
P163  req:1022 ::= ident ":" prop
      [片段] h : p
```

### `slot_binding`

```text
P164  slot_binding:1022 ::= (try(ident "="))? (ident | "_")
      [片段] T = U
```

### `type`

```text
P165  type:1024 ::= "fn" "(" (type ("," type)* ","?)? ")" "->" type:25
      [片段] fn(Nat) -> Nat
P166  type:1024 ::= type:1024 "(" expr ("," expr)* ","? ")"
      [片段] (F)(x)
P167  type:1024 ::= "(" "{" type "}" ")"
      [片段] ({Nat})
P168  type:1024 ::= path "<|" lparam ("," lparam)* ","? "|" expr:51 (("," type))* raw(">")
      [片段] F<|x| x>
P169  type:1024 ::= block
      [片段] { x }
P170  type:1024 ::= "do" block
      [片段] do { x }
P171  type:1024 ::= path "::<" type ("," type)* ","? raw(">")
      [片段] F::<Nat>
P172  type:1024 ::= "|" lparam ("," lparam)* ","? "|" expr:51
      [片段] |x| x
P173  type:1024 ::= path universes (("<" | "::<") type ("," type)* ","? raw(">"))?
      [片段] F@<u><Nat>
P174  type:1024 ::= (num | (str | char))
      [片段] 1
P175  type:1024 ::= "||" expr:51
      [片段] || x
P176  type:1024 ::= "(" expr:61 "as" type ")"
      [片段] (x as Nat)
P177  type:1024 ::= path "<" type ("," type)* ","? raw(">")
      [片段] List<Nat>
P178  type:25 ::= type:26 "->" type:25
      [片段] Nat -> Nat
P179  type:1022 ::= "&" type
      [片段] &Nat
P180  type:1022 ::= "&" "mut" type
      [片段] &mut Nat
P181  type:25 ::= "(" ident ":" type ")" "->" type:25
      [片段] (x : Nat) -> Fin(x)
P182  type:1024 ::= path
      [片段] Nat
P183  type:1024 ::= "(" type ")"
      [片段] (Nat)
P184  type:1024 ::= "Prop"
      [片段] Prop
P185  type:1024 ::= "Type"
      [片段] Type
P186  type:1024 ::= "?" noWs rawIdent
      [片段] ?result
P187  type:25 ::= &"sigma" "(" (ident | "_") ":" type ")" "->" type:25
      [片段] sigma (x : Nat) -> Fin(x)
P188  type:1024 ::= &"refine" "(" (ident | "_") ":" type ")" block
      [片段] refine (x : Nat) { x > 0 }
P189  type:1024 ::= path "(" (expr ("," expr)* ","?)? ")"
      [片段] Fin(x)
P190  type:1024 ::= &"pi" "(" ident ":" type ")" "->" type:25
      [片段] pi (x : Nat) -> Fin(x)
P191  type:1024 ::= ("Type" | "Sort") "<" (ident | num) raw(">")
      [片段] Type<u>
P192  type:28 ::= type:28 "and" type:29
      [片段] P and Q
P193  type:26 ::= type:27 "implies" type:26
      [片段] P implies Q
P194  type:29 ::= &"not" type:29
      [片段] not P
P195  type:27 ::= type:27 "or" type:28
      [片段] P or Q
P206  type:1024 ::= ("Type" | "Sort") "<" ident "(" level ("," level)* ")" raw(">")
      [片段] Type<max(u, v)>
P207  type:25 ::= ("forall" | "exists") "(" (ident | "_") ":" type ")" "," type:25
      [片段] forall (x : Nat), Eq(x,x)
```

### `universes`

```text
P196  universes:1022 ::= "@<" level ("," level)* raw(">")
      [片段] @<u, 0>
```

### `where`

```text
P197  where:1022 ::= ident ":" type
      [片段] T : C
```

### `tactic`

```text
P198  tactic:1022 ::= ~"arith"
      [证明] arith
P199  tactic:1024 ::= ~"calc" "(" expr ")" "{" (calc_step)* "}"
      [证明] calc (x) { == x by { rfl }; }
P200  tactic:1022 ::= ~"?" noWs rawIdent
      [证明] ?goal
```

### `term`

宿主类别。语法和结合强度由外围 Lean 证明语言提供。解析检查在这里读取 `Nat` 并核实它是标识符。

## 与表面语法设计的对照

0.4.1 的设计稿含 311 行产生式，其中一行同时引用了 `Record` 和 `FieldInit`。本节按 155 个不同的左部合并重复定义。上面的编号规则界定可解析的语法。下面列出对应分支及其限制。

* `Function`、`OrdinaryFunction`、`BodyOnlyFunction`、`BlueprintFunction` (P022, P025) — 完整头和引用规格的简写都以 `fn` 开头，冒号选择后者。
* `Procedure`、`OrdinaryProcedure`、`BodyOnlyProcedure`、`BlueprintProcedure` (P002, P006) — 过程用 `proc` 作同样的区分。完整头可省略结果和效果。
* `FnParams`、`FnParameter`、`SimpleParameter`、`Params`、`ParamsGroup`、`Binder`、`BinderName`、`ValueBinder` (P140, P141, P142, P143, P144, P145) — 参数解析器还识别裸名、`requires` 参数和修饰符后缺类型的形式。各声明各自检查可用子集。带修饰符的参数必须写类型。
* `FnReturn`、`ProcNormalReturn`、`ProcResult` (P002, P022) — 省略结果时一并省略箭头。规格必须显式写出结果。
* `BlueprintRef`、`Path` (P139) — 路径由一个或多个标识符组成，段间使用 `::`。路径本身不声明模块。
* `EffectsClause`、`ThrowsClause`、`HeaderEffect`、`HeaderType` (P002, P007, P022, P026) — 效果、异常与结果共用类型类别。过程规格缺少效果时有独立诊断入口。
* `BlueprintSourceDecl`、`BlueprintFunctionSource`、`BlueprintProcedureSource`、`FunctionSpecBlock`、`ProcedureSpecBlock` (P026, P007, P033) — 规格块先列契约子句，再列性质声明，不含计算尾表达式。
* `BinderModifier`、`Relevance` (P138) — 四种修饰符共用一个类别。重复和顺序交给绑定检查。
* `UniverseParams`、`GenericParams`、`GenericParam` (P022, P114) — 宇宙参数是名字。语法允许带修饰符的泛型参数暂缺类型，随后检查类型和模式。
* `WhereClause`、`WhereConstraint`、`TraitPath` (P197, P010) — 约束右侧是类型。实现中的特征头是单个标识符，没有单独的特征路径类别。
* `Contract`、`ProcContract`、`RequiresClause`、`RequiresHead` (P036, P162, P163) — 两种声明共用子句语法。前置条件可匿名。可选证明策略写在分号之前。
* `FnPostClause`、`ProcPostClause`、`ProcLegacyPostClause`、`PostClause`、`PostHead`、`Assuming` (P035, P156) — 共用解析器接受两种后置条件头和可选假设。只有过程能写 `on return`。
* `ByPolicy`、`ProofAttachment` (P011, P036) — 宿主解析 `by` 后用花括号括起的策略序列。证明附着到一个具名路径。
* `ContractExpr` (P157, P158) — 命题可以是表达式，也可以是单独解析的等式。逻辑类型由后续步骤检查。
* `GoalClause`、`GivenClause`、`GivenParam`、`GoalType` (P033, P115) — 性质声明显式命名结果绑定变量。可选的非空 `given` 列表与调用实参分开。目标是类型。
* `EffectAdmission`、`ProcExpr`、`DoExpr`、`ExprAtom` (P042, P043, P049) — 接入箭头必须用圆括号包围。两种块形式都会重置外层的词元限制。其余原子直接列在表达式类别下。
* `Record`、`FieldInit`、`ShorthandFieldName`、`PunName` (P092, P093, P111, P112, P113) — 带头记录可以跟在表达式后。无头记录触发诊断。简写须用简单标识符，其后紧跟逗号或右花括号。解析器还识别 `..` 引导的基记录。
* `RelativeCtorRef`、`RelativeCtorHead`、`OrdinaryCtorHead`、`OrdinaryCtorRef`、`CtorPath`、`CtorRef` (P139, P149, P150, P151, P152) — 路径可只有一段。起始点号表示相对构造子，该写法不带显式宇宙列表。
* `GadtCtorPattern`、`GadtFullCtorPattern`、`PatternArgs` (P146, P147, P148, P149, P150, P151, P152) — 完整形式须写括号，括号内可空。普通路径也允许空括号。相对形式、带宇宙或带槽的形式可省略括号。模式列表允许尾逗号。
* `PatternInstantiation`、`PositionalPatternInstantiation`、`NamedPatternInstantiation`、`NamedPatternBinding`、`PatternBinder` (P148, P151, P164) — 模式槽可带标签。语法统一解析各槽。解析名字时检查位置与具名方式、新鲜性和元数。
* `DerivesClause`、`DeriveRequest`、`DeriveArgs`、`NamedArgument`、`GeneratorOverride` (P016, P017, P040, P041) — 紧凑结构形式接受具名实参和生成器路径。可用逗号或分号分隔字段，最后的分隔符可省略。枚举的对应形式用于诊断。
* `Statement` (P119, P120, P121, P122, P123, P124, P125, P126, P127, P128, P129, P130, P131, P132, P133) — 语句区分普通、可变、丢弃、带星号和效果绑定。普通绑定接名字，效果绑定可接模式。
* `τ` — 推断规则中使用的类型代数是一种模型，其中的变量不属于源程序的词元。
* `Level`、`UniverseArgs`、`Sort` (P134, P135, P184, P185, P191, P196, P201, P202, P206) — 宇宙层级的语法允许名字带参数，检查时再解析运算符及其元数。解析器还接受单独的 `Type` 以及表达式位置上的分类。
* `Lambda`、`LambdaParams`、`LambdaParam` (P047, P075, P136, P137) — 匿名函数的形参须具名，类型可省。零参数形式有独立词元。此处不能写绑定修饰符或匿名形参。
* `ConstRef`、`ExprPath` (P045, P046, P070, P091) — 限定表达式逐段扩展，宇宙实参和泛型实参都可附在表达式之后。
* `GenericArgs`、`GenericInstantiation`、`TypeInstantiation`、`TypePath`、`TypePathSegment` (P046, P139, P168, P171, P173, P177) — 类型路径只在末尾接实参。泛型实参使用类型类别。紧邻左尖括号的首个匿名函数有专用分支，因为 `<|` 是一个词元。
* `TypeSyntax`、`TypeExpr`、`TypeAnnotation` (P055, P140, P165, P178, P181, P182, P183) — 类型使用优先级文法。除关键字形式外，解析器也接受普通箭头和依赖箭头。冒号由外围形式引入。
* `Pi`、`SigmaType`、`FunctionType`、`TypeList` (P165, P181, P187, P190) — 依赖函数 `pi` 的定义域需要带类型的名字。依赖对 `sigma` 还允许带类型的下划线。两处都不接受修饰符。函数类型的形参列表允许尾逗号。
* `TypeQuantifier`、`ExprQuantifier` (P203, P207) — 每个量词绑定一个带类型的名字或下划线，不带修饰符。其主体必须表示命题。
* `TypeImplies`、`TypeOr`、`TypeAnd`、`TypeNot` (P105, P106, P107, P108, P192, P193, P194, P195) — 蕴含右结合，析取和合取左结合。表达式与类型各有对应规则。
* `TypeApplication`、`TypeAtom` (P166, P169, P170, P174, P176, P179, P180, P182, P183, P189) — 路径应用可用空括号，后缀应用则需要实参。块、字面量、借用和带括号的转换也有解析入口。
* `RefineType`、`DelimitedBlock`、`PureSpecBlock` (P028, P029, P188) — 精化类型接一个普通带类型绑定和一个常规块，纯性与谓词类型另行检查。
* `GenericArg`、`GenericLambda`、`GenericLambdaBody` (P168, P172, P174, P175) — 泛型匿名函数的主体要求优先级至少为 51。优先级较低的表达式可用括号包围。字面量有单独的类型入口。
* `ProofExpr`、`Ascription` (P055, P157, P158) — 类型标注要带括号。证明位置由所在子句决定使用表达式还是命题形式。
* `Inst`、`Call`、`Args`、`Arg`、`Callee`、`ExplicitCall` (P031, P032, P044, P046, P051, P060) — 普通调用可用空列表，显式调用至少需要一个实参。两者都允许尾逗号。`using` 按表达式解析，在实参位置检查。
* `Match`、`WithMatch`、`GadtPattern`、`GadtMatchArm`、`GadtMatchArms` (P027, P052, P081, P153, P154, P155, P204, P205) — 省略动机时匹配自动消去，写出 `returning` 则选择显式消去，只支持没有控制转移的单层分支。`match with` 有独立入口。允许解析空分支列表，覆盖性另行检查。
* `CalcProof`、`CalcStep`、`CalcRelation`、`CalcBoolOp`、`CalcEvidence`、`CalcRhs` (P030, P159, P160, P161, P199) — 空推算可以解析，随后以 `CalcEmpty` 拒绝。每步的右侧是表达式。路径关系可带宇宙实参，并可附带有优先级下限的表达式列表。
* `Block`、`Loop`、`If` (P028, P029, P071, P072, P073, P077, P079) — 块按有无尾表达式分成两种形式。含语句的块表达式需要尾表达式。解析器还识别 `loop`、省略 `else` 和串联的 `else if`。
* `While`、`Invariant`、`Decreases` (P050, P103, P126, P128) — 普通循环省略两类标注。带标注的循环必须给出下降度量，可写零个或多个不变量。每条标注可提供证明策略。
* `For` (P067, P124) — 这里的 `for` 只绑定一个名字，不接不变量列表。
* `MethodCall`、`FieldCall` (P046, P060, P066, P090) — 两种形式都由投影和调用组合而成。先把投影用括号包围，再调用，选择的是字段中存放的函数。
* `Place` (P057, P066, P074, P129) — 使用 `:=` 的赋值只接单个名字。字段选择与下标是表达式形式。中缀 `=` 有单独的表达式入口。
* `Inductive`、`ConstructorDecl` (P008, P009, P039) — 枚举接受名字、可选类型形参名和逗号分隔的构造子列表。构造子按位置列出类型。带冒号的索引构造子签名没有解析入口。
* `Mutual`、`Node`、`Hop`、`Residue` — 作者文法没有以 `mutual`、`node`、`hop` 或 `residue` 引导的声明。
* `Impl` (P010, P116, P117, P118) — 实现声明接一个特征名、一个类型和花括号包围的成员列表。没有以 `from comptime` 开头的计算式主体。
* `DraftHole` (P104, P186, P200) — 问号须与标签相邻。表达式、类型和证明中的占位符写法相同，和后缀问号有别。

## 文法的核对方法

核对时读取已注册的解析器描述，包括后缀、分隔符、前瞻及优先级。检查器核对作者和请求入口与用途的对应关系，逐一解析 207 条产生式的示例并检查所得节点，覆盖上面 33 个类别和宿主 `term` 接口。最后将两个语种的文档与生成结果逐字节比较。

表面语法设计稿摘要 `sha256:c1c41068f83650ed35ee1f53cd3bd6ecca8d353d416f0ac9304a8b0c14130118`
