# 展开与证明义务

[English](ELABORATION.md) · [RSD 0.4.1 参考手册](README.zh-CN.md)

## 阅读方法

展开将已解析的语法形式转换为有类型的 Lean 项或声明。证明义务是需要给出相应项的类型。部分义务可在展开时解决，其余需要作者提供证据。拒绝时不会生成已接纳的项。

各组按[语法章](SYNTAX.zh-CN.md)中的编号标识对应产生式。片段用于展示语法，包括尚未完成和会被拒绝的形式。它们需要规则中说明的外围声明和类型。函数名链接到本章末尾的声明身份。

## 读取源程序单元

### 源程序顺序

**核心项**

按顺序读取命令。规范化表达式词元，在前序命令形成的环境中展开当前命令。声明向环境添加常量或规格。

**检查与证明义务**

拒绝解析器为恢复错误而生成的语法树及不可用的命令形式。出现错误时保留诊断并回滚失败的命令。

**相关函数**

[`readInput`](#e055) · [`parseUnit`](#e066) · [`checkCommand`](#e067) · [`elaborateOne`](#e069) · [`prepare`](#e114) · [`expressionTokens`](#e115)

### 声明检查

**核心项**

接纳定义时加入闭合的类型和值。命题的证据以定理形式加入。每项实现都要重新核对调用接口和已安装的值。

**检查与证明义务**

闭合自由变量和元变量，解出宇宙层级，检查运算符限制和擦除条件，核查依赖闭包。证明占位符不能使声明闭合。

**相关函数**

[`install`](#e061) · [`audit`](#e070) · [`checkTypedOps`](#e110) · [`checkRelevance`](#e045) · [`checkInstantiation`](#e046)

## 函数、过程与规格

### P022

```text
P022  fn inc(x : Nat) -> Nat { x + 1 }
```

**核心项**

设函数头的依赖参数列为 `Γ`、结果类型为 `A`，安装 `f : Π Γ, A := fun Γ => body`。自调用交给 Lean 的递归定义处理器。在允许推断的片段中，先由不可变计算恢复省略的类型，再形成关于结果的契约。

**检查与证明义务**

按固定的类型检查函数体，或在不用后置条件的前提下确定唯一的闭合接口。递归需要已知接口和通过检查的终止证据。为 `f` 实例化每条后置条件。

**相关函数**

[`elabOrdinary`](#e001) · [`headerOf`](#e018) · [`freeze`](#e023) · [`inferComputation`](#e032) · [`checkedFunction`](#e033) · [`checkRecursive`](#e062) · [`installBody`](#e034) · [`recordProgram`](#e059)

### P002

```text
P002  proc work() -> Nat effects E { 0 }
```

**核心项**

安装 `p : Π Γ, Eff E O`。结果类型为 `A` 时，产出类型 `O` 为 `A`。若有 `throws R`，则为 `Except R A`。将过程体闭合为状态机，必要时提升状态的宇宙层级。支持的递归调用将新输入元组挂起。

**检查与证明义务**

检查出口、载荷、异常和效果签名。在过程边界解出省略的部分。递归标签必须有一致的签名。每条后置条件都产生一项覆盖全部返回轨迹的义务。

**相关函数**

[`elabOrdinaryProc`](#e002) · [`procedure`](#e058) · [`procedureBody`](#e035) · [`readEffect`](#e028) · [`freezeProcedure`](#e024) · [`raiseTo`](#e173) · [`recordProgram`](#e059)

### P026 · P007

```text
P026  spec fn f(x : Nat) -> Nat { ensures ok(y) : y = x; }
P007  spec proc work() -> Nat effects E {}
```

**核心项**

固定调用类型、绑定模式、结果族、守卫、后置条件和主张。导出 `call` 的类型族及有名守卫和后置条件的谓词。规格名本身没有可调用的值。

**检查与证明义务**

从源码重建接口，核对未经化简的模板。比对时忽略内部绑定名的临时编号和宏作用域，保留源码名称、绑定模式与引用。过程规格须声明效果。选定实现之前，各项义务保留为模板。

**相关函数**

[`elabSpec`](#e003) · [`elabSpecProc`](#e004) · [`form`](#e019) · [`freeze`](#e023) · [`freezeProcedure`](#e024) · [`formTemplates`](#e022) · [`validateBlueprint`](#e025) · [`writtenEqual`](#e026) · [`registerBlueprint`](#e056)

### P025 · P006

```text
P025  fn f : P { 0 }
P006  proc work : P { 0 }
```

**核心项**

按原顺序打开所引用的调用参数列。用这些绑定项抽象已检查的函数体，以新名字安装，再把原模板应用到该常量。

**检查与证明义务**

解析出类别相符的唯一规格。核对完整接口，包括隐式参数、效果和异常模式。即使目标一致，也保留每一项要求。

**相关函数**

[`elabShort`](#e005) · [`elabShortProc`](#e006) · [`checkedFunction`](#e033) · [`checkBody`](#e057) · [`recordProgram`](#e059) · [`goalsOf`](#e036)

### P001

```text
P001  spec proc work() -> Nat {}
```

**核心项**

缺少 `effects` 的过程规格不产生调用类型。

**检查与证明义务**

在检查实现之前以 `ExplicitEffectRequired` 拒绝。

**相关函数**

[`elabMissingEffects`](#e007)

### P003 · P004 · P005 · P023 · P024

```text
P003  proc work : P effects E { 0 }
P004  proc work : P requires h : p; { 0 }
P005  proc work : P -> Nat { 0 }
P023  fn f : P requires h : p; { 0 }
P024  fn f : P -> Nat { 0 }
```

**核心项**

短头上重写结果、守卫、效果或异常的形式没有核心项。

**检查与证明义务**

以 `BlueprintHeaderOverride` 拒绝。不登记修改过的模板或替换后的证明义务。

**相关函数**

[`elabOverride`](#e008) · [`elabOverrideContract`](#e009) · [`elabOverrideEffects`](#e010) · [`elabOverrideGuards`](#e011) · [`elabOverrideProc`](#e012)

### P021

```text
P021  fn f() -> Nat satisfies ok(y) : True; { 1 }
```

**核心项**

含 `satisfies` 子句的普通函数没有核心项。

**检查与证明义务**

以 `SatisfiesOutsideSpec` 拒绝。主张应写在规格中。

**相关函数**

[`elabInvalid`](#e013)

## 绑定项与前置要求

### P114 · P197

```text
P114  implicit T : Type
P197  T : C
```

**核心项**

先放泛型参数，再按书写顺序放 `where` 字典，最后放普通参数。裸泛型引入新宇宙中的隐式类型参数。对 `T` 的约束引入指定类型类在 `T` 处的实例参数。

**检查与证明义务**

在已经可见的前缀中检查各个域。字典的头部必须是类型类。每次应用都要给出、推断或合成相应实参。

**相关函数**

[`headerOf`](#e018) · [`readSlot`](#e030) · [`readType`](#e027) · [`modes`](#e029)

### P140 · P144 · P145 · P138

```text
P140  x : Nat
P144  _ : Nat
P145  implicit x : Nat
P138  implicit
```

**核心项**

带类型的名字或下划线引入依赖绑定项。分别记录可见性、编译期标志和相关性。证明及类型构造项默认擦除，其他数据默认保留。匿名槽没有源码名字。

**检查与证明义务**

检查域确为类型。拒绝重复修饰、矛盾的相关性及给泛型再次标注隐式。检查被擦除输入的实际用途。

**相关函数**

[`readSlot`](#e030) · [`readType`](#e027) · [`modes`](#e029) · [`checkRelevance`](#e045)

### P141

```text
P141  x
```

**核心项**

无类型标注的函数输入从数据类型元变量开始。可泛化的剩余数据类型成为隐式参数。方法中裸写的 `self` 使用接收者类型。

**检查与证明义务**

只有受限的数据推断片段可以补全函数输入类型。方法中省略类型的参数只能是 `self`。

**相关函数**

[`inferComputation`](#e032) · [`expImpl`](#e101) · [`expTraitSelf`](#e100)

### P143

```text
P143  implicit x
```

**核心项**

带修饰而缺少域的输入不产生绑定项。

**检查与证明义务**

以 `ExplicitParameterTypeRequired` 拒绝。

**相关函数**

[`readSlot`](#e030) · [`modes`](#e029)

### P157 · P158

```text
P157  x = y
P158  p
```

**核心项**

单个等号给出 `Eq x y`。命题保持原样。布尔契约 `b` 给出 `holds b`，定义为 `b = true`。

**检查与证明义务**

把两侧展开到同一类型，在决定解释之前确定契约类型。所得命题成为外围子句的域或目标。

**相关函数**

[`expProp`](#e107) · [`readContract`](#e031) · [`holds`](#e111)

### P036 · P162 · P163 · P142

```text
P036  requires pos : x > 0;
P162  p
P163  h : p
P142  requires h : p
```

**核心项**

前置要求引入隐式、可擦除的证明参数。参数列表中的要求占据书写位置，子句形式的要求按源码顺序排在普通输入之后。有名字时可引用该证明。

**检查与证明义务**

调用方须证明实例化后的命题。检查器可使用显式证据或相符的局部证明。子句可记录策略。声明前置要求本身不会为调用方提供证明。

**相关函数**

[`readSlot`](#e030) · [`readContract`](#e031) · [`freeze`](#e023) · [`localEvidence`](#e073)

### P034

```text
P034  checked = true;
```

**核心项**

源码声称已通过验证不会产生可信对象。

**检查与证明义务**

以 `UnvalidatedBlueprint` 拒绝该标志。接口必须由检查器构造并验证。

**相关函数**

[`formTemplates`](#e022) · [`validateBlueprint`](#e025)

### P037 · P038

```text
P037  ensures ok(y) : y = x;
P038  requires pos : x > 0;
```

**核心项**

这两个独立契约片段只产生解析树，不引入绑定项、谓词或证明项。

**检查与证明义务**

该类别没有源程序入口。要形成受检义务，须在声明中使用子句。

**相关函数**

[`readInput`](#e055) · [`parseUnit`](#e066)

## 后置条件、主张与证据

### P035 · P156

```text
P035  ensures ok(y) : y = x;
P156  ok(y)
```

**核心项**

在可见输入、先前守卫和结果上形成谓词 `Q`。函数的结论为 `Q … (f Γ)`，过程的结论为 `ReturnPost (p Γ) (Q …)`。量化所有调用槽，将所假设的先前结论及其传递依赖按声明顺序各放入前提一次。

**检查与证明义务**

证明实际实现对应的闭合陈述。只可假设互不重复且已在前面命名的后置条件。每一条仍有自己的义务。过程的结果绑定项遍历完整产出，包括可能的错误。

**相关函数**

[`formPost`](#e020) · [`instantiateLocalPost`](#e060) · [`instantiatePost`](#e037) · [`goalsOf`](#e036) · [`Eff.ReturnPost`](#e170)

### P033 · P115

```text
P033  satisfies ok(y) given (h : True) : True;
P115  h : True
```

**核心项**

主张的模板为 `fun subject g₁ … gₙ => Π Γ, G`。主体是具有完整调用类型的实现。各个 `given` 域可依赖主体和前面的晚绑定输入。目标 `G` 还可使用调用槽。

**检查与证明义务**

检查各域和目标的排序。晚绑定输入的域不能捕获调用槽。代入实际常量，有输入缺失时等待绑定。位于 `Type` 的目标须提供实际值。

**相关函数**

[`formClaim`](#e021) · [`withLateInputs`](#e071) · [`goalsOf`](#e036)

### P018

```text
P018  bind b for f::ok := x
```

**核心项**

在主体之后从左到右把给出的值代入主张模板。保留这些值及闭合目标。

**检查与证明义务**

核对数量、各项的闭合性以及先前代入后的依赖类型。绑定不能替换已有值或证据。仍须给出实例化后主张的证明或值。

**相关函数**

[`elabBind`](#e015) · [`bindClaim`](#e038) · [`checkTargets`](#e047)

### P011 · P020

```text
P011  prove f::ok by { rfl }
P020  witness b for f::ok by { rfl }
```

**核心项**

花括号内的策略序列在选定目标上构造一项。命题安装为定理，数据见证安装为受检定义。将实际项关联到目标。

**检查与证明义务**

`prove` 选择有名后置条件。证据请求需要已经绑定的目标。核对准确目标，拒绝重复证据并核查依赖。策略结果不得留下空缺。

**相关函数**

[`elabPostProof`](#e014) · [`elabWitness`](#e016) · [`proveGoal`](#e039) · [`install`](#e061)

### P019

```text
P019  deliver b for f image 7 entry f provenance "example"
```

**核心项**

交付请求选定实现、构建、映像和入口。重建有序的目标实例，将证据与每次要求的出现关联起来。交付记录独立于程序计算。

**检查与证明义务**

核对入口、声明的构建角色、实际绑定、已安装的主体和证明覆盖。缺少输入或存在待证目标均阻止交付。标签相符或给出来源字符串都不能解除义务。

**相关函数**

[`elabDeliver`](#e017) · [`cover`](#e040) · [`checkTargets`](#e047) · [`Registry.checkBuild`](#e064) · [`Registry.demand`](#e050) · [`Registry.coverage`](#e051)

## 陈述身份与覆盖（C18.5）

### 判断

**核心项**

数学判断 `JudgmentRef` 包含逻辑配置、内核观察方式、空外部上下文和闭合目标。目标绑定其宇宙参数、表达式编码、所引用的声明、经过检查的不透明定义体和公理依赖。局部假设由项内的绑定项表示。

**检查与证明义务**

逻辑配置固定 Lean 内核版本、转换规则及允许的公理 `propext`、`Quot.sound` 和 `Classical.choice`。闭合目标并核查实际依赖图。修改用到的定义，即使陈述显示不变，也可能改变判断。

**相关函数**

[`Registry.create`](#e072) · [`Registry.closure`](#e054) · [`Registry.term`](#e049) · [`Registry.judgment`](#e048)

### 实例化

**核心项**

`InstantiationReceipt` 绑定选定的核心、要求的模板、有序的晚绑定和判断。每个绑定记录位置、实例化的域、实际值及构建角色。交付请求绑定选择、核心、制品、映像、入口和有序收据。

**检查与证明义务**

重建选定声明、源码子句和构建。把每个模板重新应用到实际主体和值。即使代入某个值后判断保持不变，该值仍可能影响绑定身份。

**相关函数**

[`Registry.descriptor`](#e052) · [`Registry.select`](#e063) · [`Registry.build`](#e053) · [`Registry.demand`](#e050) · [`checkTargets`](#e047)

### 要求出现的位置

**核心项**

一次要求的出现 `GoalOccurrence` 由请求、位置和实例化收据三者确定。例如，两条子句要求同一命题时占据两个位置。它们可以共用一份受检证明和一个判断，覆盖关系仍有两行。

**检查与证明义务**

重建所需目标，逐一核对实际声明类别、类型、值、宇宙参数、公理和判断。缺少见证的项保持待证。仅当陈述本身引用请求编号、标签、位置或耗时时，这些数据才影响数学目标。

**相关函数**

[`cover`](#e040) · [`Registry.coverage`](#e051) · [`Registry.judgment`](#e048)

## 数据、类型类与派生

### P012 · P013 · P110

```text
P012  struct Box { val : Nat }
P013  struct Box<T> { val : T }
P110  val : Nat
```

**核心项**

结构体产生单构造子归纳类型、消去器和字段投影。这类声明头中的泛型名字成为显式 `Type` 参数。每个字段依声明顺序给构造子增加一个有类型的参数。

**检查与证明义务**

在前面绑定项的作用域中检查结构体和字段域。声明不引入独立契约。构造值时须按声明类型提供各字段。

**相关函数**

[`expStruct`](#e097) · [`expStructGen`](#e098) · [`expType`](#e105)

### P008 · P009 · P039

```text
P008  enum Color { red, blue }
P009  enum Opt<T> { nil, just(T) }
P039  just(T)
```

**核心项**

枚举产生归纳族 `D`。参数为 `A₁ … Aₙ` 的构造子的类型为 `A₁ → … → Aₙ → D T₁ … Tₘ`，其中使用声明的显式类型参数。无参数时只有结果类型。

**检查与证明义务**

Lean 检查构造子类型、宇宙和严格正性。使用消去器时须给出所有可达分支或受检的覆盖依据。

**相关函数**

[`expEnum`](#e102) · [`expEnumGen`](#e103) · [`expType`](#e105)

### P014 · P117 · P015 · P118

```text
P014  trait HasSize(T : Type) { fn size(x : T) -> Nat }
P117  fn size : Nat
P015  trait HasSize { fn size(x : Self) -> Nat; }
P118  fn size(x : T) -> Nat
```

**核心项**

特性声明一个类型类记录。带参数的形式由方法声明给出字段类型。接收者形式增加 `Self : Type`，把各签名转换为箭头序列，裸写的 `self` 使用 `Self`。

**检查与证明义务**

检查各参数和字段类型。若方法返回命题，实例必须提供相应的证明字段。特性本身不提供字典。

**相关函数**

[`expTrait`](#e099) · [`expTraitSelf`](#e100) · [`expParams`](#e112)

### P010 · P116

```text
P010  impl HasSize for Box { fn size(x : Box) -> Nat { 1 } }
P116  fn size(x : Box) -> Nat { 1 }
```

**核心项**

实现为指定接收者类型构造类型类实例记录。字段值是对方法参数抽象的函数。在抽象内部，用写出的返回类型标注方法体。

**检查与证明义务**

按标注检查方法体，再按类型类字段检查方法。裸写的 `self` 使用接收者类型。所有必需字段，包括定律，都要给出。

**相关函数**

[`expImpl`](#e101) · [`expBlock`](#e108) · [`expType`](#e105)

### P016 · P040 · P041

```text
P016  struct Box derives Eq { val : Nat }
P040  Eq(key = x) using eqKey
P041  key = x
```

**核心项**

先形成结构体，选定方案，再应用到受检的记录视图。支持的请求产生可判定相等性、哈希字典或编解码器，并给出相应的语义定理。哈希及编解码器使用固定的参数和两个字段字典。

**检查与证明义务**

要求无参数、由两个 `Nat` 字段构成的闭合结构体，方案和配置须唯一。检查投影和重建，排除实例冲突。只有编解码器接受静态 `format` 键。登记前检查选定算法或格式及其定律。

**相关函数**

[`Derive.elabCompact`](#e080) · [`Derive.coreStruct`](#e084) · [`Derive.selectPlan`](#e082) · [`Derive.makeView`](#e085) · [`Derive.Plan.terms`](#e083) · [`Derive.register`](#e086)

### P017

```text
P017  enum Color derives Eq { red, blue }
```

**核心项**

对枚举提出派生请求不会生成字典或定理。

**检查与证明义务**

以 `OutsideProfile` 拒绝。检查器不提供枚举标签方案。

**相关函数**

[`Derive.rejectEnum`](#e081)

## 名字、宇宙与类型

### P139 · P182 · P070 · P091

```text
P139  Ns::x
P182  Nat
P070  x
P091  Ns::x
```

**核心项**

局部名字指向它的绑定项。限定路径解析为带命名空间分量和宇宙实参的常量。内置构造子有约定的源码拼法，例如 `Nat::Succ` 对应 `Nat.succ`。

**检查与证明义务**

按实际作用域解析名字。值不会因投影而变成命名空间。在类型边界上，解析出的项必须具有排序。

**相关函数**

[`prepare`](#e114) · [`expExpr`](#e104) · [`expType`](#e105) · [`elabPath`](#e119)

### P134 · P135 · P196 · P045

```text
P134  max(u, v)
P135  0
P196  @<u, 0>
P045  f@<u>
```

**核心项**

数字给出宇宙层级。名字指向已绑定的层级，或用作 `succ(u)`、`max(u,v)`、`imax(u,v)` 的头部。层级列表按顺序实例化所选常量，常量用作值时也如此。

**检查与证明义务**

检查运算符、元数和层级作用域。显式层级要求常量的宇宙参数数目完全相符。所得层级必须满足外围类型约束。

**相关函数**

[`readLevel`](#e116) · [`readLevels`](#e117) · [`atLevels`](#e124) · [`elabSourceTerm`](#e118)

### P184 · P185 · P191 · P201 · P202 · P206

```text
P184  Prop
P185  Type
P191  Type<u>
P201  Sort<succ(0)>
P202  Prop
P206  Type<max(u, v)>
```

**核心项**

`Prop` 表示 `Sort 0`，单写 `Type` 表示 `Sort 1`。给定层级 `u`，`Sort` 和 `Type` 分别表示 `Sort u` 和 `Sort (succ u)`，类型位置与表达式位置含义相同。

**检查与证明义务**

解析简单层级或复合层级，核对所得排序。这些形式不增加证据槽。

**相关函数**

[`expType`](#e105) · [`elabSourceTerm`](#e118) · [`elabPath`](#e119) · [`readLevel`](#e116)

### P183 · P167 · P090

```text
P183  (Nat)
P167  ({Nat})
P090  (x)
```

**核心项**

圆括号和花括号类型分组只控制解析，展开后保留内部项。

**检查与证明义务**

声明头中用作类型的块须加圆括号。按外围期望检查内部项。分组不增加证明义务。

**相关函数**

[`undelimitedHeader?`](#e068) · [`prepare`](#e114) · [`expType`](#e105) · [`expExpr`](#e104)

### P165 · P178 · P181 · P190

```text
P165  fn(Nat) -> Nat
P178  Nat -> Nat
P181  (x : Nat) -> Fin(x)
P190  pi (x : Nat) -> Fin(x)
```

**核心项**

普通箭头是绑定项未被使用的依赖积。具名箭头和 `pi` 引入 `Π (x : A), B x`。函数类型写法从右到左用各参数类型包裹结果。若没有参数，只剩结果类型。

**检查与证明义务**

在扩展的上下文中检查各域和陪域及其宇宙层级。该类型的项须为每个实参返回实例化后的陪域中的值。

**相关函数**

[`prepare`](#e114) · [`expType`](#e105) · [`readType`](#e027)

### P177 · P171 · P173

```text
P177  List<Nat>
P171  F::<Nat>
P173  F@<u><Nat>
```

**核心项**

把所选类型路径应用于泛型前缀，可指定宇宙层级。经预处理的泛型路径消耗相应的前部绑定项。对导入的无索引归纳类型，这包括其参数。投影还识别缩写头部。

**检查与证明义务**

检查各槽的存在性和可见性，在前面代入后所得域中展开实际参数。有索引族必须遵守索引声明的可见性。结果须符合期望的排序或槽。

**相关函数**

[`elabPath`](#e119) · [`checkSlots`](#e177) · [`atLevels`](#e124) · [`positional`](#e125) · [`expType`](#e105)

### P166 · P189

```text
P166  (F)(x)
P189  Fin(x)
```

**核心项**

把类型族或带括号的头部应用到普通表达式参数。空括号路径只贡献头部。

**检查与证明义务**

按依赖域检查各索引并解出隐式参数和字典。外围类型检查要求结果具有排序。

**相关函数**

[`expType`](#e105) · [`elabPath`](#e119) · [`ordinaryTerm`](#e113) · [`applications`](#e044)

### P187 · P188

```text
P187  sigma (x : Nat) -> Fin(x)
P188  refine (x : Nat) { x > 0 }
```

**核心项**

依赖对形成 `Sigma (fun x : A => B x)`。精化类型形成 `Refine A (fun x => P x)`，布尔谓词用 `holds` 提升。下划线绑定一个无法直接引用的新变量。

**检查与证明义务**

在扩展作用域中检查该族。依赖对的两个分量须分别具有相应的依赖类型。精化值须给出数据及谓词对该数据成立的证明。

**相关函数**

[`familyTerm`](#e121) · [`elabPath`](#e119) · [`holds`](#e111)

### P203 · P207

```text
P203  exists (n : Nat), Eq(n,n)
P207  forall (x : Nat), Eq(x,x)
```

**核心项**

全称量词产生 `∀ x : A, P x`，存在量词产生 `Exists (fun x : A => P x)`。二者都使用指定域，下划线引入新的绑定项。

**检查与证明义务**

主体本身必须是命题。证明全称命题须对任意 `x` 给出证明。存在命题须给出见证及该见证处的证明。

**相关函数**

[`quantify`](#e120) · [`elabPath`](#e119) · [`elabSourceTerm`](#e118)

### P105 · P106 · P107 · P108 · P192 · P193 · P194 · P195

```text
P105  p and q
P106  p implies q
P107  not p
P108  p or q
P192  P and Q
P193  P implies Q
P194  not P
P195  P or Q
```

**核心项**

在类型和表达式位置，`and`、`or`、`not` 和 `implies` 分别构造 `And P Q`、`Or P Q`、`Not P` 和 `P → Q`。

**检查与证明义务**

各操作数均须属于 `Prop`。对应的证明规则分别是给出两份证明、证明某一支、导出矛盾和引入蕴含。布尔运算另有语法。

**相关函数**

[`logicTerm`](#e122) · [`quantify`](#e120)

### P179 · P180

```text
P179  &Nat
P180  &mut Nat
```

**核心项**

借用和可变借用的类型写法没有对应的核心类型。

**检查与证明义务**

类型展开器以 `closed_borrow` 拒绝这两种形式。不推断所有权前提。

**相关函数**

[`expType`](#e105)

## 应用、字面量与运算

### P060 · P051

```text
P060  f(x)
P051  using x = y
```

**核心项**

调用把被调项应用于写出的实参。空括号只给出被调项。`using` 实参填入有名绑定项。在含控制流的计算中，依次求值被调项和写出的实参，再用所得值重建调用。

**检查与证明义务**

检查依赖域，合成省略的实例和隐式参数，并满足实例化的各项守卫。已登记的实参别名只适用于解析出的特定声明，同名的局部变量不继承它。

**相关函数**

[`expExpr`](#e104) · [`applications`](#e044) · [`elabApplication`](#e042) · [`resolveArguments`](#e043) · [`localEvidence`](#e073) · [`writtenCall`](#e136) · [`withCallee`](#e138) · [`lowerArgs`](#e134) · [`advance`](#e139)

### P044 · P031 · P032

```text
P044  explicit f(x, y)
P031  (f)
P032  Ns::f::<Nat>
```

**核心项**

`explicit` 取选定路径或分组表达式作为函数，不自动插入前缀。每个位置实参在下一个绑定项上构造一次应用，包括隐式证明或字典绑定项。

**检查与证明义务**

按顺序提供所需绑定项。此模式不接受具名实参。剩余的函数或结果须具有期望类型。

**相关函数**

[`positionalHead`](#e126) · [`positional`](#e125) · [`elabSourceTerm`](#e118) · [`withCallee`](#e138)

### P046 · P168

```text
P046  f::<Nat>
P168  F<|x| x>
```

**核心项**

后缀 `::<…>` 填充表达式开头的泛型槽。左尖括号紧接匿名函数的竖线时，读取器将匿名函数还原为首个泛型实参。每个给出的实参都应用于上一步的结果。

**检查与证明义务**

检查前缀存在且具有隐式可见性。按各槽的实际类型检查给定项。后续绑定项留给外围调用处理。

**相关函数**

[`genericExpr`](#e178) · [`openLambda`](#e179) · [`checkSlots`](#e177) · [`elabGenericItem`](#e123) · [`positional`](#e125) · [`atLevels`](#e124)

### P169 · P170 · P174

```text
P169  { x }
P170  do { x }
P174  1
```

**核心项**

在泛型实参中，块或 `do` 块提供其计算项，字面量提供展开后的值。普通类型路径也可用受检块或字面量作索引。

**检查与证明义务**

按当前域检查该值，包括索引中控制转移的限制。作为类型使用的字面量或块本身必须展开为类型。

**相关函数**

[`genericExpr`](#e178) · [`elabGenericItem`](#e123) · [`elabPath`](#e119) · [`expBlock`](#e108)

### P075 · P136 · P137 · P172 · P047 · P175

```text
P075  |x : Nat| x
P136  x
P137  x : Nat
P172  |x| x
P047  || 0
P175  || x
```

**核心项**

匿名函数按参数顺序形成嵌套的 `fun x => …` 项，有域标注时使用该域。空参数列表 `||` 引入一个忽略的 `Unit` 参数。泛型实参位置采用相同转换。含传播操作的匿名函数有独立的结果边界。

**检查与证明义务**

由函数类型或用途推断未标注的域，按所得陪域检查主体，并禁止跨边界捕获可变存储。主体保留自己的义务。

**相关函数**

[`expExpr`](#e104) · [`genericExpr`](#e178) · [`elabSourceTerm`](#e118) · [`elabLambdaResult`](#e141) · [`validateCaptures`](#e171)

### P055

```text
P055  (x : Nat)
```

**核心项**

标注 `(e : T)` 以 `T` 为期望类型检查 `e`，保留展开后的值。

**检查与证明义务**

先形成 `T`，再确定 `e` 具有该类型。表达式需要的隐式证据仍须解出。

**相关函数**

[`expExpr`](#e104) · [`lower`](#e130) · [`readType`](#e027)

### P048 · P109 · P088 · P063 · P097

```text
P048  1nat
P109  1u64
P088  42
P063  'a'
P097  "hello"
```

**核心项**

裸数字使用期望的数值类型及其 `OfNat` 实例。后缀 `nat` 和 `u64` 显式选定 `Nat` 和 `UInt64`。字符和字符串字面量产生 `Char` 和 `String` 值。

**检查与证明义务**

检查词法有效性和所选实例。数值类型未确定时不能猜测字面量解释来完成泛化。这些值不引入后置条件。

**相关函数**

[`expExpr`](#e104) · [`prepare`](#e114) · [`ordinaryTerm`](#e113)

### P053 · P100 · P083 · P064 · P082 · P085 · P056

```text
P053  x + y
P100  x - y
P083  x * y
P064  x / y
P082  x % y
P085  -x
P056  xs ++ ys
```

**核心项**

加、减、乘、除、取余、取负和拼接依次选用 `HAdd.hAdd`、`HSub.hSub`、`HMul.hMul`、`HDiv.hDiv`、`HMod.hMod`、`Neg.neg` 和 `HAppend.hAppend`，带上推断的类型实参和实例。

**检查与证明义务**

按实际操作数解析运算符。自然数的 `a - b` 要求作用域内有针对这两个值的 `b ≤ a` 证据。拒绝直接对整数使用除号、余数符号及对字符串使用加号。有名字的运算可另有定义域证据要求。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`strictChild`](#e174) · [`checkTypedOps`](#e110)

### P065 · P084

```text
P065  x == y
P084  x != y
```

**核心项**

`==` 产生布尔相等性。自然数的标准实例使用 `natEqual`。其他获准的实例使用带反映见证的 `lawfulEqual`。`!=` 对该结果应用 `Bool.not`。

**检查与证明义务**

确定准确的类型和相等性字典。除识别出的自然数实例外，须为该字典提供 `LawfulBEq`。浮点数没有默认相等性。单独的布尔比较不构成命题等式的证明。

**相关函数**

[`expExpr`](#e104) · [`applications`](#e044) · [`elabComparison`](#e041) · [`checkTypedOps`](#e110)

### P080 · P076 · P069 · P068

```text
P080  x < y
P076  x <= y
P069  x > y
P068  x >= y
```

**核心项**

四个顺序比较给出 `LT.lt a b`、`LE.le a b`，以及大于和大于等于所对应的交换操作数后的关系。

**检查与证明义务**

解析顺序实例。在需要判定的上下文中还须有可判定性实例。分支只能使用针对该次测试中实际值的相应证据。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`checkTypedOps`](#e110)

### P054 · P089 · P086

```text
P054  p && q
P089  p || q
P086  !p
```

**核心项**

布尔合取和析取采用短路求值。在控制流中，第一个操作数决定执行第二段计算还是直接得到固定答案，合取为 `false`，析取为 `true`。取反给出 `Bool.not`。

**检查与证明义务**

要求布尔操作数和布尔结果。只执行选中的计算。类型检查覆盖两条可能路径。

**相关函数**

[`expExpr`](#e104) · [`lowerIf`](#e132) · [`strictOperation`](#e137)

## 字段、列表与数组

### P066

```text
P066  x .field
```

**核心项**

按接收者类型解析投影或点记法对应的函数，再将其应用于接收者。有控制流时保存接收者的一次求值结果，随后取字段。

**检查与证明义务**

在接收者类型上解析名称。若仍需参数，则所得函数类型须与预期类型相容。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P078

```text
P078  [x, y]
```

**核心项**

列表字面量展开为以 `List.nil` 结尾的嵌套 `List.cons`。各元素按书写顺序求值。

**检查与证明义务**

所有元素共用一个类型。空列表需要足以确定该类型的上下文。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137) · [`lowerArgs`](#e134)

### P093 · P113 · P111

```text
P093  Box { val : x }
P113  val : x
P111  Box { val }
```

**核心项**

先解析结构类型及其参数，再按书写顺序依次绑定每个初值，各求值一次。按结构定义中的字段顺序将保存的值传给构造器。简写字段在当前位置按词法作用域查找同名值。

**检查与证明义务**

每个字段必须恰好出现一次。检查运行时字段是否受支持、参数是否确定、阶段是否正确、绑定是否可用。依据解析出的结构定义和求值计划复核字段位置、源程序中的各处用法和正常出口。

**相关函数**

[`elabSourceTerm`](#e118) · [`schemaFor`](#e195) · [`matchFields`](#e196) · [`recordFields`](#e142) · [`lowerRecord`](#e135) · [`Schema.assemble`](#e197) · [`FieldInit.resolve`](#e143) · [`ResolvedRecord.plan`](#e144) · [`Registry.recordPlans`](#e065)

### P092 · P112

```text
P092  { val : x }
P112  ..other
```

**核心项**

省略类型名的记录和含展开项的记录均不生成构造器应用。

**检查与证明义务**

须写明结构类型并逐一给出字段。两种形式分别触发 `record_needs_type` 和 `UnsupportedRecordSpread`。

**相关函数**

[`expExpr`](#e104) · [`matchFields`](#e196) · [`recordFields`](#e142) · [`lowerRecord`](#e135)

### P074

```text
P074  xs[i]
```

**核心项**

读取 `a[i]` 得到 `Array.get a i`。求下标值之前先保存接收者。

**检查与证明义务**

下标类型须为对应所保存数组的 `Fin a.size`。字符串下标需要明确计量单位，直接使用会触发 `AmbiguousStringIndex`。

**相关函数**

[`strictOperation`](#e137) · [`arrayBound`](#e149) · [`lowerArgs`](#e134)

## 局部状态与退出

### P029 · P028 · P077 · P043

```text
P029  { let x = 1; x }
P028  { let x = 1; }
P077  { let x = 1; x }
P043  do { 0 }
```

**核心项**

块依次执行语句，正常结束时取尾表达式的值，无尾表达式时取 `Unit.unit`。`do` 块沿用当前返回边界。简单值展开为嵌套的局部绑定。有控制流时，将更新后的局部环境交给后续语句，离开块时恢复外层作用域。

**检查与证明义务**

遍历所有子项，检查出口、捕获和不受支持的上下文。无条件跳转之后的语句仍需检查，必要时引入假设的局部变量。这些语句不约束结果类型，也不进入生成的项。

**相关函数**

[`elaborate`](#e129) · [`preflight`](#e172) · [`project`](#e128) · [`lower`](#e130) · [`lowerBlock`](#e131) · [`expBlock`](#e108) · [`expLetsList`](#e109)

### P131 · P130

```text
P131  let x = 0;
P130  let mut x : Nat = 0;
```

**核心项**

局部绑定保存初值并扩展作用域。可变绑定允许后续为同一个局部变量建立新版本。若块的返回值恰好是过程块的不可变别名，可把预期的过程类型传回该过程块。

**检查与证明义务**

有标注时按标注检查。可变绑定的类型必须确定。若其初值只是数字字面量，则须标注类型。

**相关函数**

[`inferStatement`](#e181) · [`readAnnotation`](#e182) · [`checkSnapshot`](#e183) · [`lowerBlock`](#e131) · [`expLetsList`](#e109)

### P057 · P129

```text
P057  x = y
P129  x := y;
```

**核心项**

赋值为可写局部变量建立下一个不可变版本，结果为单位值。下标赋值先保存右侧的值，再求下标，最后在此时的数组上应用 `Array.set`。

**检查与证明义务**

目标须可写，值须符合目标类型。下标中携带的界限证明必须适用于两次计算完成时的数组。

**相关函数**

[`inferStatement`](#e181) · [`writeIndex`](#e150) · [`arrayBound`](#e149)

### P125 · P133

```text
P125  let _ = f(x);
P133  f(x);
```

**核心项**

显式丢弃只绑定一次值，随后以单位值继续。表达式语句也丢弃结果。丢弃操作描述不会执行所描述的操作。

**检查与证明义务**

表达式语句若隐式丢弃 `Eff` 值，会触发 `UnusedEff`。须显式丢弃或接纳该操作。

**相关函数**

[`inferStatement`](#e181) · [`lowerBlock`](#e131)

### P132

```text
P132  let* x = f();
```

**核心项**

在普通单子块中，`let*` 展开为 Lean 的单子绑定，块内后续代码作为续延。

**检查与证明义务**

须确定单子及绑定操作的类型。此写法不授予执行 `Eff` 的权限，在含活动控制流的块中也没有独立的处理规则。

**相关函数**

[`expLetsList`](#e109) · [`inferStatement`](#e181)

### P071 · P072 · P073

```text
P071  if c { x } else { y }
P072  if c { x } else if d { y } else { z }
P073  if c { x }
```

**核心项**

值条件式展开为 Lean 条件式。有控制流时，`cond` 按布尔测试选择一个续延。后续测试位于前一个测试的假分支内。省略否则分支时该分支返回单位值。

**检查与证明义务**

检查两条路径。正常出口须满足结果约束，过程状态须能统一。无否则分支的形式需要能接受单位值的上下文。

**相关函数**

[`expExpr`](#e104) · [`lowerIf`](#e132) · [`Boundary.join`](#e157)

### P094 · P127 · P123

```text
P094  return x
P127  return;
P123  fail err;
```

**核心项**

返回语句确定所属边界的结果，空返回使用 `Unit.unit`。声明 `throws R` 后，两个出口分别为 `Except.ok value` 和 `Except.error error`。过程完成时以 `Eff.ret` 包装结果。在循环内返回时，循环将结果向外传递。

**检查与证明义务**

每个可达的成功出口按正常结果类型检查，失败出口按声明的错误类型检查。`fail` 需要可抛错的边界。后续语句不能改变已选定的结果。

**相关函数**

[`inferStatement`](#e181) · [`Boundary.outcome`](#e153) · [`Boundary.done`](#e175) · [`Boundary.succeed`](#e155) · [`Boundary.failWith`](#e156) · [`Eff.ret`](#e166)

### P101

```text
P101  f(x)?
```

**核心项**

后缀 `?` 按构造器消去操作数。成功时把所含的值传给续延，缺值或出错时以 `none` 或原错误结束所属边界。

**检查与证明义务**

输入与输出须同为 `Option` 且没有抛错子句，或同为 `Except` 且错误类型定义相等。两侧正常值的类型可以不同。

**相关函数**

[`lower`](#e130) · [`Boundary.propagate`](#e159) · [`Boundary.done`](#e175) · [`Boundary.join`](#e157)

## 效果描述与顺序执行

### P049

```text
P049  proc { 0 }
```

**核心项**

过程块构造预期类型 `Eff E A` 的值。建立新的返回边界，必要时提升内部状态的宇宙层级。定型时仍完全无约束的效果变量取无请求的签名。

**检查与证明义务**

过程块需要预期接口。求解结果和效果约束，检查推断出的状态层级是否符合接口，并复核完整项。构造描述时不执行操作。

**相关函数**

[`elabProcTerm`](#e140) · [`elaborate`](#e129) · [`Boundary.sealEffect`](#e154) · [`Eff.raiseState`](#e190) · [`pureEffect`](#e193)

### P042 · P119 · P120

```text
P042  (<- read())
P119  let x <- read();
P120  let x <-? read();
```

**核心项**

接纳操作生成 `Eff.bind description (fun x => rest)`。表达式把值传给续延，绑定语句对值做模式匹配。`<-?` 先传播失败，再匹配成功值。可提升纯描述。在递归中，外层操作嵌入调用签名。

**检查与证明义务**

要求位于过程内、操作描述确定且有定义域证据、单个绑定模式覆盖所绑定类型的全部值。非纯签名按定义相等性比较。其他签名转换需要显式提升。

**相关函数**

[`lower`](#e130) · [`control`](#e184) · [`inferStatement`](#e181) · [`Boundary.admit`](#e152) · [`Boundary.admission`](#e158) · [`Boundary.propagate`](#e159) · [`admitPattern`](#e151) · [`Eff.bind`](#e164) · [`Eff.liftPure`](#e188) · [`Eff.inCalls`](#e189)

### 原始操作

**核心项**

原始请求保存与其响应类型对应的续延。永不返回的描述可以无限执行静默步。映射描述时正向转换请求、反向转换响应。绑定的左侧返回时插入一个静默步。

**检查与证明义务**

可见转移需要对应具体请求下标的响应。有限返回判断记录静默步和请求响应对，不蕴含终止性。

**相关函数**

[`Eff.perform`](#e165) · [`Eff.never`](#e191) · [`Eff.mapEffect`](#e192) · [`Eff.bind`](#e164) · [`Eff.Runs`](#e180)

### 观察与恢复

**核心项**

有步数上限的观察器返回轨迹前缀及结果、已保存的状态或待响应请求。待响应请求从保存的续延恢复。序列化的挂起状态携带执行映像、栈帧数据、游标和绑定。

**检查与证明义务**

检查映像身份、栈帧宽度和绑定的有效性。恢复外部结果需要同一请求及相同参数的已存结果。缺少回执时，外部提交状态仍不确定。

**相关函数**

[`Eff.runFrom`](#e162) · [`Eff.resume`](#e163) · [`Journal.decode`](#e205) · [`Journal.reconnect`](#e204) · [`Journal.recover`](#e203)

## 循环

### P103 · P128

```text
P103  while c { f(x) }
P128  while c { f(x) }
```

**核心项**

过程内未给出秩的条件循环生成 `Eff.iterate initial step`。每次到达循环头时求布尔条件的值。条件为假时带着测试后的状态退出。循环体正常完成后重复循环。

**检查与证明义务**

循环体正常完成时须给出单位值，或采用允许的退出方式。纯条件循环需要已验证的秩函数。对过程进行有限步观察不能推出终止性。

**相关函数**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`Eff.iterate`](#e167)

### P050 · P126

```text
P050  while c invariant i : p; decreases n; { 0 }
P126  while c decreases n; { f(x) }
```

**核心项**

带秩的纯循环将初态、步函数、不变量的合取、自然数值秩函数和相应证明传给 `ranked`。谓词和秩都在循环状态的快照上计算。

**检查与证明义务**

不变量标签须互异，不变量须为命题。须证明初态满足不变量，且每个继续循环的步骤都保持不变量并严格降低秩。带效果的秩证明需要运行契约，此形式在这里无法定型。

**相关函数**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`checkRank`](#e160) · [`invariantProof`](#e169) · [`ranked`](#e186)

### P067 · P124

```text
P067  for x in xs { f(x) }
P124  for x in xs { f(x) }
```

**核心项**

可迭代值只求值一次。数组先经 `Array.toList` 转换，再按列表顺序遍历。将状态、元素步函数和列表传给 `forValues` 或其过程版本。

**检查与证明义务**

需要受支持的有限集合，步函数须与其元素类型相符。列表提供结构递减依据。提前退出时跳过剩余元素。

**相关函数**

[`lowerLoop`](#e133) · [`loopMachine`](#e161) · [`forValues`](#e187) · [`Eff.forValues`](#e168)

### P121 · P122

```text
P121  break;
P122  continue;
```

**核心项**

中断循环构造 `leaveLoop`，继续循环构造 `advanceLoop`。二者按最近一层循环所需的状态携带局部变量的当前版本。

**检查与证明义务**

须位于循环内。带秩循环中的继续语句与正常回到循环头时承担相同的保持性和递减证明义务。

**相关函数**

[`inferStatement`](#e181) · [`loopMachine`](#e161) · [`lowerLoop`](#e133)

## 消去与模式

### P081 · P027

```text
P081  match x { just(y) => y, _ => 0 }
P027  just(x) => x
```

**核心项**

判别式只求值一次。局部参数可以直接充当判别式，使 Lean 能识别结构更小的字段。平坦匹配把参数、返回类型族、下标、保存的值和各构造器的分支证明传给该族的消去器。受支持的嵌套匹配使用 Lean 模式匹配器。有控制流时各分支接收相应续延。

**检查与证明义务**

检查归纳族、字段类型和分支结果。为每个可达构造器提供分支，省略时须证明其不可能出现。拒绝重复的平坦构造器分支。在消去结果回到原上下文时再次检查结果类型。

**相关函数**

[`matchTerm`](#e127) · [`lowerMatch`](#e185) · [`traceMatch`](#e176) · [`Elimination.arms`](#e202) · [`Elimination.eliminate`](#e200) · [`patternTree`](#e146)

### P052

```text
P052  match with (x) { just(y) => y }
```

**核心项**

带括号的 `match with` 形式在消去前对纯判别式概括相关事实，各分支取得特化后的前提。

**检查与证明义务**

检查纯性和概括后的类型族依赖。验证分支中的类型搬运，并在保存的值处重新应用原有事实。需要显式返回类型族的活动嵌套匹配会被拒绝。

**相关函数**

[`matchTerm`](#e127) · [`lowerMatch`](#e185) · [`generalizeFacts`](#e199) · [`Elimination.eliminate`](#e200) · [`traceMatch`](#e176)

### P204

```text
P204  match x returning (|a| Nat) { .Zero => 0, .Succ(n) => n }
```

**核心项**

`returning` 后的表达式提供 `casesOn` 的返回类型族。依次将它应用于下标和已保存的主要前提。每个分支按特化后的返回类型族检查。

**检查与证明义务**

需完整的返回类型族和平坦分支，回到原上下文时结果应符合声明。显式返回类型族不支持嵌套模式，也不支持跨活动出口的依赖类型搬运。

**相关函数**

[`matchTerm`](#e127) · [`Elimination.supplied`](#e201) · [`Elimination.arms`](#e202) · [`lower`](#e130)

### P205

```text
P205  (.some(x))
```

**核心项**

括号界定子模式。规范化在展开模式前去掉分组节点。

**检查与证明义务**

内部模式仍须满足所属归纳族、参数个数和绑定要求。

**相关函数**

[`expressionTokens`](#e115) · [`patternTree`](#e146)

### P153 · P152 · P150 · P149

```text
P153  x
P152  Opt::just(x)
P150  .just(x)
P149  Opt::just@<u>(x)
```

**核心项**

单个裸标识符绑定匹配到的值。限定构造器或按已知归纳族解析的相对成员生成构造器模式，并自动插入族参数。对显式字段递归展开。

**检查与证明义务**

检查构造器是否属于该族、绑定名是否新鲜且互异、显式字段数是否相符。写出的宇宙层级必须与判别式的层级一致。

**相关函数**

[`Pattern.binder`](#e147) · [`patternTree`](#e146) · [`CtorView.read`](#e198) · [`readLevels`](#e117) · [`expPat`](#e106)

### P148 · P151 · P164

```text
P148  Opt::just::<T = U>(x)
P151  .just::<U>(x)
P164  T = U
```

**核心项**

实例化列表按名称或位置选取构造器的隐藏字段。在选中位置插入绑定名或通配符，其余隐藏位置由展开器补齐。

**检查与证明义务**

名称和位置不可混用。标签须唯一对应一个隐藏字段。按位置选取时必须构成隐式字段前缀。同一位置不得选取两次。

**相关函数**

[`CtorView.select`](#e145) · [`patternTree`](#e146) · [`Pattern.wrap`](#e148)

### P146 · P147

```text
P146  explicit Opt::just(T, x)
P147  explicit Opt::just@<u>(T, x)
```

**核心项**

全显式模式先列出一致参数，再列出全部构造器字段，包括隐藏字段。参数别名成为已有参数值的局部定义。

**检查与证明义务**

一致参数只允许别名或通配符。检查完整参数个数，并逐项核对写出的宇宙层级与归纳族实例。

**相关函数**

[`patternTree`](#e146) · [`CtorView.read`](#e198) · [`Pattern.wrap`](#e148) · [`readLevels`](#e117)

### P154 · P155

```text
P154  1
P155  _
```

**核心项**

数字展开为字面量模式。通配符不引入绑定，可覆盖剩余构造器。

**检查与证明义务**

按判别式类型检查字面量。以通配符覆盖的分支仍须给出所需的结果。平坦消去中多余的末尾兜底分支会被拒绝。

**相关函数**

[`expPat`](#e106) · [`patternTree`](#e146) · [`Elimination.arms`](#e202)

## 计算证明与未完成的程序

### P199 · P030

```text
P199  calc (x) { == x by { rfl }; }
P030  == y by { rfl };
```

**核心项**

计算链组合一列非空的证明。在运行任何策略前，固定每一对相邻端点、关系、唯一的组合规则和最终转换。通过等式搬运或已注册的传递性定理组合证明。

**检查与证明义务**

各步按指定策略证明，未指定时依次尝试已有假设、自反性和可判定性。反射和每次组合后都检查类型。最终证明的类型必须与原目标一致。

**相关函数**

[`Calc.calcTactic`](#e087) · [`Calc.plan`](#e088) · [`Calc.choose`](#e095) · [`Calc.checkChain`](#e089) · [`Calc.evidence`](#e091) · [`Calc.compose`](#e090) · [`Calc.finish`](#e096)

### P159

```text
P159  ==
```

**核心项**

比较步骤使用实际选中的运算和实例。原始目标断言布尔测试成立。经检查的转换证明可还原命题，包括对已注册自然数比较还原出等式。

**检查与证明义务**

转换证明须对应具体运算和实例。没有转换证明的布尔测试保留自身的关系。组合不能擅自赋予它命题等号的性质。

**相关函数**

[`Calc.freeze`](#e093) · [`Calc.boolRoute`](#e094) · [`Calc.choose`](#e095)

### P160 · P161

```text
P160  Eq@<u>::<T>
P161  (rel)
```

**核心项**

关系可由带可选层级和参数的路径或括号内的表达式给出。先应用于前一个端点，再按确定的第二个定义域应用于新表达式。

**检查与证明义务**

检查宇宙和参数个数、第二个显式输入及所得命题。每个衔接处必须恰好有一条适用的组合规则。

**相关函数**

[`Calc.operator`](#e092) · [`Calc.freeze`](#e093) · [`Calc.choose`](#e095)

### P198

```text
P198  arith
```

**核心项**

`arith` 展开为 Lean 的 `omega` 策略，在当前上下文中生成证明项。

**检查与证明义务**

策略须完成指定目标。所得证明项仍须通过内核检查。

**相关函数**

[`expandArithmetic`](#e194)

### P104 · P186 · P200

```text
P104  ?answer
P186  ?result
P200  ?goal
```

**核心项**

预览时，表达式空位成为具有预期类型的不透明元变量。预览记录其上下文和依赖。类型或证明缺失时请求补充输入。空位没有封闭的核心定义。

**检查与证明义务**

检查词元边界，拒绝关键字标签，只有 `_` 标签允许重复。预期类型须足够确定。预览不提供证据，不能登记尚未完成的声明。

**相关函数**

[`Draft.tokens`](#e074) · [`Draft.lexical`](#e078) · [`Draft.syntaxError?`](#e079) · [`Draft.preview`](#e077) · [`elabSourceTerm`](#e118) · [`Draft.inspect`](#e076) · [`Draft.pendingProof`](#e075)

## 可识别但无核心项的形式

### P058 · P059

```text
P058  &x
P059  &mut x
```

**核心项**

借用语法不生成值或引用。

**检查与证明义务**

两种形式均报告 `closed_borrow`。可使用普通值参数。

**相关函数**

[`expExpr`](#e104)

### P079

```text
P079  loop { break; }
```

**核心项**

无条件循环没有对应的迭代规则。

**检查与证明义务**

报告 `closed_loop`。可用已验证的有限遍历或支持的条件循环。

**相关函数**

[`expExpr`](#e104) · [`lowerLoop`](#e133)

### P087

```text
P087  null
```

**核心项**

空指针记号没有相应的多态值。

**检查与证明义务**

报告 `closed_null`。可用 `Option` 表示可选数据。

**相关函数**

[`expExpr`](#e104)

### P062 · P176

```text
P062  x as Nat
P176  (x as Nat)
```

**核心项**

旧式强制转换及其在泛型实参中的写法均不生成转换项。

**检查与证明义务**

报告 `closed_cast`。具名转换须满足普通应用的检查条件。

**相关函数**

[`genericExpr`](#e178) · [`expExpr`](#e104)

### P061 · P095 · P096

```text
P061  x ^ y
P095  x << n
P096  x >> n
```

**核心项**

单个脱字符和双字符移位运算符均无算术展开。

**检查与证明义务**

前者报告 `closed_caret`，移位形式报告 `closed_shift`。可使用无歧义的运算符或具名函数。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P098 · P099

```text
P098  x === y
P099  x !== y
```

**核心项**

三字符的相等和不等测试不引入关系。

**检查与证明义务**

两者均报告 `closed_strict_eq`。布尔比较可用 `==` 或 `!=`。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137)

### P102

```text
P102  pair.0
```

**核心项**

以十进制数字表示的字段不生成投影。

**检查与证明义务**

报告 `closed_tuple_index`。可用字段名选取序对分量。

**相关函数**

[`expExpr`](#e104) · [`strictOperation`](#e137)

## 函数身份

每个 q 由相应声明及其引用的声明按闭包身份算法计算。函数名相对于定义所在的命名空间显示。部分递归定义导出的签名不透明，因此另列类型和宇宙参数均相同的递归实现体的 q。

### E001

`elabOrdinary`

声明 q  `sha256:bcaad59ee7917632bb9f156ad4b45e53feffa6b83413e1e2cb64592995a06133`

### E002

`elabOrdinaryProc`

声明 q  `sha256:d68032af412a3e87cbafbc6a92c3d5eafe806340ed8fe6f4ad5bc54491bd8156`

### E003

`elabSpec`

声明 q  `sha256:154a3a7bbeeec61b7824f5eb52ffba6393567c7856474b2e1b411da8b6463e15`

### E004

`elabSpecProc`

声明 q  `sha256:b07785adb208531a1777df708372c0ed1936310160fb83c8dddcbfeb25005cb5`

### E005

`elabShort`

声明 q  `sha256:4c9bd85c21fefbe6b92c9990e689bff1753f6a86ff2c204d34aae53f8096fa14`

### E006

`elabShortProc`

声明 q  `sha256:1f9225dc78c046cef1fa00edd2bbedc7bc5b6da493a328a4ef76ac3ff20d61e0`

### E007

`elabMissingEffects`

声明 q  `sha256:eab1e2bd52a8f8926040f948fedf4f01e64d842cba32b257192b3fe368463102`

### E008

`elabOverride`

声明 q  `sha256:d1050c557cb3ffae5ca91596dbfd98bc84805b85848add96e9a75f3c2ba29255`

### E009

`elabOverrideContract`

声明 q  `sha256:ff869280bc7839c15c80e078d7a3a365e2135d90d36cccdc02dbe15345a31a21`

### E010

`elabOverrideEffects`

声明 q  `sha256:330f256da39e818ac93340ecee427d8ca05c459022558bae5ccf0d76a620d433`

### E011

`elabOverrideGuards`

声明 q  `sha256:b0cecc60e30273f41d31feb010de0d423d679c0d2fe6b43a059d20f957ef9b3c`

### E012

`elabOverrideProc`

声明 q  `sha256:af8059f61fc41f29e2fe35292d10b4ae372a7a9272d410980e6b77147d33c554`

### E013

`elabInvalid`

声明 q  `sha256:9fea84d967a31a0259932e1a41c8db83f0a97b5ff0c2b5e07cd64068552cfd5e`

### E014

`elabPostProof`

声明 q  `sha256:c2ac6821744270ddbb294a290c8b514600ce8c242ddb5abcf16cb2fe07b3aad5`

### E015

`elabBind`

声明 q  `sha256:98104fb6f87409c86a2b8a7313d22af23af356df5db999de3bb550c1241f4ca4`

### E016

`elabWitness`

声明 q  `sha256:d8b65ccb989300d14826dd45ed82c768f984d02097cd5d2d994768ee4e7ee11c`

### E017

`elabDeliver`

声明 q  `sha256:f6217e0358cd80ade2f21264bdace92ba6356a2bb202a4d744e791f93e5355bc`

### E018

`headerOf`

声明 q  `sha256:0b2157b5b9e323bc3955855b98f4e2fe17227b5e0c7ba87608ef3f870535c1b3`

### E019

`form`

声明 q  `sha256:631d36cc48cc07ac744eaee136ec4f923f7d30ae357b494bd6da6828a22629b0`

### E020

`formPost`

声明 q  `sha256:ca6ed16001920e0d24813084ba17ea6076e7f7dc69ed35bdd745b9d56a089ab4`

### E021

`formClaim`

声明 q  `sha256:92e107fbc68af389e3c9b1186c46d5df2110f929fee1ae83cbfd6647e426d3bd`

### E022

`formTemplates`

声明 q  `sha256:3fe76cd145cfe3f761358a3b46a4c9a1434c237dee8650156100ccb7c343a874`

### E023

`freeze`

声明 q  `sha256:edae9f49e7b5ad17ebda6e84f801ac23af0bd77872d98f98752a6756356499cf`

### E024

`freezeProcedure`

声明 q  `sha256:f35f31d6597567a781ecff061d162283bd94c1fb3e6849bf2f799edc16f14ab5`

### E025

`validateBlueprint`

声明 q  `sha256:3834fd1605ddffcfaa76f623275924212d9cb56d86b542590f25d359fc23505f`

### E026

`writtenEqual`

声明 q  `sha256:9da020fb4c7f9bd6daee2a9026ba7e377091eef83f683600f8420a21903a7627`

### E027

`readType`

声明 q  `sha256:34bc3ca198908a4a9066d68adec7fa363e5cb53b9a7f7a3d6b4ac065517d2e4b`

### E028

`readEffect`

声明 q  `sha256:c223b5809577f6fd84e06d7fb9ca245865d8a25b451074bcdb84b0361acae7e6`

### E029

`modes`

声明 q  `sha256:08946f866bbd97bae6bef17e4e80d270aa1648f329362d09f88a641ff0211d74`

### E030

`readSlot`

声明 q  `sha256:dfe4ddc9446387e66aca74b875532508aa8a3da85d8b1d4ff9fd508f78068f82`

### E031

`readContract`

声明 q  `sha256:b1b0b3f7593feac2782448fc0f70bfb24441d35a3158e7b15d6bffae7cadfe39`

### E032

`inferComputation`

声明 q  `sha256:1a3e72b00a26622957c3cbabc5c52093882f360d6aefbd98a98f14048fa38119`

### E033

`checkedFunction`

声明 q  `sha256:f2cae0dffe99a13501cc9130589a3c0fd6a251cce8d0169c2659be0cd305d664`

### E034

`installBody`

声明 q  `sha256:6bb9412dffddae20510d8c1afa3c24a3cb487472c8c9e0ff8f05603a5a465225`

### E035

`procedureBody`

声明 q  `sha256:ca28fc7c47ea239f6bc79ccebb19d625adc93661986f3992cfcfd95b89e9e4e6`

### E036

`goalsOf`

声明 q  `sha256:21f409abe4b3f6629b6d8921aeec450d136d82acb839845937b5e76fb7ecde36`

### E037

`instantiatePost`

声明 q  `sha256:5cf751079e7ec4f14779436ead38a63582df2f59d32a43f48589f588c4b56993`

### E038

`bindClaim`

声明 q  `sha256:31b4c53a2e72b37a7d6809aa6e325fc99a71124cbd5e94fcb89263a34357f01f`

### E039

`proveGoal`

声明 q  `sha256:fc769bcd9f851d9978588a40f2d04fd0d23381f9a9bc573cd221bae9c82b4358`

### E040

`cover`

声明 q  `sha256:b349ca5782530c0ade47deb5cea84351226887cd275229f3f34a988ef74335b3`

### E041

`elabComparison`

声明 q  `sha256:107229529a9f8daae04053b5f92d5b27cb691f4014b436401f6205213166ee60`

### E042

`elabApplication`

声明 q  `sha256:c2180df7eed8416526b6793e11f6d95d4ae8f4ef944386459d2a19f8e95a324b`

### E043

`resolveArguments`

声明 q  `sha256:a52f5485a798fb6abcd86559bf69c204b150cf2d924787b35040a622f73ec600`

### E044

`applications`

声明 q  `sha256:deff17f2419a6382fdaeb1b1dd1322df843292ffcd90cd7b239a2a543060010b`

递归实现体 q  `sha256:3fb83ce07e0ee210519b82cb51f9cd5fad0d4428865e24b4d09accc629de5799`

### E045

`checkRelevance`

声明 q  `sha256:6a8e8fab38c02c8a4a7a9ec528c83d641f79eaae8b50b558cf7deb3a6b93063a`

### E046

`checkInstantiation`

声明 q  `sha256:c4a7869aef2c4d6162249884bb47eea3a4143c869c5a24463fd8b5c5d74ba883`

### E047

`checkTargets`

声明 q  `sha256:8bca6e018f84628055afe25699c6085929c99b7d4e4c56b967b8b7ef97b24f25`

### E048

`Registry.judgment`

声明 q  `sha256:fe3b94ac569e86a16258f9740f6c1eedeb2c37cb1cf0019df1a130000d93ef36`

### E049

`Registry.term`

声明 q  `sha256:871fcdda572e988f9fbad3d08788018cad2e8cd14a0a1719eaf2e6f4d8ecd50f`

### E050

`Registry.demand`

声明 q  `sha256:2238e47cbebd7e91b0b2f17efe6570eeb5ba896875e1fc9ffc0b22d1649039e8`

### E051

`Registry.coverage`

声明 q  `sha256:0f4895678647d13db971e36017bfb9a13a2b1edc67740b7ae2718717cd2bf7e9`

### E052

`Registry.descriptor`

声明 q  `sha256:a8983fc69671d0752894fd0e5130be3ef8afc487c913721d24ae091b98a47726`

### E053

`Registry.build`

声明 q  `sha256:e827c73a79f0e615cbde4f4ad654764fa7ef10ced1e84be4e09bb5b10a41cbb6`

### E054

`Registry.closure`

声明 q  `sha256:9c58f2ce6a2eda2a8dca3d79d09cb228c576cf71b8a023bb691f4dce482aa7b9`

### E055

`readInput`

声明 q  `sha256:a9a4506b322c07da082651b1cfaced1adb6cceefe084cf6447a6eb0d5edefc6a`

### E056

`registerBlueprint`

声明 q  `sha256:06b8f44e06be62be57e4885cb4f8bbfe70808f4cd3f19baa2bbe6b4d990c8b52`

### E057

`checkBody`

声明 q  `sha256:8677aa73fea514648c662c899cf6afc876ef3325baf9f9cc9fa3a2e94ef04683`

### E058

`procedure`

声明 q  `sha256:1439bd706a208c062a099fbd25b9d86cdc7ad2fc84bebef494c1a045743100ed`

### E059

`recordProgram`

声明 q  `sha256:2f5976c3fa90ceb01b753eedf8e38cd497076be83bfc936064e9237723256eba`

### E060

`instantiateLocalPost`

声明 q  `sha256:d63bf72568491a871f97496a94d07237ed00b3ff749145e18bcfb8833e53d306`

### E061

`install`

声明 q  `sha256:66a3809faee2bd58c91f9122d0272b167c69b15ac37d3bdf61f3e53da0b2968d`

### E062

`checkRecursive`

声明 q  `sha256:f322e57627c81090c5d83f6834cb25dd23c5a68fc05fd8235d8b0b28059f6672`

### E063

`Registry.select`

声明 q  `sha256:d9a56f53a3e3682a9b4e001a253470f9f201ed033c2828adce9e638a54a21adb`

### E064

`Registry.checkBuild`

声明 q  `sha256:155d848ff3d464c27f9062d6f6b364d19c7fa8093fac7b437aab7ee078b7cd1c`

### E065

`Registry.recordPlans`

声明 q  `sha256:6ca91443ac3747ed499764019fdf2e58788018e9cc257c4abec2de87b77aab05`

### E066

`parseUnit`

声明 q  `sha256:493a5fa33a955757ca5ac8ab80619fcdc14bec1313410ca5c661169014b3f421`

递归实现体 q  `sha256:57b372a763165bcfb408fb6e57ac5c961a8b5a77b36372f3e1696d9feca79725`

### E067

`checkCommand`

声明 q  `sha256:9b482476a6297a2e51ad5b5f2d917e20124367bc1b694d7b73c647b361a02c9b`

### E068

`undelimitedHeader?`

声明 q  `sha256:9a90c7b75db38ed6f07df90e9f90cf67fa390d9c40b099ea4bfadf599eb8de41`

### E069

`elaborateOne`

声明 q  `sha256:31034722e906183b96d42eb8a0b4d5e85098ab07180ccbb3c24122467558d73a`

### E070

`audit`

声明 q  `sha256:8121c9b555ea756e02876b8dce958d23e2f2680d8ac1246ab8a4c523f105f17b`

### E071

`withLateInputs`

声明 q  `sha256:b3c86b60ba9e61e6658dbd7c153e993404cf934be473321f02e66a4dec7b8847`

### E072

`Registry.create`

声明 q  `sha256:36e5a5cd6035a118f4446a725aeb68d559fee1afee299e49f52c2f55dc5f356a`

### E073

`localEvidence`

声明 q  `sha256:e7fd12263fd3d4b68cb50a500dd9cf101d1bbb4d736cacb18045891f86ad9dd3`

### E074

`Draft.tokens`

声明 q  `sha256:f5dac45b77db6d4006b9a8cb2d46fec9d47b9f9c2de2d6263d877e8116c04ffa`

递归实现体 q  `sha256:563a4f21cdd7dfae1ca49df043b15cc20c19d4816ec12dbdb55b93eb1bcddb41`

### E075

`Draft.pendingProof`

声明 q  `sha256:8d1efbd2df93b21240a96a99de72e7a1626719a86b45f926f98a30b2a70f4de5`

### E076

`Draft.inspect`

声明 q  `sha256:3e1d8d0d14bf73c2ba6bf1715663aa0e9701141cd409b9661f1716e23916d009`

### E077

`Draft.preview`

声明 q  `sha256:df318e89634b03c90c4f6893ba2078bccbcada1f924bdb7f775103d581bc6499`

### E078

`Draft.lexical`

声明 q  `sha256:dc75b43c2e472843957df5fdc616ff3c7d373cb96022d109bcf5140257363d59`

### E079

`Draft.syntaxError?`

声明 q  `sha256:e9770236928464f2a0c5f466dff96274cb80d2e8373297f2970cf3181aecf648`

### E080

`Derive.elabCompact`

声明 q  `sha256:745a91f925cb98d725f06823e5b45612d7312cfc0f0f3874945d96b99a42244e`

### E081

`Derive.rejectEnum`

声明 q  `sha256:28c309a2d2ba54c9a892408e9fc11bcb706dd13c7a3fc86a22db58ad5e86f8e1`

### E082

`Derive.selectPlan`

声明 q  `sha256:761f07564c97f5ff33ea40783bc4edfec5b45f4563733567052678401aa9edc5`

### E083

`Derive.Plan.terms`

声明 q  `sha256:328574977e77902e5e798eea1d9dcfdbbf683f9df8722576dde3672cd2119fcb`

### E084

`Derive.coreStruct`

声明 q  `sha256:1491901fef14637536ca73e82ac0037168dc76a7a4d09f609b5029190b50ace6`

### E085

`Derive.makeView`

声明 q  `sha256:944e8f267f8302e8aad30805ff2bac49a18f1ba219fa965039ed55c75d135d19`

### E086

`Derive.register`

声明 q  `sha256:a6b62adf0a94e7a50d4084827899bdde3756df5211d5c803fa10b178df200acc`

### E087

`Calc.calcTactic`

声明 q  `sha256:a43677a3a31c9b8051edf19c5977200c408c5c4863e927b6ddff6c7c31f164ed`

### E088

`Calc.plan`

声明 q  `sha256:b8ebf2b1725cb31db6cd7daefb3b77897d953aa40a18f806cda964b8457f74c8`

### E089

`Calc.checkChain`

声明 q  `sha256:7570c8ed44dd03b12bb2040a91d571eed21fe6989b6b4edfe77c5c41e2d8d5d2`

### E090

`Calc.compose`

声明 q  `sha256:6db852b1146d25e2f1083c9a1130bbef86ccb9f8b4d047c550bd61bf5eae08a7`

### E091

`Calc.evidence`

声明 q  `sha256:4285dd320869acd192d83c22ffde3a9eda5d06cc59eb402b0ea40d31210ebc76`

### E092

`Calc.operator`

声明 q  `sha256:adb9477ec8cf97265ed40fcca90ac0ab51bf40fe1d4bcf481c2228b8a382998d`

### E093

`Calc.freeze`

声明 q  `sha256:8ba46e391f08d6804b08950cf1441c478df1dd1a031aa146eb9fcfbaa3762627`

### E094

`Calc.boolRoute`

声明 q  `sha256:bb712e500817701baa296e595b466a1e2742a68fbe6d0c3e870d23bca3eadac1`

### E095

`Calc.choose`

声明 q  `sha256:abd19bc963b9c8dd95697827443da09ba3d63ad6f6a45b440568c93964798cde`

### E096

`Calc.finish`

声明 q  `sha256:15969646dcea72c3212f303666173a4325b2a90a9e2d5ed74912dd6f7c59daf3`

### E097

`expStruct`

声明 q  `sha256:cf4514b094c7c9f3823ea2e334c7506649e236c28bd41a1c7c50cae927dbff93`

### E098

`expStructGen`

声明 q  `sha256:bf5b04ee06f3466ad87ddf95761225ab0311940f491b7e46cc1dc6c725d550c3`

### E099

`expTrait`

声明 q  `sha256:89b3a1ec8a5a62fded32ea6834af3e0b7ed2c277b8f196a55ed593b0c2960f05`

### E100

`expTraitSelf`

声明 q  `sha256:9b3ed6c729bf7a9b0734927d1d9a835dc9629801e63a270055a3fc92c68dc92d`

### E101

`expImpl`

声明 q  `sha256:78becdf436b3606695a439ee59a6005e39559f66567d9bfe8d2afeb2e1443b0d`

### E102

`expEnum`

声明 q  `sha256:7b7c1857056cee2c38ad3020a1767c959bdee242b6d5be0e348c92f4ffe35927`

### E103

`expEnumGen`

声明 q  `sha256:a1b3607338d3f0b362edad6bbc64715ffcc079f536d4e9956753a9eb500c288e`

### E104

`expExpr`

声明 q  `sha256:de959a6ebd4cef3be7b7f7a6e8c4fbfd802f252b8469f54c71176785ef38e339`

递归实现体 q  `sha256:d3e7dba8cc478410ddd94a2224efa379bc21ba96b4e7d268c0753361557fa505`

### E105

`expType`

声明 q  `sha256:6d26b7c3dda3c99ac711fb89256e377e8d89c51076a7c6f14d8807b0cafc9960`

递归实现体 q  `sha256:93a00cc83a40fe075271750005580a7029421b9547984dddf90010e4c3ed58fa`

### E106

`expPat`

声明 q  `sha256:a62ff18b9f61a1ed3c537da2f7390154e8d75f9f6ee68bc1ae891c3b8d89c991`

递归实现体 q  `sha256:63b7d1e957f816a4f21932392c7685c949f09e61b9b713f614fcf717d4af9174`

### E107

`expProp`

声明 q  `sha256:d3a50b798c1f1b749189003016e71f7cf247e8a8f71d68db2d2d9dae15ae0f3e`

### E108

`expBlock`

声明 q  `sha256:fc0e6b24705f59803ce903773751c0988d27c97d054835083c55586f6cd36c81`

递归实现体 q  `sha256:2b363dd4a1140bfcf6bf568cd0467343d7e3809d00d2cc7c00491c577a735a66`

### E109

`expLetsList`

声明 q  `sha256:d3e11f678420d719339d948c3bc8ba454a13e97832ab91a3309bf9ee88d98d0d`

递归实现体 q  `sha256:fb462af98534581b413958e82c1e2bca3eca4ee651cf3e2f2c65c017216c8236`

### E110

`checkTypedOps`

声明 q  `sha256:3cb55846f7e790f8193058ccc58780b6eb9761e75a328ad4a1431e777a513fb5`

递归实现体 q  `sha256:3c0d3964e84ac1a109fba91c66102fc06fc26b1029f1a5e2f9b79216b56ccad8`

### E111

`holds`

声明 q  `sha256:9535ca04843a137d52f4caaf3c2d419cd261da2fad277f62c8bd7b086213ab3e`

### E112

`expParams`

声明 q  `sha256:24db2e1e833cbec88593a800e41502a5160341ef9770fa00ac9961d3aef80814`

### E113

`ordinaryTerm`

声明 q  `sha256:b3cb9383989d0d6462863ec9edc86384520c97da97d51f4bc5a9282702a87052`

### E114

`prepare`

声明 q  `sha256:c7ce7d9a71c7987699878ad801b4b1248c9202f0973dbf999e20a9aae5247772`

递归实现体 q  `sha256:ae88a93a5b12f4ee7150c33ec565e030cd8427a57ab75977fa035a89446c0bb2`

### E115

`expressionTokens`

声明 q  `sha256:096e7774634cc384a4fa50c10fe5731e6baa44f7b6c696cf3801715b7f81c9e1`

递归实现体 q  `sha256:2df935928fa25cde08027896c4b01a84f2afd519df97827b512cbe4f17891525`

### E116

`readLevel`

声明 q  `sha256:9dd03a2dde467b122b45b0c52fc1c7cd2b6bbd72fa402cff5a5bdbe7891ba3ef`

递归实现体 q  `sha256:b77113f2eba4b2eb7cec340a88be61a986790ae7a5160946b997dfa19120d1b2`

### E117

`readLevels`

声明 q  `sha256:c52ebdbf2a98dbf9811c7aff338601e53f68e433aaea764a8f82e43ff07e3841`

### E118

`elabSourceTerm`

声明 q  `sha256:d6ccab120a534b39f9187d55158ca6013bd10020a10aa13b1f3258da9abed263`

### E119

`elabPath`

声明 q  `sha256:4e6dab33d07e697e4f77fe6cbaea4359fe502988d61101a48962042a55500b1e`

### E120

`quantify`

声明 q  `sha256:6397583eae78bda8a41e3d7147e267cb9d924018432f71a6d33399b6a9aa0b6c`

### E121

`familyTerm`

声明 q  `sha256:c5c907e20648b44642e31a2416cc1d3a0ac0c101d0a8997adbd3e6c3f96e7965`

### E122

`logicTerm`

声明 q  `sha256:b410cf107c5f10f864a3217795781f28b32035bc36c1ccd1ad65c761c6dfe024`

### E123

`elabGenericItem`

声明 q  `sha256:78efbf60af418ae656e19b883274b414257fa7636f6e9bb1d36c163a8bcc89c7`

### E124

`atLevels`

声明 q  `sha256:bb722236257c081d087174d18cdfb08a7a34105f420925da21cea1d26eabfe7d`

### E125

`positional`

声明 q  `sha256:5e16125586dc470ffafcd641c7dbc52db3c1d56977bc66d7abe06fb5e5fd9d78`

### E126

`positionalHead`

声明 q  `sha256:13530b4d1ac413088cac2c7c96223ab2e1a914292a18003699564c5b3b853ef8`

### E127

`matchTerm`

声明 q  `sha256:4adf38fc5857d7f7fce37abddd39b93b92969a78ea9aa93785762dbebcf0ea57`

### E128

`project`

声明 q  `sha256:9440449408a9c44cd41b0366edc5c897537b07a012dcbeef7f1073a59c15f4a2`

递归实现体 q  `sha256:95f75ecbf56173628fb6a5d0f9feec16905b6c4fb8a9f470161e46a7bc451980`

### E129

`elaborate`

声明 q  `sha256:4d7bce66bdeaf2a96cd5d014a0059a68c81d193e640cda697ac98101fd977f43`

### E130

`lower`

声明 q  `sha256:09160d5381a2956ef59d5a2e84bde265e2803a9a825e488dbc052f7ab5cab608`

递归实现体 q  `sha256:7d05fc63002e7cceda7fac15dea3faea6de3e5e8b64724649b096e666a9f4324`

### E131

`lowerBlock`

声明 q  `sha256:28d54a6186635b707c985538e3005fa027de44acecd193799bdb582720883843`

递归实现体 q  `sha256:f7f1b05a870d0dcf41065bf4f39ad6e369d3e6a2e470c8107d0ae0dcb5c4c642`

### E132

`lowerIf`

声明 q  `sha256:54f6b4d97ba724115a91acc03c3a40a5354daa22e330513c0875d1aba387b27d`

### E133

`lowerLoop`

声明 q  `sha256:a9cb5aa31dc418fb3da3b0b2a3c58ef50a351d8d8e4a9422a986a03024a890df`

### E134

`lowerArgs`

声明 q  `sha256:a16ca21408fa6fbf5d8d42fd696eaf29b6f115d3de4d2a1d1b12ac6d20f7c3ad`

递归实现体 q  `sha256:20abc2af39b1cd50a1a4f32f0cc0cd25ad142d1b7c83401718e03bdd7616895e`

### E135

`lowerRecord`

声明 q  `sha256:c43fada783fbd38ba28c233a4a5973929b8964bf50881677fd77d518b4402deb`

### E136

`writtenCall`

声明 q  `sha256:ea66fe438d27f9e4abd6d988d35539dc15097997742fb015621a4b00e7f46379`

### E137

`strictOperation`

声明 q  `sha256:894eb220579f8cd46e6f67871fce763c596852eea3ba8a8750e1de5d0bd5e46d`

### E138

`withCallee`

声明 q  `sha256:b34dd4bb3c8b3ad2f3b072ed0c4a793b820b4b92c861a614931581cb09c58b4b`

### E139

`advance`

声明 q  `sha256:3ec81c180de7f95f344a7b8eef3026d0a1670a712e2c5b443c0a84948ac31e7a`

递归实现体 q  `sha256:235bf9f070bb6b8ecfa59d8eac44e0371689fb9a6704e8cec6957ec229ecc9e6`

### E140

`elabProcTerm`

声明 q  `sha256:7677f952c44bfdf53b6677422ed4d8105f99d0a8750064632dcacb82754dee2a`

### E141

`elabLambdaResult`

声明 q  `sha256:158f9f18bcabe46dacfb41efca29ea98eec286d70b50358e70b90dc45a8085ca`

### E142

`recordFields`

声明 q  `sha256:0340c5c73274bbb521f095b5cd597829b9dcd54c29a9fb9e7798fc8c56b166b3`

递归实现体 q  `sha256:617a81628c1886f0948d7cea107e0a0592dd482d7c35220ab445e80dd4b63334`

### E143

`FieldInit.resolve`

声明 q  `sha256:362bc18fada4931e20f9e5e98309bc322aab233684bef0e49edf39341ef962c7`

### E144

`ResolvedRecord.plan`

声明 q  `sha256:15fe4b76daf3c2c7789f3dd62cf1b4f7abc89f91a06024f6f80182e94bae58c7`

### E145

`CtorView.select`

声明 q  `sha256:5257f5e6f063b593141d0e1014f8c70b2be39d18f82f01e31879e060e569a69d`

### E146

`patternTree`

声明 q  `sha256:42ca7129e009e7b3c280ad691da4a4969fca79d9d2e412ccca87bb1ac622d75b`

递归实现体 q  `sha256:fe5961d5e83c467322af37dd75627ad45a0e5ca5432fc7ea6ec46160b69dae3b`

### E147

`Pattern.binder`

声明 q  `sha256:b8afe77ec8ec36910d7cec4b5f99a71c467f716186593bc93b58ccdc5f2f469c`

### E148

`Pattern.wrap`

声明 q  `sha256:f4ae9fba4f9578f383ceb53bc87c61f33a3120c1b157a8aa59d1d056c4ef714f`

### E149

`arrayBound`

声明 q  `sha256:2cc6eb47fc6e38b2b01df12fcab50e72e67edb50030c49f6224fb24378b6c246`

### E150

`writeIndex`

声明 q  `sha256:73b1fb960c16e1901a4e43778eb82350d0a8a171a25d719acf7b0aca43dc1a4c`

### E151

`admitPattern`

声明 q  `sha256:cbb2a25d2a76cfd3e941bd4b15571f51c5699dfbeb87b6df3c6874342fd74872`

### E152

`Boundary.admit`

声明 q  `sha256:1ecb4cda16f0828860a510e5d0f34e157ae064b1002316a9ce8a16e21d60a1e1`

### E153

`Boundary.outcome`

声明 q  `sha256:59ee50669e4fb44f150c2f144d5061f68cf0b466ab51968eed13cd1380709315`

### E154

`Boundary.sealEffect`

声明 q  `sha256:233bed234c59afdefeac1ec4a8f1ba7690112ae13fa4a12090e3a65c438955db`

### E155

`Boundary.succeed`

声明 q  `sha256:054ae62a8a0db24b768d03c473c906ebf67e0b0266ed8b8bb424477a9aeb2452`

### E156

`Boundary.failWith`

声明 q  `sha256:b6ccd09b2c3763153f3f5dfeff403701c865b70d45118a331f0a5c39bc7d53df`

### E157

`Boundary.join`

声明 q  `sha256:9fd7b9825f67da41d65f6bbde2a9f6729b990a522f8cd8261e898acebc98da91`

### E158

`Boundary.admission`

声明 q  `sha256:5d08effb11d31ac599465dadaab4650fd179943b060fed9662782e274d5d2dfc`

### E159

`Boundary.propagate`

声明 q  `sha256:c01aea955df180cc5378238b2a59392b0b095355a8fc3692893228157f4df9c8`

### E160

`checkRank`

声明 q  `sha256:755457845ff1704c736031688b78c90229a6ab156ea1953bd142e1549e447375`

### E161

`loopMachine`

声明 q  `sha256:431fb6e58e267e7f9dedf43fc6369c935bbe3dd64d53e3f76aecd1ae7c50e103`

### E162

`Eff.runFrom`

声明 q  `sha256:74279b4de2208b68048307b858068ffcf1b73202996547059768371c0f249f93`

### E163

`Eff.resume`

声明 q  `sha256:01f81cd7568379f291d20bcbf820f6de1a1178773ff852e3fc64e6f8ddac556e`

### E164

`Eff.bind`

声明 q  `sha256:9add65cfa73856f69b98bd6cf55afa4d3f96077e68f4396a3d82315e780bcd92`

### E165

`Eff.perform`

声明 q  `sha256:6e80c030ae305f93d9b845bfe298061eee9b2b99d698ff2c67a9c8fa8cc544a9`

### E166

`Eff.ret`

声明 q  `sha256:c263dc7eda9d4ef78a6940ed3fbabb4d93493464a0d37d3bcf210115465c3b30`

### E167

`Eff.iterate`

声明 q  `sha256:5f093d420adeb20b187a987a0918bcc6bfbcd98e5f8941fedbff428a1d35061a`

### E168

`Eff.forValues`

声明 q  `sha256:41e12f05ac55882dfc8b75f9c6fe68ea551ba58c8bec7afe33ec326a90c79f36`

### E169

`invariantProof`

声明 q  `sha256:b508f9df3d00fb381527b745cd21ec1db53cd27ae9caf6c159337c41269e2edf`

### E170

`Eff.ReturnPost`

声明 q  `sha256:382c955e6a4b57dd3701ca6b507feb6049947202d9104db3f89f3c3b66c2a2fc`

### E171

`validateCaptures`

声明 q  `sha256:26939351fbd2c47569900816570551b380243dcf796dbaac5aa5e5dc82ab058a`

递归实现体 q  `sha256:b5a26b2fdcf83e3edf0bdef83f8da8907b7206b445b3742b0549b8964aa7b0e6`

### E172

`preflight`

声明 q  `sha256:9a3e8b98b86dc51f5b818d95b1c26cdaec24603b68cc507003ed1004eb349b82`

### E173

`raiseTo`

声明 q  `sha256:b549e0b092b61a57ce14f65d9176ffb4d3d3d12cf0349f3aabae68f006188c6c`

### E174

`strictChild`

声明 q  `sha256:dcc4739b643276acd1c679c13233fa01b8cf1e8af469ccf87d3b43677d710f39`

### E175

`Boundary.done`

声明 q  `sha256:f458adae0293838122c685be4134b645fbff5447f359e2667a6cfa63caf07bf6`

### E176

`traceMatch`

声明 q  `sha256:40af2897e5754bbfaae37ca90c07e078b5072cd1c12a6bfe23f75654e2498ea4`

### E177

`checkSlots`

声明 q  `sha256:16e3f5e6a25d914f8caac551f10e7de02e0320b3c1b1c7223b22c37d2ada5831`

### E178

`genericExpr`

声明 q  `sha256:9204c0e7b441cfe41b33ad50137edb06488c645c3cd87556982f0f3861e1cefc`

### E179

`openLambda`

声明 q  `sha256:cd404d6599b82c8db2fdef2a5834d2208b09c1b6392c35e2895c8869d901248e`

### E180

`Eff.Runs`

声明 q  `sha256:1c0157da28bdb176376dc72a90d5f6824dfd9324d4b93dd996fac731bb51095d`

### E181

`inferStatement`

声明 q  `sha256:5a42f63d329e7bb0febf8e4878e3de3fc414b2f7e2ab47eae4fc1f844220d063`

### E182

`readAnnotation`

声明 q  `sha256:eff1c0bf6c837c779aee2bec838a72da2e721dfe28a93dafdda8bf610b1f8e61`

### E183

`checkSnapshot`

声明 q  `sha256:d98300a1dcf3944b57a4aa9dadad6af02ae9c6633d54359c9d7fe615fd5e808f`

递归实现体 q  `sha256:4787918a11f363a06188309e311d454a63de31b5cbed321f1e8ed18dee37d973`

### E184

`control`

声明 q  `sha256:c60aa154be6d681a1195a77389259a5d921e62ed5f32efe17f660bf7c57c2242`

### E185

`lowerMatch`

声明 q  `sha256:7b8db0c9f1c225fa3bdd23abaa3d5ac62d1e1afffdb57ef2ccc770f3ef90547f`

### E186

`ranked`

声明 q  `sha256:730f77ac8ecd9bea6f248f409cb17bc825ea8e6c10ea80eff3d375c6f32ebd59`

### E187

`forValues`

声明 q  `sha256:e3db397c3b721be95e80f3e2ce2586e71608daed7aa0ea4fb8f11996be5b4b78`

### E188

`Eff.liftPure`

声明 q  `sha256:97e4416fd8bfddf6ad712b79ad276a3c229c8df0dde68008a7ac8162793cf806`

### E189

`Eff.inCalls`

声明 q  `sha256:83f68e2128e7f80e274ab3be944f5c8325d81b7d12d36e74ed2378c1ba930d90`

### E190

`Eff.raiseState`

声明 q  `sha256:679e6645d28d365a9632535c4f7169a9825f63f99124a862fce169711d4df383`

### E191

`Eff.never`

声明 q  `sha256:0356df6f0abffec901fc210bfc72b2cc4419dbbe348431d39493c4b5597fba97`

### E192

`Eff.mapEffect`

声明 q  `sha256:c6d963ed117383043ab4e494822dcee560b92b711dce0542bef52841fd38529b`

### E193

`pureEffect`

声明 q  `sha256:785b95b86f8e255c0b0dc88f86b1d1e926b11e0ae0ecf4a7889a9ede03ca76dd`

### E194

`expandArithmetic`

声明 q  `sha256:b546f3200b208fbd0e5989263b662a42b057e6d32b31ee01f658ac36b0a48304`

### E195

`schemaFor`

声明 q  `sha256:0312c6e8ea6d69b37543693933660eed205d3f37693bb12c1e8d27b89241b64d`

### E196

`matchFields`

声明 q  `sha256:fddebf2018d599ddca313f4b0a799e7701617e7d8f0c29133e1134f33dae7d16`

### E197

`Schema.assemble`

声明 q  `sha256:98b67866d820a4e918c2a94f6c5b1230022aa590b38324307292ebd1be348008`

### E198

`CtorView.read`

声明 q  `sha256:5be4f277bb7ef45d8a90429359a70dba090c79df8812973e66902121c6fa60b5`

### E199

`generalizeFacts`

声明 q  `sha256:d25574a4fde3070d9647171f9c33172dd8827ba044de61327d792ca931462f7c`

### E200

`Elimination.eliminate`

声明 q  `sha256:9b5c4023fdd8fa4ad4c333fc463399567ea2a7bb9257c9ee85ed59f6747f6046`

### E201

`Elimination.supplied`

声明 q  `sha256:a4e4264b3a9218d1d7ea83c1357e87d89aec8f0202092d659a75e61ebc0f66c8`

### E202

`Elimination.arms`

声明 q  `sha256:15f172bbd5f637a44790bfbdd35d8dc6641b3aff3818d7df5acb48996f09a2b5`

### E203

`Journal.recover`

声明 q  `sha256:f1181c87ea2dc3128d3b0b65dc6dd6f29ab826c05f1ec310ecd1be88f1347e61`

### E204

`Journal.reconnect`

声明 q  `sha256:062fbbb8192e467059693461f2dc1adeed7acf113b354e1e431076e73ad4b3f0`

### E205

`Journal.decode`

声明 q  `sha256:4836681541c236d85307b12c62e7e59b1a6476588f2440cf3d929e9156526e2a`
