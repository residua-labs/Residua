# 静态语义

[English](STATIC.md) · [RSD 0.4.1 参考手册](README.zh-CN.md)

## 如何阅读规则

表格给出每个用例要求的结果。关卡指作出判断的检查。接纳要求关卡相符且没有拒绝原因。拒绝要求关卡相符且包含列出的全部原因，同时可以有附加诊断。

接纳只针对指定的检查。例如，用例可以确认某个无效选项已被排除，或未完成的草稿保留了相应义务。证据待补或仍需输入时，不能接纳所请求的交付。

用例集和用例标识符须一起使用。`V041` 对应当前语言。`BASE-A` 与四组 `AUTHOR` 用例跟踪早期要求及其兼容性检查。旧形式按相应版本理解。本版可用的形式见语法章。

标题中的核心契约编号对应以下版本。

`sha256:a4e726d795bee33cd3e366f36734752041f5ad0d542346e26fedf861668548b0`

## 主题

* [规格、普通定义与判定依据 · C18.0, C18.1](#s001)
* [选择与实际产物 · C18.2](#s004)
* [作用域与后期参数 · C18.3, C18.4](#s006)
* [判断与要求出现的位置 · C18.5](#s008)
* [所请求保证的证据 · C18.6](#s009)
* [依赖闭合与证据流向 · C18.7, C18.8](#s011)
* [记录形成与求值顺序 · C19.1](#s013)
* [记录内部的控制流 · C19.2](#s016)
* [值、证据与布局 · C19.3](#s019)
* [源程序与语言版本的变化 · C19.4, C19.5](#s021)
* [用例覆盖和结果的适用范围 · C19.6, C19.7](#s023)
* [声明规格](#s025)
* [主体与见证](#s030)
* [实现与兼容性](#s035)
* [执行主张与规格包](#s041)
* [过程规格与义务](#s045)
* [记录简写与构造子名称](#s052)
* [比较编写成本](#s055)
* [包身份与交付](#s056)
* [实例化函数规格](#s062)
* [在表达式中接入效果](#s066)
* [恢复过程结果类型](#s073)
* [相对构造子模式](#s078)
* [函数推断与契约](#s081)
* [过程接口与路由](#s088)
* [派生实例](#s092)
* [兼容性与转发](#s094)
* [检查模式匹配](#s096)
* [演算证明](#s101)
* [带索引的数据与分支证据](#s104)
* [解析、对应关系与推断](#s107)
* [总性、执行与转换 · C3.1](#s111)
* [定理与证明无关性 · C3.2](#s113)
* [计算相关性与擦除 · C3.3](#s115)
* [检查、证据与局部状态](#s116)
* [行为等价与机器状态](#s122)
* [分类与代表 · C5.1, C5.2](#s125)
* [每份生产请求的单一决策 · C5.3, C5.4, C5.5, C5.6](#s126)
* [翻译步骤之间的关系 · C5.7, C5.8, C5.9](#s127)
* [组合与翻译期间的效果 · C5.10, C5.11](#s128)
* [执行精化与有界观察](#s130)
* [判断与证据身份 · C12.1, C12.2](#s132)
* [程序、证明与生产身份 · C12.3](#s133)
* [跨上下文的受检复用 · C12.4, C12.5, C12.6](#s134)
* [否定结果与覆盖](#s135)
* [并发求值顺序](#s137)
* [处理器与观察 · C8.1, C8.2](#s138)
* [干扰与安全 · C8.3, C8.4](#s139)
* [复用组合规则 · C8.5](#s140)
* [暂停、恢复与资源状态](#s141)
* [绑定、命题与草稿](#s145)

## 规格、普通定义与判定依据 · C18.0, C18.1

### S001

普通函数可在规定的推断范围内推断接口。引用蓝图的实现必须继承该接口，不能局部改写。过程规格须注明效果。具名满足性要求须写在规格中。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S01` | `kernel` | 接纳 |
| `V041` | `V041-S02` | `elaborate` | 拒绝，须含 `BlueprintHeaderOverride` |
| `V041` | `V041-S04` | `elaborate` | 拒绝，须含 `ExplicitEffectRequired` |
| `V041` | `V041-S05` | `elaborate` | 拒绝，须含 `SatisfiesOutsideSpec` |

### S002

实现使用蓝图的参数槽、正常结果和异常协议。已指定的可选结果允许传播缺值，无需重新猜测返回类型。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S03`, `V041-S06`, `V041-S07` | `kernel` | 接纳 |

### S003

根据源程序重建并检查类型。先选定实际实现并实例化其目标，再检查证据。已闭合的核心可以有尚未使用的待证目标。交付还须满足所请求的保证。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C01` | `DeliveryClosed` | 接纳 |
| `V041` | `V041-C02` | `SourceCorresponding` | 拒绝，须含 `SourceCorresponding` |
| `V041` | `V041-C25` | `CoreTyped` | 接纳 |
| `V041` | `V041-C47` | `RealizesBindings` | 接纳 |

## 选择与实际产物 · C18.2

### S004

在构建前固定选择。随后用独立且不可变的请求把该选择与实际制品、映像和入口绑定。不同产物须分别绑定。不得根据证明成败事后选择。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C03`, `V041-C05`, `V041-C07`, `V041-M17`, `V041-M18` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `V041` | `V041-C04`, `V041-C06`, `V041-M16` | `RealizesBindings` | 接纳 |

### S005

优化若改变了制品，须重新绑定。即使各对象都已通过局部检查，仍须核对相邻实际对象间的对应关系。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C30` | `RealizesBindings` | 接纳 |
| `V041` | `V041-M23` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |

## 作用域与后期参数 · C18.3, C18.4

### S006

每条子句只能使用当时可见的参数前缀。扩展该上下文和实例化无论先后都须得到相同结果。后面的条件不能补足前面缺失的输入。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C08` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `V041` | `V041-C09` | `BlueprintInstantiated` | 接纳 |

### S007

主张的主体是完整函数。后期输入属于规格作用域。其定义域和值均不得捕获某次调用的参数槽，包括经别名或隐式实参间接捕获。可用闭合的类型族描述不同调用。逐一检查供值阶段。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C31` | `TargetInstantiated` | 拒绝，须含 `NeedsInput` |
| `V041` | `V041-C10` | `TargetInstantiated` | 拒绝，须含 `ForbiddenCapture` |
| `V041` | `V041-C11` | `DeliveryClosed` | 接纳 |
| `V041` | `V041-C12` | `elaborate` | 拒绝，须含 `given_captures_call_slot` |
| `V041` | `V041-C13` | `TargetInstantiated` | 拒绝，须含 `EffectAdmissionOutsideProc` |

## 判断与要求出现的位置 · C18.5

### S008

重新计算判断并检查实际证据。同一份受检证明可以用于该判断出现的两个位置。请求中须保留这两个位置，复用前核对保存的证明字节。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C14` | `DeliveryClosed` | 接纳 |
| `V041` | `V041-C15` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |
| `V041` | `V041-C16` | `EvidenceChecked` | 拒绝，须含 `immutable` |

## 所请求保证的证据 · C18.6

### S009

见证须通过已检查的投影给出请求指定的命题或数据。须绑定实际映像和每次要求的执行，包括所有允许的停止结果。投影不能隐藏尚未解决的依赖。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C17` | `TargetView` | 接纳 |
| `V041` | `V041-C18`, `V041-C19`, `V041-C20`, `V041-C21` | `TargetView` | 拒绝，须含 `TargetViewMismatch` |
| `V041` | `V041-C24` | `TargetView` | 拒绝，须含 `Pending` |

### S010

完整交付包括所有请求成员和全部联合目标。只检查源程序或逐一检查各独立成员均不足以证明整体覆盖。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C32`, `V041-M22` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `V041` | `V041-M21` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |

## 依赖闭合与证据流向 · C18.7, C18.8

### S011

检查所供证据的完整依赖图。证明可来自已完成的外部依赖。尚在构造的目标不能直接给自身供证，也不能经另一待证目标间接供证。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C22`, `V041-C26` | `EvidenceClosed` | 拒绝，须含 `Pending` |
| `V041` | `V041-C23` | `DeliveryClosed` | 接纳 |

### S012

填充证明槽可以改变证明项，但须保持已选计算。尚未解决的证据，包括从目标取得的字典，不得反过来决定当前计算。后续构建可以显式使用已闭合的数据。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C27` | `EvidenceNoninterference` | 接纳 |
| `V041` | `V041-C28`, `V041-M19` | `EvidenceNoninterference` | 拒绝，须含 `EvidenceBackflow` |
| `V041` | `V041-C29`, `V041-M20` | `DeliveryClosed` | 接纳 |

## 记录形成与求值顺序 · C19.1

### S013

先解析结构类型，再处理字段。每项初值按书写顺序恰好求值一次，向后传递当前局部状态。保留各次求值结果，到装配时才按构造器顺序排列。打印和存储的计划须保持求值顺序。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S09`, `V041-S10`, `V041-S11`, `V041-C36`, `V041-S25`, `V041-M12` | `kernel` | 接纳 |
| `V041` | `V041-S37` | `SourceCorresponding` | 拒绝，须含 `InitializerOrder` |
| `V041` | `V041-C33`, `V041-M10` | `RecordEvaluationPlan` | 拒绝，须含 `InitializerOrder` |
| `V041` | `V041-C34` | `RecordEvaluationPlan` | 接纳 |

### S014

每个声明字段必须且只能给出一次。此形式接受独立的运行时字段，包括显式运行时字典。若同一用例同时测试字段依赖性和运行时可用性，两项限制都要检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S28` | `elaborate` | 拒绝，须含 `DuplicateField` |
| `V041` | `V041-S29` | `elaborate` | 拒绝，须含 `MissingField` |
| `V041` | `V041-S30` | `elaborate` | 拒绝，须含 `DependentRecordField` |
| `V041` | `V041-S31` | `elaborate` | 拒绝，须含 `NonRuntimeField` |
| `V041` | `V041-S32` | `kernel` | 接纳 |
| `V041` | `V041-M14` | `elaborate` | 拒绝，须含 `DependentRecordField` + `NonRuntimeField` |

### S015

普通检查使用字段类型。字段类型不能确定未知的模式所属归纳族、授权捕获可变变量、证明依赖类型搬运或补充缺失的控制流规则。转换未决时须请求更多输入并保持原求值计划。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S08` | `elaborate` | 拒绝，须含 `FamilyRequired` |
| `V041` | `V041-S12` | `elaborate` | 拒绝，须含 `MutableCapture` |
| `V041` | `V041-S26` | `elaborate` | 拒绝，须含 `UnsupportedEffectContext` |
| `V041` | `V041-S27`, `V041-C46` | `elaborate` | 拒绝，须含 `ConversionUnknown` |
| `V041` | `V041-S36` | `elaborate` | 拒绝，须含 `DependentMatchTransport` |

## 记录内部的控制流 · C19.2

### S016

字段可以保存效果描述而不执行。接纳请求须位于过程内且效果兼容。跳转阻止后续求值。静态签名仍须考虑不可达字段中的操作。传播失败需要已知的返回协议。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S13`, `V041-S15`, `V041-S23` | `kernel` | 接纳 |
| `V041` | `V041-S14` | `elaborate` | 拒绝，须含 `EffectAdmissionOutsideProc` |
| `V041` | `V041-S22` | `elaborate` | 拒绝，须含 `EffectSignatureRequired` |
| `V041` | `V041-S24` | `elaborate` | 拒绝，须含 `ReturnProtocolRequired` |
| `V041` | `V041-M11` | `SourceCorresponding` | 接纳 |

### S017

仅当类型头和此前各项初值均能正常完成时，完整记录才约束正常结果。提前返回按实际返回值贡献类型约束。只有失败出口无法确定成功类型。存在不可达后续代码时可能须标注结果类型。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S18`, `V041-S19`, `V041-C37`, `V041-M13` | `kernel` | 接纳 |
| `V041` | `V041-S20` | `elaborate` | 拒绝，须含 `ExplicitResultForDeadTail` |
| `V041` | `V041-S21`, `V041-C39` | `elaborate` | 拒绝，须含 `ExplicitResultRequired` |
| `V041` | `V041-C38` | `PR1` | 拒绝，须含 `SeqNormal` |

### S018

提前退出时须说明已求值前缀取得的资源如何处置。即使最终没有装配记录，也要由受检的退出帧接管或释放这些资源。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S16`, `V041-C35` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `V041` | `V041-S17` | `DeliveryClosed` | 接纳 |

## 值、证据与布局 · C19.3

### S019

简写字段按词法作用域查找值并遵守阶段限制。目标标签不提供局部值。纯快照可以保存过程描述，但不能执行外层过程的操作。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S33`, `V041-C40` | `elaborate` | 拒绝，须含 `EffectAdmissionOutsideProc` |
| `V041` | `V041-S34` | `kernel` | 接纳 |
| `V041` | `V041-S35`, `V041-C41` | `elaborate` | 拒绝，须含 `UnknownIdentifier` |

### S020

布局和序列化须绑定声明的结构定义。仅改变初值的书写顺序时，选定的布局必须保持不变。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S38`, `V041-C42` | `LayoutBinding` | 接纳 |

## 源程序与语言版本的变化 · C19.4, C19.5

### S021

源字节改变须复查来源对应，接口改变须重新实例化要求，实现改变须绑定新的核心或产物。即使显示名称相同，添加包装、改变后期参数或选择另一视图都可能需要重新检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-C43` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `V041` | `V041-C44` | `SourceCorresponding` | 拒绝，须含 `SourceCorresponding` |
| `V041` | `V041-C45` | `TargetInstantiated` | 拒绝，须含 `TargetInstantiated` |

### S022

解析前确定源程序版本。早期程序保留原规则。跨版本关联需要明确的兼容证据或成对比较。不能用解析失败来选择另一版本。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-S39` | `A4` | 拒绝，须含 `RecordEvaluationPlanRequired` |
| `V041` | `V041-S40` | `CompatibilityView` | 接纳 |
| `V041` | `V041-M08` | `ProfileSelection` | 拒绝，须含 `UnknownSourceProfile` |
| `V041` | `V041-M15` | `Projection` | 接纳 |

## 用例覆盖和结果的适用范围 · C19.6, C19.7

### S023

通过所属套件和原始记录确定用例身份。核对源文件的准确字节，每条原始记录只计一次。局部编号相同或套件规模相等都不能确定记录身份。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-M01` | `OriginInventory` | 拒绝，须含 `MissingOrigin` |
| `V041` | `V041-M02` | `OriginInventory` | 拒绝，须含 `DuplicateOrigin` |
| `V041` | `V041-M06` | `EmbeddedSources` | 接纳 |
| `V041` | `V041-M07` | `EmbeddedSources` | 拒绝，须含 `DesignBytesMismatch` |

### S024

每项结果保留对应版本、测量范围和证据。采纳设计、早期评审和历史测量均不能证明新一轮的运行结果。验收既要求按规定拒绝反例，也要求实际接纳正例。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `V041` | `V041-M03` | `Attribution` | 拒绝，须含 `ReviewScope` |
| `V041` | `V041-M04` | `Attribution` | 拒绝，须含 `HistoricalStatus` |
| `V041` | `V041-M05` | `Attribution` | 拒绝，须含 `MeasurementScope` |
| `V041` | `V041-M09` | `Adoption` | 接纳 |
| `V041` | `V041-M24` | `Acceptance` | 拒绝，须含 `PositiveRequired` |

## 声明规格

### S025

只有显式规格才能建立蓝图。规格关键字只在相应上下文中生效。良构的要求可能无法证明。声明该要求不会引入可调用值或公理。即使契约为空，过程规格也需要结果类型和显式效果。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P01`, `BS-P02`, `BS-P16`, `BS-P24`, `BD01`, `BD04` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N01` | `elaborate` | 拒绝，须含 `UnknownDeclarationForm` |
| `AUTHOR-4-r1` | `BS-N03`, `BS-N15`, `BS-N16`, `BS-N17` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-4-r1` | `BS-N04` | `elaborate` | 拒绝，须含 `ExplicitEffectRequired` |
| `AUTHOR-4-r1` | `BS-N11`, `BS-N12` | `elaborate` | 拒绝，须含 `BlueprintNotCallable` |
| `AUTHOR-4-r1` | `BS-N13` | `elaborate` | 拒绝，须含 `UnknownImplementation` |
| `AUTHOR-4-r1` | `BS-N36` | `elaborate` | 拒绝，须含 `BlueprintValidated` |
| `AUTHOR-4-r1` | `AX16` | `BuildSelectionRequest` | 拒绝，须含 `MissingMemberImplementation` |

### S026

规格的每个输入须有显式类型。保留宇宙参数、约束的声明位置、绑定项属性和字典选择。语法上须明确界定块状类型。检查子句时不能特化刚性宇宙或推断出额外计算输入。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P03`, `BS-P04`, `BS-P05`, `BS-P15` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N02`, `BD02` | `elaborate` | 拒绝，须含 `ExplicitParameterTypeRequired` |
| `AUTHOR-4-r1` | `BS-N05` | `elaborate` | 拒绝，须含 `ConstraintScope` |
| `AUTHOR-4-r1` | `BS-N06`, `BS-N07`, `BD03` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BS-N19` | `parse` | 拒绝，须含 `ParseError` |

### S027

每个前置条件保留独立的证明位置，重复的匿名条件也不例外。具名证明可用于后续子句。匿名证明不引入用户标识符。重命名或扩展上下文时保留假设之间的引用。指定的策略只供将来调用时尝试。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P06`, `BS-P07`, `BS-P08`, `BS-P09`, `BS-P10` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N08`, `BS-N09`, `BS-N10`, `BS-N39`, `BW-N07`, `BD06`, `AX10` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BW-N19` | `elaborate` | 拒绝，须含 `ElaborationFailed` |
| `AUTHOR-4-r1` | `BD07` | `BlueprintInstantiated` | 接纳 |

### S028

区分把效果描述作为数据返回与声明过程。即使最终类型相同，也要保留声明的异常协议。过程后置条件作用于包含错误的完整结果。嵌套结果须保留各层。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P11`, `BS-P12`, `BS-P13`, `BS-P14` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N18` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BW-P11` | `TargetInstantiated` | 接纳 |
| `AUTHOR-4-r1` | `BW-N10`, `BW-N11` | `CallInterface` | 拒绝，须含 `CallInterface` |

### S029

已有声明的引用须固定。拒绝重复导出名、主体遮蔽输入和目标标签重名。相同目标仍各占一个位置。满足性子句置于其他契约之后，其绑定名在同级子句中不可见。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P17`, `BS-P25` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N14` | `elaborate` | 拒绝，须含 `DuplicateDeclaration` |
| `AUTHOR-4-r1` | `BS-N20`, `BS-N33` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-4-r1` | `BS-N31` | `elaborate` | 拒绝，须含 `NameShadowing` |
| `AUTHOR-4-r1` | `BS-N32` | `elaborate` | 拒绝，须含 `DuplicateGoalLabel` |
| `AUTHOR-4-r1` | `BS-N37` | `elaborate` | 拒绝，须含 `GoalFormation` |
| `AUTHOR-4-r1` | `BD08` | `TargetInstantiated` | 接纳 |

## 主体与见证

### S030

显式声明主张的主体，使用其完整接口。每次应用仍需相应定义域证明。普通后置条件不继承该主体。目标引用的运行、映像或轨迹必须有绑定。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P18`, `BD05` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N21` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-4-r1` | `BS-N22`, `BS-N23`, `BS-N38`, `BD20` | `elaborate` | 拒绝，须含 `GoalFormation` |
| `AUTHOR-4-r1` | `BD09`, `AX03` | `TargetInstantiated` | 拒绝，须含 `ForbiddenCapture` |

### S031

主张可要求证明命题或提供某类型的数据。布尔测试须显式转换为命题。见证须具有实例化后的目标类型，包括所需的计算字段。后置条件证明命令只用于后置条件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P19`, `BS-P22` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N24`, `BD10` | `elaborate` | 拒绝，须含 `ExpectedSort` |
| `AUTHOR-4-r1` | `BS-N34`, `BD32` | `elaborate` | 拒绝，须含 `ProveRequiresPost` |
| `AUTHOR-4-r1` | `BD11`, `AX08` | `EvidenceChecked` | 接纳 |
| `AUTHOR-4-r1` | `BD31` | `DeliveryClosed` | 接纳 |

### S032

后期输入须有名称和类型，按顺序绑定。每个定义域可依赖此列表中的前序输入，但不能依赖某次调用的值、类型或证明参数。模型若随输入变化，须显式传入闭合的类型族。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P20`, `BS-P21` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BS-N25`, `BS-N26`, `BS-N27`, `BD15` | `elaborate` | 拒绝，须含 `given_captures_call_slot` |
| `AUTHOR-4-r1` | `BS-N28`, `BD14` | `elaborate` | 拒绝，须含 `GivenScope` |
| `AUTHOR-4-r1` | `BS-N29`, `BS-N30` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-4-r1` | `BD13`, `BD16`, `AX09` | `DeliveryClosed` | 接纳 |

### S033

每个所需值按其确切角色提供一次。搜索或隐式量词均不能补足缺失的后期实参。拒绝再次绑定、循环论证和仅凭类型相同的替换。证明预算不能改变已固定的值。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-N35`, `BD17`, `AX17` | `TargetInstantiated` | 拒绝，须含 `NeedsInput` |
| `AUTHOR-4-r1` | `BS-N40` | `TargetView` | 拒绝，须含 `TargetViewMismatch` |
| `AUTHOR-4-r1` | `BD18` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `AUTHOR-4-r1` | `BD19`, `AX02` | `EvidenceClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-4-r1` | `BD40`, `AX11` | `TargetInstantiated` | 拒绝，须含 `GivenAlreadyBound` |

### S034

检查经投影、别名和字典形成的间接依赖。为目标生成的证据不能回流到决定该目标的计算中。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD12`, `AX01` | `EvidenceNoninterference` | 拒绝，须含 `EvidenceBackflow` |

## 实现与兼容性

### S035

规格描述待满足的要求。调用时须指定具体定义或实现。共用同一规格的各实现也各有自己的核心项和实例化目标。规格已经形成时仍可有待完成的证明。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BS-P23` | `BlueprintValidated` | 接纳 |
| `AUTHOR-4-r1` | `BW-P01` | `DeliveryClosed` | 接纳 |
| `AUTHOR-4-r1` | `BW-P02`, `BW-P12` | `TargetInstantiated` | 接纳 |
| `AUTHOR-4-r1` | `BW-P03` | `BuildSelectionRequest` | 接纳 |
| `AUTHOR-4-r1` | `BW-N01` | `elaborate` | 拒绝，须含 `BlueprintNotCallable` |
| `AUTHOR-4-r1` | `BD33` | `BlueprintInstantiated` | 接纳 |

### S036

消解歧义前须验证每个候选的映射。有多个选择时须显式选择并固定请求。改变证明策略或证明失败均不能替换选定的程序。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P04`, `BW-P09` | `RealizesBindings` | 接纳 |
| `AUTHOR-4-r1` | `BW-N03` | `BuildSelectionRequest` | 拒绝，须含 `AmbiguousMemberImplementation` |
| `AUTHOR-4-r1` | `BW-N04` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-4-r1` | `BW-N05` | `BuildSelectionRequest` | 拒绝，须含 `InvalidMemberMapping` |

### S037

后置条件针对实际实现检查，转发包装函数也在其内。包装函数有自己的核心项。使用被调函数的证明须检查二者间的联系。保留全部待证的后置条件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P05` | `TargetInstantiated` | 接纳 |
| `AUTHOR-4-r1` | `BW-N02` | `EvidenceChecked` | 拒绝，须含 `EvidenceMismatch` |
| `AUTHOR-4-r1` | `BW-N09`, `AX14` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `AUTHOR-4-r1` | `BW-N16` | `DeliveryClosed` | 拒绝，须含 `Pending` |

### S038

新增的前置条件占用独立的证据槽。保留函数体所需的证据。更改标签须通过受检映射，保持原槽位、上下文和绑定，不能捕获无关名称。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P06` | `CallInterface` | 接纳 |
| `AUTHOR-4-r1` | `BW-P07` | `SlotMap` | 接纳 |
| `AUTHOR-4-r1` | `BW-N06` | `elaborate` | 拒绝，须含 `MissingDomainEvidence` |
| `AUTHOR-4-r1` | `BW-N08` | `SlotMap` | 拒绝，须含 `SlotMap` |
| `AUTHOR-4-r1` | `BW-N15` | `elaborate` | 拒绝，须含 `ElaborationFailed` |
| `AUTHOR-4-r1` | `AX06` | `TargetInstantiated` | 拒绝，须含 `TargetInstantiated` |

### S039

分别跟踪源文对应关系与规范结构。空白变化可以保留规范结构。复用结果前须核对确切对象、证据字节和配置。可变名称不能提供这些保证。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-P08` | `RealizesBindings` | 接纳 |
| `AUTHOR-4-r1` | `BW-P10` | `EvidenceChecked` | 接纳 |
| `AUTHOR-4-r1` | `BW-N12` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `AUTHOR-4-r1` | `BW-N13` | `Configuration` | 拒绝，须含 `ConfigurationMismatch` |
| `AUTHOR-4-r1` | `BW-N14` | `EvidenceChecked` | 拒绝，须含 `EvidenceMismatch` |
| `AUTHOR-4-r1` | `BD39` | `SourceCorresponding` | 拒绝，须含 `SourceCorresponding` |
| `AUTHOR-4-r1` | `AX07` | `SourceCorresponding` | 接纳 |

### S040

按声明的源语言版本和字段顺序解释。布局变化须重新检查。使用方可通过保持原有解释的受检兼容视图使用完整的旧版对象。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BW-N17` | `LayoutBinding` | 拒绝，须含 `LayoutBinding` |
| `AUTHOR-4-r1` | `BW-N18` | `elaborate` | 拒绝，须含 `UnknownDeclarationForm` |
| `AUTHOR-4-r1` | `AX13` | `CompatibilityView` | 接纳 |

## 执行主张与规格包

### S041

区分源码安全性、与旧映像的关系以及选定映像的执行保证。执行目标须绑定起始条件、全部运行及其结果。清理主张须覆盖每条实际返回轨迹。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD21`, `BD23` | `TargetView` | 接纳 |
| `AUTHOR-4-r1` | `BD22`, `BD26`, `BD28`, `AX04` | `TargetView` | 拒绝，须含 `TargetViewMismatch` |
| `AUTHOR-4-r1` | `BD24` | `EvidenceChecked` | 接纳 |

### S042

请求的入口须绑定选定的实现、源码和编译链。给出部分结果时须保留原有起始域、观察方式和全部必需的执行主张。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD25`, `BD27`, `BD29`, `AX05` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `AUTHOR-4-r1` | `BD30` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |

### S043

按顺序列出有限包选定的成员，逐一验证，保留各自对共享静态常量的依赖。此接口不支持一般的公共参数化，也不允许捕获运行时句柄或权限。除各成员的要求外，还须检查联合要求。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `BD34`, `BD36` | `SpecPackage` | 接纳 |
| `AUTHOR-4-r1` | `BD35` | `SpecPackage` | 拒绝，须含 `InvalidMemberMapping` |
| `AUTHOR-4-r1` | `BD37` | `SpecPackage` | 拒绝，须含 `ForbiddenCapture` |
| `AUTHOR-4-r1` | `BD38`, `AX12` | `SpecPackage` | 拒绝，须含 `UnsupportedCommonArgs` |
| `AUTHOR-4-r1` | `AX18` | `DeliveryClosed` | 拒绝，须含 `Pending` |

### S044

报告编写成本时须计入完整任务。仅凭使用处变短，无法推断整个任务节省了成本。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-4-r1` | `AX15` | `Attribution` | 拒绝，须含 `MeasurementScope` |

## 过程规格与义务

### S045

错误出口须记录失败后的实际状态，保留未受影响的资源，并计入该路径上已经消耗的权限。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P07` | `DeliveryClosed` | 接纳 |
| `AUTHOR-3-r1` | `PB-N10` | `TargetView` | 拒绝，须含 `TargetViewMismatch` |

### S046

执行主张须覆盖所要求的模型和停止行为。检查实际核心项、映像和权限。源码结果须列明继承的要求，包括仍缺证据的要求。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P08` | `TargetView` | 接纳 |
| `AUTHOR-3-r1` | `PB-P09` | `SourceChecked` | 接纳 |
| `AUTHOR-3-r1` | `PB-N05`, `PB-N08` | `RealizesBindings` | 拒绝，须含 `RealizesBindings` |
| `AUTHOR-3-r1` | `PB-N06`, `PB-N07` | `TargetView` | 拒绝，须含 `TargetViewMismatch` |
| `AUTHOR-3-r1` | `PB-N18` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |

### S047

保留声明的模式和效果签名。纯函数可以返回效果值。过程有自己的绑定运算、宇宙约束和错误协议。两种模式都须检查 `?` 的协议，保留结果各层的嵌套结构。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N11` | `EvidenceChecked` | 拒绝，须含 `ProofRejected` |
| `AUTHOR-3-r1` | `PB-P03` | `ReturnMode` | 接纳 |
| `AUTHOR-3-r1` | `PB-P04`, `PB-P05` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `PB-N01`, `AX02` | `elaborate` | 拒绝，须含 `BlueprintCategoryMismatch` |
| `AUTHOR-3-r1` | `PB-N12` | `elaborate` | 拒绝，须含 `EffectSignatureRequired` |
| `AUTHOR-3-r1` | `PB-N13` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-3-r1` | `AX03` | `DeliveryClosed` | 接纳 |

### S048

过程可通过无穷多个总步骤发散。描述须有限，单步须为总函数。分别检查安全性、返回时的性质、进展与响应。仅凭循环排名不能证明响应。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N15` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-3-r1` | `PB-P10`, `PB-P11` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `PB-N14` | `elaborate` | 拒绝，须含 `ElaborationFailed` |

### S049

只在选定的宇宙层级上实例化声明的槽位。保持外部常量不变，为每份实际函数体生成新的控制流和目标。共用规格的两个实现仍须分别标识。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N17` | `EvidenceChecked` | 拒绝，须含 `ProofRejected` |
| `AUTHOR-3-r1` | `PB-P01` | `DeliveryClosed` | 接纳 |
| `AUTHOR-3-r1` | `PB-P06` | `SourceCorresponding` | 接纳 |
| `AUTHOR-3-r1` | `PB-N09`, `AX10` | `SourceCorresponding` | 拒绝，须含 `RealizesBindings` |

### S050

调用或传递函数时均须保留条款顺序和匿名前置条件。依赖消去时，即使已知进入成功分支，仍须运输带实际索引的值。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-P02` | `DeliveryClosed` | 接纳 |
| `AUTHOR-3-r1` | `PB-P12` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `PB-N16` | `elaborate` | 拒绝，须含 `DependentMatchTransport` |

### S051

使用已声明且接口完整的规格。简短实现头不能从函数体推断缺失条款，不能将值当作规格，也不能覆盖既定接口。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PB-N02`, `PB-N03` | `elaborate` | 拒绝，须含 `UnknownBlueprint` |
| `AUTHOR-3-r1` | `PB-N04` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-3-r1` | `PK25` | `elaborate` | 拒绝，须含 `BlueprintHeaderOverride` |

## 记录简写与构造子名称

### S052

有类型的记录可用单个具名字段简写同名的值表达式。须在作用域中解析值，保留初始化项顺序，并检查字段齐全且唯一。完整展开的写法有自己的源文对应关系。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `RF01`, `RF02` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `RF03` | `elaborate` | 拒绝，须含 `UnknownIdentifier` |
| `AUTHOR-3-r1` | `RF04` | `elaborate` | 拒绝，须含 `DuplicateField` |
| `AUTHOR-3-r1` | `RF05` | `elaborate` | 拒绝，须含 `MissingField` |
| `AUTHOR-3-r1` | `RF06` | `elaborate` | 拒绝，须含 `record_needs_type` |
| `AUTHOR-3-r1` | `RF13` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-3-r1` | `RF14` | `SourceCorresponding` | 接纳 |

### S053

简写与显式初始化项使用同一求值方案。读取当前可变版本和实际前序字段。重新检查依赖证据、字典选择、阶段和捕获权限。含效果的初始化项须有受支持的求值方案。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `RF07`, `RF08`, `RF10`, `AX09` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `RF09` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-3-r1` | `RF11` | `elaborate` | 拒绝，须含 `StageMismatch` |
| `AUTHOR-3-r1` | `RF12` | `elaborate` | 拒绝，须含 `MutableCapture` |
| `AUTHOR-3-r1` | `AX07` | `elaborate` | 拒绝，须含 `RecordEvaluationPlanRequired` |

### S054

在表达式中使用完整的构造子路径。即使已知预期类型、只做部分应用或转换尚无结论，也不能据此使用相对构造子名。模式语法和方法后缀保留各自的规则。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `EC01`, `EC02`, `EC04`, `EC05` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-3-r1` | `EC03` | `kernel` | 接纳 |
| `AUTHOR-3-r1` | `AX12` | `elaborate` | 拒绝，须含 `ConversionUnknown` |

## 比较编写成本

### S055

比较相同任务并列明预算。计入首次编写规格及移到正文之外的全部工作。区分冷启动和复用。目标数、测试数、测量计划及文档检查均不能证明实际节省的成本。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `ME01`, `ME05` | `MeasurementScope` | 接纳 |
| `AUTHOR-3-r1` | `ME02` | `MeasurementScope` | 拒绝，须含 `InvalidMetric` |
| `AUTHOR-3-r1` | `ME03` | `Comparison` | 拒绝，须含 `NotComparable` |
| `AUTHOR-3-r1` | `ME04` | `Comparison` | 接纳 |
| `AUTHOR-3-r1` | `AX11` | `MeasurementScope` | 拒绝，须含 `Unmeasured` |

## 包身份与交付

### S056

描述符须非空，各成员标识符互异。按成员在确切包中的角色绑定，保留绑定项和宇宙映射。别名须保持此身份。一份实现若承担两个角色，须分别检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK04`, `PK10`, `PK12` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK14` | `MemberBinding` | 拒绝，须含 `NeedsInputMemberBinding` |
| `AUTHOR-3-r1` | `PK15` | `MemberBinding` | 拒绝，须含 `MemberBindingMismatch` |
| `AUTHOR-3-r1` | `PK16`, `PK18` | `PackageIdentity` | 拒绝，须含 `PackageIdentityMismatch` |
| `AUTHOR-3-r1` | `PK17` | `Descriptor` | 拒绝，须含 `DuplicateMemberId` |

### S057

子集交付须指明覆盖哪些成员。完整包要求覆盖所有成员、各成员的必需证明和全部联合主张。即使所有源码定义都通过检查，仍须保留协议与执行要求。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK05` | `DeliverMembers` | 接纳 |
| `AUTHOR-3-r1` | `PK06` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK13` | `Selection` | 拒绝，须含 `MissingMemberImplementation` |
| `AUTHOR-3-r1` | `PK27`, `PK33`, `PK22`, `PK32`, `AX05` | `DeliveryClosed` | 拒绝，须含 `Pending` |

### S058

在检查选定函数体前显式选择竞争候选。枚举顺序、其他候选无效、证明的完成时间或结果均不能替代这一选择。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK07` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK08`, `AX04` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-3-r1` | `PK26`, `PK31` | `Selection` | 拒绝，须含 `AmbiguousMemberImplementation` |

### S059

各函数或过程须遵守其声明规则。既有辅助函数和依赖仍是普通定义。不能调用尚未实现的成员，也不能假定该成员已成立来消除依赖环。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK11`, `PK01` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK20` | `elaborate` | 拒绝，须含 `BlueprintNotCallable` |
| `AUTHOR-3-r1` | `PK21` | `DeliveryClosed` | 拒绝，须含 `Pending` |

### S060

各成员函数体检查前须固定共享静态输入。不能从实现、导入或失败的计算推断这些输入。保留每个成员的实际布局和实例。运行时权限和执行上下文须另行绑定。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK19` | `StaticBinding` | 拒绝，须含 `UnsupportedOpenPackageDependency` |
| `AUTHOR-3-r1` | `PK24` | `StaticBinding` | 拒绝，须含 `StageMismatch` |
| `AUTHOR-3-r1` | `PK30` | `StaticBinding` | 拒绝，须含 `StageBudgetExhausted` |
| `AUTHOR-3-r1` | `PK02`, `PK03`, `PK23`, `AX06` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK28` | `Binding` | 拒绝，须含 `NeedsInput` |
| `AUTHOR-3-r1` | `AX08` | `LayoutBinding` | 拒绝，须含 `LayoutBinding` |

### S061

包可通过受支持的视图使用早期规格。每次使用须保留原有版本及含义。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-3-r1` | `PK09`, `AX01` | `PackageComplete` | 接纳 |
| `AUTHOR-3-r1` | `PK29` | `Compatibility` | 拒绝，须含 `UnsupportedBlueprintCompatibility` |

## 实例化函数规格

### S062

规格须通过验证，并有完整的阶段、宇宙参数、约束和条款。受检模式视图须显式提供这些信息。发布规格既不引入可调用函数，也不引入定理。纯函数的结果可以是效果描述。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P01`, `IB-P02`, `IB-P07`, `IB-P09` | `DeliveryClosed` | 接纳 |
| `AUTHOR-2-r1` | `IB-N01`, `IB-N02` | `elaborate` | 拒绝，须含 `InterfaceBlueprintRequired` |
| `AUTHOR-2-r1` | `IB-N03` | `BlueprintValidated` | 拒绝，须含 `IncompleteBlueprint` |
| `AUTHOR-2-r1` | `IB-N04` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-2-r1` | `IB-N05` | `elaborate` | 拒绝，须含 `UnsupportedProcedureBlueprint` |
| `AUTHOR-2-r1` | `IB-N11` | `Import` | 拒绝，须含 `ForbiddenEnvironmentExtension` |
| `AUTHOR-2-r1` | `IB-N12` | `BlueprintValidated` | 拒绝，须含 `UnvalidatedBlueprint` |
| `AUTHOR-2-r1` | `IB-N16` | `BlueprintValidated` | 拒绝，须含 `UnsupportedSchemaView` |
| `AUTHOR-2-r1` | `IB-N17` | `BlueprintValidated` | 拒绝，须含 `BlueprintFormationPending` |

### S063

重复的前置条件各有独立槽位。每个谓词只能看到作用域内可用的前序条款。输入接口须独立于未来实现。即使前置条件不可满足或后置条件尚未证明，形成规格时仍须检查谓词类型。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P03`, `IB-P05` | `BlueprintInstantiated` | 接纳 |
| `AUTHOR-2-r1` | `IB-P04`, `IB-P10` | `DeliveryClosed` | 接纳 |
| `AUTHOR-2-r1` | `IB-N09` | `BlueprintValidated` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `IB-N19` | `BlueprintValidated` | 拒绝，须含 `SubjectDependentCallInterface` |

### S064

创建新的局部绑定。只在声明的实例和位置代入实际主体。保留形成时已解析的常量，包括谓词中提到的旧函数。针对新定义重新检查后置条件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P06`, `IB-P08` | `BlueprintInstantiated` | 接纳 |
| `AUTHOR-2-r1` | `IB-P11` | `DeliveryClosed` | 接纳 |
| `AUTHOR-2-r1` | `IB-N07` | `BlueprintValidated` | 拒绝，须含 `InvalidSubjectSubstitution` |
| `AUTHOR-2-r1` | `IB-N08` | `TargetInstantiated` | 拒绝，须含 `PostTargetMismatch` |
| `AUTHOR-2-r1` | `IB-N10` | `Instantiation` | 拒绝，须含 `InvalidInstantiationMap` |
| `AUTHOR-2-r1` | `IB-N20` | `BlueprintValidated` | 拒绝，须含 `UnsupportedSubjectUniverseUse` |

### S065

须唯一解析规格，继承其名称与完整声明头，不得遮蔽。对实际定义检查结构递归。单声明入口不支持互递归组。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `IB-P12` | `BlueprintInstantiated` | 接纳 |
| `AUTHOR-2-r1` | `IB-N06` | `BlueprintInstantiated` | 拒绝，须含 `UnsupportedMutualBlueprintGroup` |
| `AUTHOR-2-r1` | `IB-N13` | `elaborate` | 拒绝，须含 `NameShadowing` |
| `AUTHOR-2-r1` | `IB-N14` | `elaborate` | 拒绝，须含 `BlueprintHeaderOverride` |
| `AUTHOR-2-r1` | `IB-N15` | `BlueprintValidated` | 拒绝，须含 `BlueprintIdentityMismatch` |
| `AUTHOR-2-r1` | `IB-N18` | `Import` | 拒绝，须含 `AmbiguousBlueprintRef` |

## 在表达式中接入效果

### S066

带括号的 `(<- e)` 消耗已知操作数接口最外面的一层效果。内层接入单独计入。传播是独立运算，语法须符合选定的版本。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE01`, `EE05`, `EE06` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `EE02`, `EE03` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-2-r1` | `EE04` | `parse` | 拒绝，须含 `UnknownAdmission` |
| `AUTHOR-2-r1` | `EE20` | `elaborate` | 拒绝，须含 `ExpectedEff` |
| `AUTHOR-2-r1` | `EE34` | `elaborate` | 拒绝，须含 `OperandInterfaceRequired` |

### S067

先于实参求值并保存完整的被调项。保持中间实例化和各计算实参的书写顺序，包括 `using` 中的实参。后续表达式读取更新后的可变状态。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE07`, `EE08`, `EE09`, `EE10`, `NX10` | `kernel` | 接纳 |

### S068

效果保留在实际选择的分支或短路路径。匹配判别项求值一次，循环每次判断都求值守卫。简单下标赋值先求右侧，再求动态下标。读取时先保存容器。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE11`, `EE12`, `EE13`, `EE14`, `EE15`, `EE16`, `EE42` | `kernel` | 接纳 |

### S069

继续计算前先处理操作数中的控制转移。生成的续体须保留源码的返回和循环目标。错误或缺值在最近的兼容边界传播，并携带实际状态和剩余资源。须遵守 `?` 和 `<-` 的先后顺序。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE17`, `EE18`, `EE19`, `EE21`, `EE24`, `EE41` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `EE35` | `ObligationRetained` | 接纳 |
| `AUTHOR-2-r1` | `EE39` | `elaborate` | 拒绝，须含 `ReturnProtocolMismatch` |

### S070

直接接入须处于过程表达式上下文。纯函数、用户匿名函数、类型和规格均不能继承此权限。构造独立过程描述时建立新的控制边界。闭包可按捕获规则使用不可变快照。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE22`, `EE23`, `EE27`, `NX05` | `elaborate` | 拒绝，须含 `EffectAdmissionOutsideProc` |
| `AUTHOR-2-r1` | `EE25` | `elaborate` | 拒绝，须含 `MutableCapture` |
| `AUTHOR-2-r1` | `EE26`, `EE29` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `EE28` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `NX11` | `elaborate` | 拒绝，须含 `NoEnclosingLoop` |
| `AUTHOR-2-r1` | `NX12` | `BothVariants` | 接纳 |

### S071

按全部源码分支固定效果要求，包括不可达分支。上下文须受支持，状态的宇宙层级须合适，效果路径须无歧义。提升纯计算仍可保留发散。前置条件保留为义务。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE30`, `EE32` | `elaborate` | 拒绝，须含 `EffectSignatureRequired` |
| `AUTHOR-2-r1` | `EE31` | `elaborate` | 拒绝，须含 `ConversionUnknown` |
| `AUTHOR-2-r1` | `EE33` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `EE37` | `elaborate` | 拒绝，须含 `StateUniverseExceeded` |
| `AUTHOR-2-r1` | `EE38` | `elaborate` | 拒绝，须含 `UnsupportedEffectContext` |
| `AUTHOR-2-r1` | `EE40` | `ObligationRetained` | 接纳 |

### S072

结果索引可保留已固定的输入，不能依赖局部响应、临时索引或稍后才引入的证据。局部依赖使用须在所在续体内提供所需联系。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `EE36`, `NX13` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-2-r1` | `PR16`, `PR21` | `elaborate` | 拒绝，须含 `EscapingProcResult` |
| `AUTHOR-2-r1` | `PR17`, `NX14` | `kernel` | 接纳 |

## 恢复过程结果类型

### S073

按实际输入绑定和源码出口确定同一成功类型与共同效果签名。计入提前返回和可到达的尾值。返回后的闭括号不增加单位类型结果。只有失败不能给出成功类型。不得借证明或优化删减分支。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR01`, `PR02`, `PR07` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `PR03` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-2-r1` | `PR04`, `PR05` | `elaborate` | 拒绝，须含 `ProcResultTypeRequired` |
| `AUTHOR-2-r1` | `PR22` | `SourcePorts` | 接纳 |

### S074

有不可达尾部时须显式给出结果，即使控制转移发生在绑定或操作数内部。按实际引用识别递归依赖，在推断函数体前须有相应接口。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR06`, `PR23`, `PR24` | `elaborate` | 拒绝，须含 `ExplicitResultForDeadTail` |
| `AUTHOR-2-r1` | `PR08` | `elaborate` | 拒绝，须含 `RecursiveInterfaceRequired` |

### S075

使用 `?` 前须确定返回协议。声明 `throws` 须给出错误类型，可在成功类型尚未确定时固定协议。区分嵌套效果、普通结果载荷和内层返回边界。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR09` | `parse` | 拒绝，须含 `ParseError` |
| `AUTHOR-2-r1` | `PR10`, `NX06` | `elaborate` | 拒绝，须含 `ReturnProtocolRequired` |
| `AUTHOR-2-r1` | `PR11`, `PR12`, `PR13`, `PR14`, `PR15` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `NX07` | `ObligationRetained` | 接纳 |

### S076

证明搜索前固定计算接口。后置条件不能收窄结果类型或其宇宙。保留所有未解决的调用前置条件。转换尚无结论时不能改选其他解释。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `PR18` | `ObligationRetained` | 接纳 |
| `AUTHOR-2-r1` | `PR19`, `NX09` | `elaborate` | 拒绝，须含 `PostInterfaceMismatch` |
| `AUTHOR-2-r1` | `PR20`, `NX15` | `elaborate` | 拒绝，须含 `ConversionUnknown` |
| `AUTHOR-2-r1` | `NX03` | `SameComputation` | 接纳 |

### S077

简短后置条件与完整形式有相同的主体和条款作用域。可抛错的过程绑定完整结果。过程返回条件在返回时适用，不蕴含活性性质。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `UP01`, `UP02`, `UP03`, `UP05` | `PostInterface` | 接纳 |
| `AUTHOR-2-r1` | `UP04` | `elaborate` | 拒绝，须含 `PostInterfaceMismatch` |
| `AUTHOR-2-r1` | `UP06` | `elaborate` | 拒绝，须含 `ClauseScopeViolation` |
| `AUTHOR-2-r1` | `UP07` | `parse` | 拒绝，须含 `ReturnPostRequiresProcedure` |
| `AUTHOR-2-r1` | `UP08` | `ReturnOnly` | 接纳 |

## 相对构造子模式

### S078

点号模式须在判别项或嵌套字段的已知类型族内解析。只使用受支持的别名转换。类型族须已知且其中须有所指构造子。无限定的裸名称仍是绑定项。仍可写完整模式。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `RC01`, `RC05`, `RC06`, `NX04` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `RC02` | `StableResolution` | 接纳 |
| `AUTHOR-2-r1` | `RC03`, `NX08` | `elaborate` | 拒绝，须含 `FamilyRequired` |
| `AUTHOR-2-r1` | `RC04` | `elaborate` | 拒绝，须含 `UnknownConstructorInFamily` |
| `AUTHOR-2-r1` | `RC07` | `elaborate` | 拒绝，须含 `NestedFamilyRequired` |
| `AUTHOR-2-r1` | `RC10`, `RC12` | `BothVariants` | 接纳 |

### S079

按构造子顺序解包实际隐式字段，包括存储的字典。检查新绑定项是否遮蔽已有名称。依赖匹配仍须提供运输。分支证明不能决定普通结果类型。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `RC08`, `RC09`, `RC13` | `kernel` | 接纳 |
| `AUTHOR-2-r1` | `RC11`, `RC14` | `elaborate` | 拒绝，须含 `DependentMatchTransport` |
| `AUTHOR-2-r1` | `RC15` | `elaborate` | 拒绝，须含 `NameShadowing` |

### S080

按声明的语言版本检查，不换用其他版本重试。简写保留对核心项、后置条件和实际入口的全部交付要求。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-2-r1` | `NX01`, `NX02` | `Profile` | 接纳 |
| `AUTHOR-2-r1` | `NX16` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |

## 函数推断与契约

### S081

以合一推断普通函数类型，各分支须有共同类型，拒绝无穷类型。在函数边界按确定规则泛化符合条件的变量。保留自由参数和单态局部绑定。区分数据宇宙与证明域。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF01`, `IF02`, `IF21`, `IF22`, `IF23`, `IF24` | `CallInterface` | 接纳 |
| `AUTHOR-1-r2` | `IF03`, `IF14` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `IF04` | `elaborate` | 拒绝，须含 `OccursCheck` |
| `AUTHOR-1-r2` | `IF15` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-1-r2` | `IF25` | `DataUniverse` | 接纳 |

### S082

推断范围之外的高阶多态或依赖接口、递归使用以及修饰符要求注明类型的参数，都须显式提供信息。计算实参和字典的解析不能依赖证明身份或独立后置条件。高阶使用时仍须保持阶段。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF05`, `IF08` | `elaborate` | 拒绝，须含 `TypeOrInstanceRequired` |
| `AUTHOR-1-r2` | `IF06`, `IF07`, `IF11`, `IF12`, `IF13`, `IF26` | `elaborate` | 拒绝，须含 `NeedsInput` |
| `AUTHOR-1-r2` | `IF16` | `elaborate` | 拒绝，须含 `RecursiveInterfaceRequired` |
| `AUTHOR-1-r2` | `IF17` | `elaborate` | 拒绝，须含 `CallInterfaceMismatch` |
| `AUTHOR-1-r2` | `IF18` | `elaborate` | 拒绝，须含 `UnknownType` |
| `AUTHOR-1-r2` | `IF19` | `elaborate` | 拒绝，须含 `ExplicitParameterTypeRequired` |
| `AUTHOR-1-r2` | `IF20` | `elaborate` | 拒绝，须含 `ProofDependentResult` |

### S083

已知数据结果不能补足定义域证据。相应证据通过检查前须保留该义务。内联后置条件须适用于整个推断接口，包括其宇宙参数。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `IF09` | `elaborate` | 拒绝，须含 `RequiredEvidence` |
| `AUTHOR-1-r2` | `IF10`, `IF29` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `IF27` | `BothVariants` | 接纳 |
| `AUTHOR-1-r2` | `IF28` | `elaborate` | 拒绝，须含 `PostInterfaceMismatch` |

### S084

为每条条款分配独立槽位，保留位置与前缀作用域。匿名证据可用，但不生成用户名称。具名假设包含传递依赖。条款不能假设自身或后续条款。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT01`, `CT03`, `CT09` | `PostReplay` | 接纳 |
| `AUTHOR-1-r2` | `CT02`, `CT25`, `CT28` | `BothVariants` | 接纳 |
| `AUTHOR-1-r2` | `CT04`, `CT05` | `elaborate` | 拒绝，须含 `InvalidAssumptionReference` |
| `AUTHOR-1-r2` | `CT17` | `PostTarget` | 拒绝，须含 `PostTargetMismatch` |
| `AUTHOR-1-r2` | `CT24` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `CT26` | `elaborate` | 拒绝，须含 `NeedsInput` |
| `AUTHOR-1-r2` | `CT27` | `Adapter` | 接纳 |

### S085

函数体检查通过时后置条件仍可待证。不能循环证明、换用其他计算或削弱规定的定义域。显式空域不能确立可用输入。执行与终止须有独立证据。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT06` | `Proof` | 拒绝，须含 `ProofRejected` |
| `AUTHOR-1-r2` | `CT07` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-1-r2` | `CT08` | `PostReplay` | 接纳 |
| `AUTHOR-1-r2` | `CT16` | `ReturnOnly` | 接纳 |
| `AUTHOR-1-r2` | `CT18` | `ExecutionBridge` | 拒绝，须含 `TargetViewMismatch` |
| `AUTHOR-1-r2` | `CT19` | `BothVariants` | 接纳 |
| `AUTHOR-1-r2` | `CT20` | `elaborate` | 拒绝，须含 `NeedsInput` |

### S086

打包函数及其契约时，检查针对该函数的后置条件证明，保留完整的阶段接口。只有指定投影为此类记录提供调用操作。被调项只求值一次。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT10` | `ContractedFn` | 接纳 |
| `AUTHOR-1-r2` | `CT11` | `elaborate` | 拒绝，须含 `MissingHasPost` |
| `AUTHOR-1-r2` | `CT12` | `elaborate` | 拒绝，须含 `CallInterfaceMismatch` |
| `AUTHOR-1-r2` | `CT21` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `CT22` | `elaborate` | 拒绝，须含 `NotCallable` |
| `AUTHOR-1-r2` | `CT23` | `Snapshot` | 接纳 |

### S087

在可判定域内派生受检判定，各种结果均须有证据。单向验证器失败既不能证明否定，也不能授权隐式切换到动态检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `CT13` | `Decider` | 接纳 |
| `AUTHOR-1-r2` | `CT14` | `Decider` | 拒绝，须含 `ElaborationFailed` |
| `AUTHOR-1-r2` | `CT15` | `elaborate` | 拒绝，须含 `NeedsInput` |

## 过程接口与路由

### S088

按实际绑定的动作确定过程签名。构造或返回效果描述不一定执行该描述。保留每次调用的实际权限。不同效果签名须显式提升到共同签名。只有内部步骤的过程仍可能发散。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P01`, `E-P02`, `E-P03`, `E-P04`, `E-P05`, `E-P06`, `E-P10` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `E-N01`, `E-N02` | `elaborate` | 拒绝，须含 `EffectSignatureRequired` |
| `AUTHOR-1-r2` | `E-N03`, `E-N16` | `elaborate` | 拒绝，须含 `NeedsInput` |

### S089

正常载荷和错误即使同型也须区分。按声明的错误类型检查 `fail`，按整个结果检查后置条件。组合绑定先消耗效果，再消耗一层结果。传播须在对应的返回边界检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P07`, `E-P08`, `E-P09`, `E-P11`, `E-P12`, `E-P13`, `X04`, `X05` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `E-N04` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-1-r2` | `E-N05`, `E-N06` | `elaborate` | 拒绝，须含 `ReturnProtocolMismatch` |
| `AUTHOR-1-r2` | `E-N07` | `elaborate` | 拒绝，须含 `ErrorTypeMismatch` |
| `AUTHOR-1-r2` | `E-N12` | `elaborate` | 拒绝，须含 `FailOutsideThrows` |
| `AUTHOR-1-r2` | `E-N13` | `elaborate` | 拒绝，须含 `PostInterfaceMismatch` |
| `AUTHOR-1-r2` | `E-N14`, `E-N15` | `elaborate` | 拒绝，须含 `ExpectedEff` |

### S090

固定规范的纯提升。其他提升须给出选定路径、端口标签和证据。请求类型相同也不能合并端口。选定路径的证明失败时不能改选其他路径。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-P14`, `E-P15` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `E-N11` | `Routing` | 拒绝，须含 `ElaborationFailed` |
| `AUTHOR-1-r2` | `E-N17` | `elaborate` | 拒绝，须含 `ExplicitLiftRequired` |
| `AUTHOR-1-r2` | `E-N18` | `elaborate` | 拒绝，须含 `MissingDomainEvidence` |

### S091

按实际状态宇宙检查可表示性，保留编译期参数。错误后置条件使用操作留下的状态，包括已失去的权限。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `E-N08` | `MachineProfile` | 拒绝，须含 `StateUniverseExceeded` |
| `AUTHOR-1-r2` | `E-N09` | `elaborate` | 拒绝，须含 `StageContractMismatch` |
| `AUTHOR-1-r2` | `E-N10` | `ErrorPost` | 拒绝，须含 `ElaborationFailed` |

## 派生实例

### S092

显式或按固定策略选定一个受支持的生成器。检查声明的输入以及与既有实例的冲突。失败时保持算法不变。合法的数据声明无需等待未使用的实例，实例本身则须具备证据后才能使用。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `D-P01`, `D-P04` | `Derive` | 接纳 |
| `AUTHOR-1-r2` | `D-N02` | `Derive` | 拒绝，须含 `DeriveRecipeAmbiguous` |
| `AUTHOR-1-r2` | `D-N05` | `Derive` | 拒绝，须含 `AlgorithmMismatch` |
| `AUTHOR-1-r2` | `D-N06`, `D-N15` | `Derive` | 拒绝，须含 `OutsideProfile` |
| `AUTHOR-1-r2` | `D-N07` | `Derive` | 拒绝，须含 `InstanceConflict` |
| `AUTHOR-1-r2` | `D-N08` | `Derive` | 拒绝，须含 `StageMismatch` |
| `AUTHOR-1-r2` | `X06` | `CoreTyped` | 接纳 |

### S093

绑定确切格式、模式、布局、字段实例和算法。字段改变后须重新检查映射。显式映射可以保留编码顺序。新格式须有新身份。仅凭往返性质不能确立指定的编码或字段顺序。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `D-P02`, `D-P03`, `D-P05`, `D-P06` | `Derive` | 接纳 |
| `AUTHOR-1-r2` | `D-N01` | `Derive` | 拒绝，须含 `CodecFormatRequired` |
| `AUTHOR-1-r2` | `D-N03`, `D-N14` | `Derive` | 拒绝，须含 `LayoutBinding` |
| `AUTHOR-1-r2` | `D-N04`, `D-N13` | `Derive` | 拒绝，须含 `DeriveTargetMismatch` |
| `AUTHOR-1-r2` | `D-N09`, `D-N11`, `X09` | `Derive` | 拒绝，须含 `AlgorithmMismatch` |
| `AUTHOR-1-r2` | `D-N10` | `Derive` | 拒绝，须含 `SchemaMismatch` |
| `AUTHOR-1-r2` | `D-N12` | `Derive` | 拒绝，须含 `FieldInstanceMismatch` |

## 兼容性与转发

### S094

源语言版本和计算须独立于证明预算固定。公开证据标签须映射到确切槽位。整个交付过程须保留源文对应关系、实际入口和未解决目标。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `X01` | `Profile` | 接纳 |
| `AUTHOR-1-r2` | `X02` | `SlotMap` | 拒绝，须含 `SlotMapRequired` |
| `AUTHOR-1-r2` | `X03` | `Skeleton` | 接纳 |
| `AUTHOR-1-r2` | `X07` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |
| `AUTHOR-1-r2` | `X08` | `SourceCorresponding` | 拒绝，须含 `ImplementationCorresponding` |
| `AUTHOR-1-r2` | `X10` | `DeliveryClosed` | 拒绝，须含 `Pending` |
| `AUTHOR-1-r2` | `X11` | `SlotMap` | 接纳 |

### S095

兼容包装函数须提供自己的源码与受检转发关系，保留参数顺序、字典、前置条件、效果和目标谓词。仅有同型或既有后置条件证明不足以成立。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `X12` | `Forward` | 接纳 |
| `AUTHOR-1-r2` | `X13` | `Forward` | 拒绝，须含 `Forward` |
| `AUTHOR-1-r2` | `X14` | `DeliveryClosed` | 拒绝，须含 `MissingForward` |
| `AUTHOR-1-r2` | `X15` | `Forward` | 拒绝，须含 `CallInterface` |

## 检查模式匹配

### S096

按判别项的实际类型族选取构造子。区分类型族参数和隐式构造子槽位。不得混用实例化模式、遮蔽已有名称或重复分支。效果描述有自己的类型族。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT01`, `MT04` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `MT02` | `elaborate` | 拒绝，须含 `MixedPatternInstantiation` |
| `AUTHOR-1-r2` | `MT03` | `elaborate` | 拒绝，须含 `UnknownImplicitSlot` |
| `AUTHOR-1-r2` | `MT05` | `elaborate` | 拒绝，须含 `NameShadowing` |
| `AUTHOR-1-r2` | `MT09` | `elaborate` | 拒绝，须含 `UnknownConstructorInFamily` |
| `AUTHOR-1-r2` | `MT21` | `elaborate` | 拒绝，须含 `DuplicateMatchArm` |

### S097

判别项求值一次，遵守各表达式的返回边界。在所得状态下检查分支。旧等式和已消耗的权限不能代替新状态或当前权限。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT06`, `MT07`, `MT08` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `MT10` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `AUTHOR-1-r2` | `MT17` | `Elimination` | 拒绝，须含 `ConsumedCapability` |

### S098

保留结果、守卫、事实和控制流使用的依赖。综合无法表达联合索引时须显式提供消去动机。运输所需的值，证明被排除的情形不可能，并构造完整的消去项。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT11`, `MT26` | `elaborate` | 拒绝，须含 `DependentTransportRequired` |
| `AUTHOR-1-r2` | `MT12`, `MT14`, `MT15` | `kernel` | 接纳 |
| `AUTHOR-1-r2` | `MT13`, `MT16` | `elaborate` | 拒绝，须含 `NeedsExplicitMotive` |
| `AUTHOR-1-r2` | `MT27` | `elaborate` | 拒绝，须含 `UnprovedUnreachable` |
| `AUTHOR-1-r2` | `MT28` | `Elimination` | 拒绝，须含 `IncompleteElimination` |

### S099

仅在已固定的目标和选定字典下重试证明搜索。按实际递归实参重新检查终止性。值或控制流改变后重新检查源文对应关系。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT18` | `Retry` | 接纳 |
| `AUTHOR-1-r2` | `MT19` | `elaborate` | 拒绝，须含 `Termination` |
| `AUTHOR-1-r2` | `MT20` | `SourceCorresponding` | 拒绝，须含 `ImplementationCorresponding` |

### S100

运输可显式保留。若以证明无关性化简等式自环，须先检查两端的定义相等性和消去项使用的转换步骤。仅有任意命题等式并不足够。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `AUTHOR-1-r2` | `MT22`, `MT25` | `Elimination` | 接纳 |
| `AUTHOR-1-r2` | `MT23` | `Elimination` | 拒绝，须含 `UnsupportedConversionProfile` |
| `AUTHOR-1-r2` | `MT24` | `Elimination` | 拒绝，须含 `DependentTransportRequired` |

## 演算证明

### S101

`calc` 起始项须加括号，且至少有一步。每步的关系、端点和证明按显式分隔符解析。生产证明前每个端点只展开一次，供下一步共用。检查全部侧条件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A266`, `A267`, `A268`, `A272` | `Calc` | 接纳 |

### S102

用选定的关系实例从左向右组合各步。布尔比较须先形成命题，再使用指定的反射规则。检查同余或实际关系的保持性，以及到最终目标的转换或衔接证明。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A269`, `A270`, `A271`, `A273`, `A274` | `Calc` | 接纳 |

### S103

完整展开记录源文、固定选择、分支和义务。重放须对应同一源文。分别跟踪未解决的证明依赖，未完成的附加证明既不能确立定理，也不影响已独立检查的函数体。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A275` | `Post` | 接纳 |
| `BASE-A` | `A289` | `FullPrint` | 接纳 |

## 带索引的数据与分支证据

### S104

保留构造子角色、可见性、隐藏类型和宇宙层级。按实际索引覆盖嵌套模式，包括开放索引。计入各分支出口，证明被排除情形不可能或跨索引的结构下降成立。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A258`, `A259`, `A260`, `A261`, `A262`, `A263`, `A265`, `A276` | `kernel` | 接纳 |

### S105

一次求值后绑定确切快照。只替换解析后结构和绑定相同的出现项。按上下文顺序抽象所需的依赖事实，再传入实际证明。保留等式方向、投影、受保护的依赖和待证目标。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A277` | `FullPrint` | 接纳 |
| `BASE-A` | `A278`, `A279`, `A282`, `A283` | `Elimination` | 接纳 |
| `BASE-A` | `A280`, `A281` | `kernel` | 接纳 |

### S106

检查结果族和完整的带索引消去项，包括运输、覆盖和各出口载荷。分支事实只在分支内有效。匹配视图时须覆盖该视图，使用相关事实或递归下降时须检查其与原对象的联系。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A284`, `A285`, `A287`, `A288` | `kernel` | 接纳 |
| `BASE-A` | `A286` | `PostReplay` | 接纳 |

## 解析、对应关系与推断

### S107

泛型实参、宇宙实参、精化类型和依赖对均按规定的语法上下文解析。类型内须遵守表达式定界。遇错不得切换文法，也不能接纳缺少词法单元的恢复树。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A211` | `GenericArgs` | 接纳 |
| `BASE-A` | `A212`, `A213`, `A225`, `A227`, `A228`, `A229` | `kernel` | 接纳 |
| `BASE-A` | `A214`, `A44` | `parse` | 拒绝，须含 `ParseError` |
| `BASE-A` | `A226`, `A256` | `parse` | 接纳 |

### S108

须从实际源字节及其解释一直验证到受检核心项。每项结果绑定实际加载的输入。阶段另行检查。仅靠打印、样本通过、核心检查或一律拒绝，无法确立源文对应关系和正例覆盖。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A04`, `A45`, `A183` | `ValidateFront` | 拒绝，须含 `SourceCorresponding` |
| `BASE-A` | `A46` | `Coverage` | 拒绝，须含 `MissingPositiveCoverage` |
| `BASE-A` | `A101` | `ValidateFront` | 拒绝，须含 `StagePending` |
| `BASE-A` | `A155` | `ValidateFront` | 拒绝，须含 `LoadedInputMismatch` |
| `BASE-A` | `A215`, `A217` | `ValidateFront` | 拒绝，须含 `FrontCorrespondencePending` |
| `BASE-A` | `A218` | `ValidateFront` | 接纳 |

### S109

命题本身是值，与其证明有别。按实际约束确定数据实参、谓词和宇宙。不得猜测、削弱请求或引入虚假证明来填补缺项。每次使用按实际宇宙检查。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A69` | `DeliveryClosed` | 拒绝，须含 `DeliveryClosed` |
| `BASE-A` | `A73`, `A75`, `A81` | `kernel` | 接纳 |
| `BASE-A` | `A74`, `A76`, `A77`, `A114`, `A189` | `elaborate` | 拒绝，须含 `NeedsInput` |

### S110

检查绑定项修饰符是否冲突。依次绑定泛型实参、按书写顺序排列的约束字典和普通参数。保留接收者与书写实参的求值顺序。即使经过别名，各编译期义务仍须对应原槽位。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A78` | `elaborate` | 拒绝，须含 `StageContractMismatch` |
| `BASE-A` | `A79`, `A80`, `A116`, `A230`, `A255` | `kernel` | 接纳 |
| `BASE-A` | `A82` | `elaborate` | 拒绝，须含 `UnknownImplicitSlot` |
| `BASE-A` | `A83` | `Elimination` | 拒绝，须含 `BlueprintValidated` |
| `BASE-A` | `A231` | `elaborate` | 拒绝，须含 `DuplicateBinderModifier` |

## 总性、执行与转换 · C3.1

### S111

良类型的索引无需化为数值。比较索引时检查转换，或要求提供运输。总性、可执行实现、核心声明类别和自动展开分别检查。纯项可构造效果描述。转换不能运行处理器或暴露不透明的定义体。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A133` | `Declaration` | 拒绝，须含 `DeclarationKindMismatch` |
| `BASE-A` | `A134`, `A104`, `A105` | `kernel` | 接纳 |
| `BASE-A` | `A135` | `elaborate` | 拒绝，须含 `TypeMismatch` |
| `BASE-A` | `A164` | `Unfold` | 拒绝，须含 `DeltaUnavailable` |
| `BASE-A` | `A02` | `Realizes` | 拒绝，须含 `ElaborationFailed` |

### S112

反射只能区分选定语义允许区分的对象。结构相等须有有效的判定过程。特化与运行时字典消除均按所得程序检查。逻辑总性或类型标签都不能决定特化是否有限。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A31` | `Reflection` | 拒绝，须含 `ReflectionMismatch` |
| `BASE-A` | `A32` | `StructuralEquality` | 拒绝，须含 `NoStructuralDecEq` |
| `BASE-A` | `A33` | `Kernel` | 接纳 |
| `BASE-A` | `A34` | `Specialize` | 接纳 |
| `BASE-A` | `A35` | `NoRuntimeDictionary` | 拒绝，须含 `ResidualDictionaryDispatch` |
| `BASE-A` | `A54` | `Run` | 接纳 |
| `BASE-A` | `A117` | `StaticEvaluation` | 接纳 |
| `BASE-A` | `A167` | `NoRuntimeDictionary` | 接纳 |

## 定理与证明无关性 · C3.2

### S113

对定理及其证明体须检查实例化类型和宇宙实参。证明无关性适用于同一命题的证明。所需索引一致时，可借同余在递归子下完成转换。须检查递归子自身的计算规则，包括字段限制。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A162`, `A219` | `Irr` | 接纳 |
| `BASE-A` | `A163` | `Irr` | 拒绝，须含 `NeedsInput` |
| `BASE-A` | `A192`, `A194` | `LeanConversion` | 接纳 |
| `BASE-A` | `A193` | `K` | 拒绝，须含 `NotKRecursor` |
| `BASE-A` | `A195` | `Irr` | 拒绝，须含 `ProofTypeMismatch` |
| `BASE-A` | `A220`, `A222`, `A223` | `Conversion` | 接纳 |
| `BASE-A` | `A221` | `Conversion` | 拒绝，须含 `ProofTypeMismatch` |

### S114

检查严格正性以及到数据域的消去是否合法。证明宇宙中的存在性不能提供可执行见证或预算上界。只应用已识别的计算规则。转换阻塞时停止，不能报为成功。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A84` | `Inductive` | 拒绝，须含 `NonPositiveOccurrence` |
| `BASE-A` | `A85`, `A196` | `Elimination` | 拒绝，须含 `IllegalElimination` |
| `BASE-A` | `A153` | `Fuel` | 拒绝，须含 `IllegalElimination` |
| `BASE-A` | `A197` | `Conversion` | 拒绝，须含 `ConversionPending` |
| `BASE-A` | `A224` | `DerivedIota` | 拒绝，须含 `iotaNotRecognized` |

## 计算相关性与擦除 · C3.3

### S115

分别判断依赖性、可见性和运行时相关性。按实例化类型与调用约定制定擦除方案。保留运行所需的载荷和字典，保持调用时机，检查结果回读。已擦除数据不能流入运行时结果。发散不能提供证明。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A264` | `Readback` | 接纳 |
| `BASE-A` | `A166`, `A191` | `elaborate` | 拒绝，须含 `ErasedValueUsedAtRuntime` |
| `BASE-A` | `A165`, `A169`, `A188` | `ErasurePlan` | 拒绝，须含 `CallingConventionMismatch` |
| `BASE-A` | `A168`, `A186`, `A187`, `A01` | `ErasurePlan` | 接纳 |
| `BASE-A` | `A190` | `ErasurePlan` | 拒绝，须含 `InvocationTimeMismatch` |

## 检查、证据与局部状态

### S116

动态检查须在选定域内有判定过程。对相应输入给出证明或有依据的否定结果。反例须在完整上下文中验证。分支事实依赖实际执行路径与测试时的值。即使证明搜索停止，也须保留算术语义。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A03` | `Decider` | 拒绝，须含 `DeciderRequired` |
| `BASE-A` | `A09`, `A11` | `elaborate` | 拒绝，须含 `MissingDomainEvidence` |
| `BASE-A` | `A12` | `Counterexample` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A13` | `PostReplay` | 接纳 |
| `BASE-A` | `A47` | `CheckedInput` | 接纳 |
| `BASE-A` | `A53` | `FixedArithmetic` | 接纳 |
| `BASE-A` | `A70` | `Entry` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A108` | `CheckedInput` | 拒绝，须含 `ElaborationFailed` |

### S117

在初始化处确定字面量与可变绑定的类型。文本索引须说明单位。字符串切片须检查 UTF-8 边界，字形簇须按固定版本分段。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A15`, `A233` | `elaborate` | 拒绝，须含 `LiteralTypeRequired` |
| `BASE-A` | `A16` | `elaborate` | 拒绝，须含 `AmbiguousStringIndex` |
| `BASE-A` | `A17` | `Text` | 拒绝，须含 `InvalidUTF8Boundary` |
| `BASE-A` | `A18` | `Text` | 拒绝，须含 `SegmentationProfileMismatch` |
| `BASE-A` | `A232` | `kernel` | 接纳 |

### S118

契约证明须绑定选定函数，包括在运行时作出的选择。实现须接受承诺的定义域，并在该域内满足规定的结果谓词。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A112` | `ContractedFn` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A113` | `ContractedFn` | 接纳 |
| `BASE-A` | `A115` | `Refinement` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A130` | `Refinement` | 接纳 |

### S119

闭包或过程描述不得捕获可变局部变量。传播只在自己的返回边界内生效。类型、不变量和排名表达式可读取允许的快照，但不能更新外部可变状态。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A14`, `A87` | `elaborate` | 拒绝，须含 `MutableCapture` |
| `BASE-A` | `A86` | `elaborate` | 拒绝，须含 `ReturnProtocolMismatch` |
| `BASE-A` | `A100`, `A103` | `elaborate` | 拒绝，须含 `ImpureSnapshot` |

### S120

使用守卫求值后的状态。每条循环回边都须建立不变量，包括 `continue`。总函数中须相对于前一次循环头证明下降，或使用满足进展要求的有限迭代器。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A88`, `A92` | `kernel` | 接纳 |
| `BASE-A` | `A89`, `A90` | `elaborate` | 拒绝，须含 `DescentRequired` |
| `BASE-A` | `A91` | `elaborate` | 拒绝，须含 `FiniteIteratorRequired` |
| `BASE-A` | `A207` | `elaborate` | 拒绝，须含 `InvariantPreservation` |

### S121

读取使用下标表达式求值前保存的容器。赋值使用右侧求值后更新的容器，边界证据须在实际写入时成立。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A93`, `A95` | `kernel` | 接纳 |
| `BASE-A` | `A94` | `elaborate` | 拒绝，须含 `IndexEvidenceRequired` |

## 行为等价与机器状态

### S122

区分描述相等、行为等价和给定步数预算下的观察。按观察要求计入响应、返回、内部步骤和可能的阻塞。替换须在保持所选关系的上下文中进行。有限步数预算的结果是对该次运行的观察。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A05` | `Eq` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A06` | `Budget` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A07` | `BehEq` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A24` | `BehaviorTest` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A36` | `ExactFuel` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A48` | `RunObservation` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A56`, `A63` | `Respects` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A181` | `Progress` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A182` | `Return` | 拒绝，须含 `ElaborationFailed` |

### S123

按实际依赖包、绑定和机器表示计算状态宇宙，检查它与执行接口是否兼容。固定机器每次暂停无需逐步抬升宇宙。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A08`, `A125`, `A126`, `A154` | `Universe` | 拒绝，须含 `ElaborationFailed` |

### S124

构造过程不会执行其动作。保留递归调用的续体。全部有限前缀安全、内部下降和返回时满足条件，均不能推出监控器有进展、请求会得到响应或执行终止。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A64`, `A98` | `Progress` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A96`, `A97`, `A102` | `kernel` | 接纳 |
| `BASE-A` | `A99` | `elaborate` | 拒绝，须含 `EffectAdmissionOutsideProc` |
| `BASE-A` | `A119` | `SafeWP` | 拒绝，须含 `ElaborationFailed` |

## 分类与代表 · C5.1, C5.2

### S125

语义分类须证明原始观察可经由该类分解。仅凭内容摘要不能划分行为。须按关系要求的方向证明实际代表给出该类所要求的观察。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A19`, `A51` | `RepresentativeAdequacy` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A20` | `QuotientFactorization` | 拒绝，须含 `ElaborationFailed` |

## 每份生产请求的单一决策 · C5.3, C5.4, C5.5, C5.6

### S126

固定规格、输入、预算和证据快照。从同一决策导出准入结果、代表和剩余信息。成功与剩余信息互斥的形式须满足划分条件。本次请求未取得代表不能证明代表不存在。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A22` | `LambdaPartition` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A59` | `RepresentativePrecision` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A60` | `AdmissibilitySound` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A21` | `Representability` | 拒绝，须含 `ElaborationFailed` |

## 翻译步骤之间的关系 · C5.7, C5.8, C5.9

### S127

用于相等判断的比较须忠实反映相等。若使用其他观察关系，须明确关系，并针对实际源对象、翻译产物、观察与回读证明该关系。其他目标的证明不能用于本次交付。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A23` | `RelHopCorrect` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A52` | `RelHopAt` | 拒绝，须含 `ElaborationFailed` |

## 组合与翻译期间的效果 · C5.10, C5.11

### S128

翻译组合须使用同一中间对象，或提供受检转换。须证明观察保持该关系。乘积中跳过的分量不提供其结果的任何证据。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A25` | `PartialHopSeq` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A27` | `ShortProduct` | 拒绝，须含 `ElaborationFailed` |

### S129

生产和执行期间的效果须按实际前缀检查，包括以拒绝结束的前缀。正确的最终对象或事后拒绝均不能确立先前动作已获许可。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A61` | `ProductionPrefix` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A62` | `CommittedPrefix` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A150` | `ExecutionPrefix` | 拒绝，须含 `ElaborationFailed` |

## 执行精化与有界观察

### S130

分别检查结果可靠性、所需源行为的覆盖和规定的总性条件。保留逻辑步数预算这一输入。统一上界须覆盖所有允许的响应。前缀充分性、互斥停止和最终返回各须有依据。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A147` | `RunRefines.sound` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A148` | `RunRefines.total` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A149`, `A151` | `RunRefines.adequate` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A152` | `LogicalFuel` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A157` | `ExclusiveStop` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A185` | `FuelBound` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A158` | `PrefixAdequacy` | 拒绝，须含 `ElaborationFailed` |

### S131

按每个预算一并记录实际结果、前缀和未完成请求。覆盖所有可能观察，准确记录拒绝。程序返回错误与观察器耗尽预算须区分。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A198`, `A200`, `A202` | `Milestone.refusal_exact` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A199` | `Milestone.correct` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A201` | `WellFormedMilestoneView` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A203` | `Milestone.complete` | 拒绝，须含 `ElaborationFailed` |

## 判断与证据身份 · C12.1, C12.2

### S132

用摘要查找候选。按结构比较完整判断及其依赖，包括语言、宇宙约束、绑定身份、上下文、目标和实际定义。复用前须核实候选证据本身。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A28`, `A216` | `Identity` | 拒绝，须含 `immutable` |
| `BASE-A` | `A29` | `EvidenceChecked` | 拒绝，须含 `EvidenceMismatch` |
| `BASE-A` | `A30` | `Judgment` | 拒绝，须含 `JudgmentMismatch` |

## 程序、证明与生产身份 · C12.3

### S133

分别记录程序、证明和请求身份。固定目标可以有多份有效证明，可用缓存会影响预算内能否成功。精确重放须计入生产快照和计费规则。复用证明不能替代实际效果。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A37`, `A49`, `A55` | `EvidenceChecked` | 接纳 |
| `BASE-A` | `A38` | `Replay` | 拒绝，须含 `ProductionSnapshotMismatch` |
| `BASE-A` | `A50` | `Production` | 拒绝，须含 `Exhausted` |
| `BASE-A` | `A122` | `ExecutionCorrespondence` | 拒绝，须含 `ElaborationFailed` |

## 跨上下文的受检复用 · C12.4, C12.5, C12.6

### S134

推导须从受检前提得到确切结论。候选之间的环不提供前提。复用时替换须保持依赖类型，并纳入项、类型和定义的传递依赖。运行时擦除不能决定逻辑上下文。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A65` | `TypedSubstitution` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A66` | `LogicalContext` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A67` | `Derivation` | 拒绝，须含 `UngroundedPremise` |

## 否定结果与覆盖

### S135

反驳须提供针对确切判断的受检证据，并保留相应上下文和量词。拒绝候选证明或单向检查给出否定回答，均不能构成这样的反驳。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A57` | `Refutes` | 拒绝，须含 `JudgmentMismatch` |
| `BASE-A` | `A68` | `Refutes` | 拒绝，须含 `MissingEvidence` |
| `BASE-A` | `A10` | `NegativeSoundness` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A26` | `Refutes` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A58` | `ClosedNegation` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A72` | `ValidatorCompleteness` | 拒绝，须含 `ElaborationFailed` |

### S136

缩减反例后须重新检查其前提。有限枚举须有完整覆盖的证据和每个元素的证明，才能证明全称陈述。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A170` | `Coverage` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A171` | `Counterexample` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A172` | `CounterexampleDomain` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A173` | `kernel` | 接纳 |

## 并发求值顺序

### S137

多个失败按规定的位置顺序处理。共享预算时须考虑调度。重排效果须有独立性，改变归约的分组须有相应代数定律。仅凭纯性不能得出这两点。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A41` | `PositionOrder` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A42` | `BudgetVector` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A43` | `Reassociate` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A71` | `Independent` | 拒绝，须含 `ElaborationFailed` |

## 处理器与观察 · C8.1, C8.2

### S138

按所要求的执行模型检查处理器。观察须对应运行中的实际事件以及事实成立时的状态。响应可确立过去的事实。当前使用须有相应状态下的权限。处理器改变后须重新检查或提供包含关系证明。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A106` | `WorldIndex` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A107` | `CurrentStart` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A136` | `ActualTrace` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A138` | `Linearization` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A156` | `HandlerInclusion` | 拒绝，须含 `ElaborationFailed` |

## 干扰与安全 · C8.3, C8.4

### S139

须检查所有允许的有限前缀，包括干扰、失败尝试和返回状态。组合时保留相关历史。经过环境步骤后使用某事实，须证明它在所有允许的变化后成立，或建立足够的较弱条件。实际提交须受保护。仅检查端点不能排除中途的违规事件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A109` | `CommitSafety` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A118` | `RawPrefix` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A120`, `A132` | `ReturnSafe` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A121` | `MonitorState` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A139`, `A141`, `A161` | `EnvClose` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A140` | `kernel` | 接纳 |

## 复用组合规则 · C8.5

### S140

一般框架规则可在每个受检实例上复用。须确定实际操作的影响范围，包括别名与会话变化。在每个出口将保持不变的资源与局部后置条件合并。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A208`, `A209` | `Frame` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A210`, `A237` | `Frame` | 接纳 |

## 暂停、恢复与资源状态

### S141

纯模型可从保存的状态分支。推进实际运行时须原子地核对并消耗当前续体，下游须执行当前代次的限制。对重复执行可能改变结果的操作，重试前须确认先前外部提交的结果。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A39` | `Recover` | 拒绝，须含 `UncertainExternalCommit` |
| `BASE-A` | `A40`, `A111` | `MayAdvance` | 拒绝，须含 `StaleFrontier` |
| `BASE-A` | `A110` | `MayAdvance` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A128` | `ResumeTyped` | 接纳 |
| `BASE-A` | `A131` | `Used` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A142` | `AtomicConsume` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A143` | `CurrentFrontier` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A144` | `Downstream` | 拒绝，须含 `FenceNotInstalled` |
| `BASE-A` | `A160` | `FenceCut` | 拒绝，须含 `ElaborationFailed` |

### S142

恢复同一机器、映像和待处理请求对应的解码状态。检查依赖字段、捕获值和仍有效的资源绑定。持久化须有适用的编解码器和恢复证明，可对整个受支持域统一给出。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A123` | `ResumeTyped` | 拒绝，须含 `BadEnvironment` |
| `BASE-A` | `A124` | `RestoreRel` | 拒绝，须含 `ImageMismatch` |
| `BASE-A` | `A127` | `Persistable` | 拒绝，须含 `CheckpointCodecRequired` |
| `BASE-A` | `A129` | `Rebind` | 拒绝，须含 `BindingExpired` |
| `BASE-A` | `A145` | `RestoreRel` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A146` | `Persistable` | 接纳 |
| `BASE-A` | `A159` | `Decode` | 接纳 |

### S143

按发生实例标识请求，按当前绑定与代次标识句柄。重用编号不能恢复旧权限。路径遍历或释放须检查协议状态。保留状态未明的占用，外部占用未知时须原子分配。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A137`, `A184` | `RequestOccurrence` | 拒绝，须含 `WrongOccurrence` |
| `BASE-A` | `A174`, `A178` | `CurrentPermission` | 拒绝，须含 `Expired` |
| `BASE-A` | `A175` | `Generation` | 拒绝，须含 `Expired` |
| `BASE-A` | `A176` | `Walk` | 接纳 |
| `BASE-A` | `A177` | `Walk` | 拒绝，须含 `Expired` |
| `BASE-A` | `A179` | `Reservation` | 拒绝，须含 `Occupied` |
| `BASE-A` | `A180` | `AtomicAllocation` | 接纳 |

### S144

对每种实际结果检查资源后置条件。协议错误可能消耗句柄。结果未知的传输失败不能产生新权限。不同分支可建立不同后置条件。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A204`, `A205` | `ExitPost` | 拒绝，须含 `ElaborationFailed` |
| `BASE-A` | `A206` | `ExitPost` | 接纳 |

## 绑定、命题与草稿

### S145

组合绑定与传播只对操作数求值一次。使用全新的临时绑定、不可反驳的成功模式和确切错误协议。保留分步操作的请求顺序和提前退出。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A234` | `kernel` | 接纳 |
| `BASE-A` | `A235` | `elaborate` | 拒绝，须含 `IrrefutablePatternRequired` |
| `BASE-A` | `A236` | `elaborate` | 拒绝，须含 `ErrorTypeMismatch` |

### S146

逻辑联结词按规定优先级解析，蕴含右结合。区分布尔值和命题。由比较或否定测试导出命题时，须在同一组操作数和快照上使用受检的衔接证明。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A238`, `A239`, `A257` | `kernel` | 接纳 |

### S147

先扫描完整的洞名称，再判定类别。只有单独的下划线表示匿名洞。遵守保留字规则，区分洞、后缀传播和组合绑定。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A240`, `A254` | `parse` | 接纳 |

### S148

草稿须保留每项未解决的依赖，包括类型、宇宙、证明和擦除位置中的依赖。沿模块、投影和包装函数追踪实际使用。独立子项可分别检查。填洞后须重新检查受影响的判断才可交付。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A241`, `A253` | `elaborate` | 拒绝，须含 `NeedsInput` |
| `BASE-A` | `A242`, `A244`, `A245`, `A246`, `A251`, `A252` | `DraftChecked` | 接纳 |
| `BASE-A` | `A243` | `kernel` | 接纳 |

### S149

精化值通过对应值和版本的实际证明投影给出其谓词。赋值或干扰后须重新验证。普通依赖对的计算字段或未解决的投影不能证明该谓词。

| 用例集 | 用例 | 关卡 | 要求的结果 |
| --- | --- | --- | --- |
| `BASE-A` | `A247`, `A249` | `kernel` | 接纳 |
| `BASE-A` | `A248`, `A250` | `elaborate` | 拒绝，须含 `NeedsInput` |
