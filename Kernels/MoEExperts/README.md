# MoEExperts

## 1. Kernel Overview

按 route 选择专家，选中专家计算 X 与权重的完整内积，未选中专家写零。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeInputProof.lean](NativeInputProof.lean) | 六个指针与N/D/H的60字节host参数，经原源码ABI接到同一启动。 |
| [NativeBuffersProof.lean](NativeBuffersProof.lean) | 实际路由整数和X/W0/W1数组的输入结构、有限解码、原arena映射及四缓冲区写入键唯一性。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 从实际字节初始化推导原Pre，保留未提供内存；连接原源码启动。 |
| [NativeCertificate.lean](NativeCertificate.lean) | 复用原全称正确性和同候选Consistent/Complete，独立构造原生Pre实例。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 检查共享arena及本启动64字节参数区，接实际60字节参数、路由/X/W输入；原Pre、全称正确性及联合非空洞性保持。 |
| [WitnessLaunchProof.lean](WitnessLaunchProof.lean) | 从本 Kernel 的实际候选事件分解证明每个事件属于该次真实启动；用于共同历史身份与顺序证明。 |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [Certificate.lean](Certificate.lean) | 集中导出最终结论并检查其公理依赖；阅读最终结果从这里开始。 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 从任意满足 Consistent/Complete 的实际执行推导 Post。 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 对原 Pre 构造同一个满足 Consistent 和 Complete 的候选。 |
| [RawTraceProof.lean](RawTraceProof.lean) | 从直接入口参数和实际完成条件恢复控制轨迹与写入访问，供共同历史证明复用。 |
| [RawWriteProof.lean](RawWriteProof.lean) | 用原 Pre 已有的静态地址条件推导实际写入区域；流水线从原 Config.Valid 提供这些条件。 |
| [StoreUniquenessProof.lean](StoreUniquenessProof.lean) | 从原静态地址条件、实际完成轨迹与程序点唯一性证明同一物理字节的写事件唯一；不假定局部 Consistent 或预期输出。 |
| [ProducedInputProof.lean](ProducedInputProof.lean) | 恢复真实输入事件的完整四字节访问、完成线程的活跃控制流和实际输出 store；数学输出另由组合层从共同图推导。 |
| [ProducedThreadProof.lean](ProducedThreadProof.lean) | 仅用原几何和覆盖条件，为每个输出单元构造实际写入线程；不构造虚假的完整数据 Pre，也不假定局部 Consistent。 |
| [PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean) | 给出合法配置/输入以及前提可满足性、执行实例。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |
| Witness*.lean（13 个；如 [WitnessExecutionProof.lean](WitnessExecutionProof.lean)、[WitnessAccessProof.lean](WitnessAccessProof.lean)、[WitnessDefinitions.lean](WitnessDefinitions.lean)） | 逐 Pre 联合非空洞性：构造执行、Oracle、事件来源、关系和协议见证；这些选择不作为全称正确性的假设。 |
| 布局、地址与坐标（5 个；如 [AddressArithmeticProof.lean](AddressArithmeticProof.lean)、[CoordinateProof.lean](CoordinateProof.lean)、[CoordinateRunRules.lean](CoordinateRunRules.lean)） | 定位线程/矩阵元素/字节，处理分配、地址范围、描述符或布局对应；采用本 Kernel 的具体配置。 |
| 参数与入口（5 个；如 [InitializationProof.lean](InitializationProof.lean)、[ParameterFoundationProof.lean](ParameterFoundationProof.lean)、[ParameterGraphProof.lean](ParameterGraphProof.lean)） | 传播固定入口值、初始化和启动条件；不创建另一套参数读取语义。 |
| 矩阵和循环计算（6 个；如 [ConstructiveIterationProof.lean](ConstructiveIterationProof.lean)、[ConstructiveLoopExitProof.lean](ConstructiveLoopExitProof.lean)、[DotIterationProof.lean](DotIterationProof.lean)） | 在真实轨迹中追踪矩阵指令、循环不变量或部分和；每个文件的适用范围由其声明限定。 |
| 输出与 Observer（9 个；如 [FinalEventsProof.lean](FinalEventsProof.lean)、[FinalWriteProof.lean](FinalWriteProof.lean)、[OutputDataProof.lean](OutputDataProof.lean)） | 分析写入、frame、字节覆盖及最终观察；证明结论再由正确性入口组合。 |
| 输入与数学计算（5 个；如 [InputValueProof.lean](InputValueProof.lean)、[DotHistoryProof.lean](DotHistoryProof.lean)、[InputReadProof.lean](InputReadProof.lean)） | 恢复实际读取值或本 Kernel 的数学计算，所需来源条件仍来自原执行和内存模型。 |
| 轨迹、事件与关系（24 个；如 [ActiveAccessProof.lean](ActiveAccessProof.lean)、[ActivePathProof.lean](ActivePathProof.lean)、[ActiveRunProof.lean](ActiveRunProof.lean)） | 实际控制流、事件分类、关系或辅助不变量；通过 import 接入本目录的轨迹/正确性证明。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

E0/E1 对应所选专家的矩阵乘或零；保留 D=0 和空输出范围。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

专家、token、输出列定位线程；六个指针与 N/D/H 共 60 字节入口参数。


每个 token 根据 route 选择两个专家中的一个。有效线程按专家、token 和输出列定位输出：选中专家计算完整内积，未选中专家写入 0。每个输出为 X 的一行与对应专家权重的一列之积；支持原始 Pre 中任意 N、D、H，包含 D=0。

实际 PTX、源 AST、公共模型实例、原始 Pre/Post 及全部专用证明保存在本目录。入口参数为 Route、X、W0、W1、E0、E1 六个指针及 N、D、H 三个维度，共 60 字节。ld.param 从固定 host 映像直接解码，保留实际事件与时钟，不消费 Oracle；路由读取使用数据查询 0，第 k 轮输入与权重读取使用 1+2*k、2+2*k。

可选原生入口见NativeInput/NativeBuffers/NativeMemory/NativeCertificate四步：实际host参数共60字节；Route为N个u32的0/1输入，X为N×D、W0/W1各为D×H个有限binary32字，均按原行主序布局。Inputs.Valid只检查输入路由与有限格式解码，原几何和arena条件保持；E0/E1及其他未提供字节保持任意base。一般定理没有增加尺寸正性，空输入和D=0仍由原Pre决定。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

E0/E1 对应所选专家的矩阵乘或零；保留 D=0 和空输出范围。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. Proof/Admission/MemoryRegime/MemoryOrigin/MemoryGraph 检查源程序、ABI、准入及任意实际执行的访存结构。
2. ParameterFoundationProof 定义参数槽和唯一的参数记录；DirectParameterProof 证明任意 Oracle 下真实参数前缀，ParameterGraph 保留这些实际事件的图上来源。
3. Coordinate/ExpertCoordinate/Guard/Route/Initialization/Dot/Run 系列处理三维线程、边界、路由分支与全部内积轮次，分类任意完成的实际执行。
4. ThreadData/InputValue/HistoryProduct/OutputValue/Correctness 系列从同图公共内存规则恢复输入与路由，将实际输出连接到原始 Post。
5. Constructive 与 Witness 系列构造同一完成候选及全部 22 项 CandidateConstraints，证明逐原始 Pre 联合非空洞性。
6. PreSatisfiabilityProof 给出具体 Pre 实例；FrameProof 证明未修改全局字节，为顺序组合交接提供依据。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `MoEExperts.universal_correctness`。

## 8. Non-vacuity Proof

`MoEExperts.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`MoEExperts.demo_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/moeexperts-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/MoEExperts/Certificate.lean`；完整证明仍由 Lean 检查。

- `MoEExperts.universal_correctness`
- `MoEExperts.joint_nonvacuity`
- `MoEExperts.demo_pre_satisfiable`
- `MoEExperts.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
