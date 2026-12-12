# MoERouting

## 1. Kernel Overview

比较每个 token 的两个专家分数，生成 top-1 route；相等时选专家 0。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [WitnessLaunchProof.lean](WitnessLaunchProof.lean) | 从本 Kernel 的实际候选事件分解证明每个事件属于该次真实启动；用于共同历史身份与顺序证明。 |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [RawWriteProof.lean](RawWriteProof.lean) | 用原 Pre 已有的静态地址条件推导实际写入区域；流水线从原 Config.Valid 提供这些条件。 |
| [StoreUniquenessProof.lean](StoreUniquenessProof.lean) | 从原静态地址条件、实际完成轨迹与程序点唯一性证明同一物理字节的写事件唯一；不假定局部 Consistent 或预期输出。 |
| [ProducedInputProof.lean](ProducedInputProof.lean) | 证明实际输入事件的全部四字节范围与载荷；从原静态地址事实恢复完成线程的活跃分支和真实输出事件；不假定局部 Consistent。 |
| [Certificate.lean](Certificate.lean) | 集中导出最终结论并检查其公理依赖；阅读最终结果从这里开始。 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 从任意满足 Consistent/Complete 的实际执行推导 Post。 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 对原 Pre 构造同一个满足 Consistent 和 Complete 的候选。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [NativeInputProof.lean](NativeInputProof.lean) | 将三个指针与 N 的实际 host 字节按本源码 ABI 解码，得到原固定参数映像与同一启动。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 解码两块任意长度有限 binary32 分数数组，经原 arena/layout 初始化 I，再推出未修改的原 Pre；包括 N=0。 |
| [NativeCertificate.lean](NativeCertificate.lean) | 将实际 host/device 输入接到原全称正确性、同候选 Consistent/Complete 和独立原生 Pre 实例。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 检查共享arena的九个global视图及本启动32字节参数区，再接实际28字节参数/分数输入；保留N=0与原证书。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |
| Witness*.lean（6 个；如 [WitnessExecutionProof.lean](WitnessExecutionProof.lean)、[WitnessMemoryProof.lean](WitnessMemoryProof.lean)、[WitnessObservationProof.lean](WitnessObservationProof.lean)） | 逐 Pre 联合非空洞性：构造执行、Oracle、事件来源、关系和协议见证；这些选择不作为全称正确性的假设。 |
| 参数与入口（4 个；如 [ParameterFoundationProof.lean](ParameterFoundationProof.lean)、[ParameterGraphProof.lean](ParameterGraphProof.lean)、[ParameterProof.lean](ParameterProof.lean)） | 传播固定入口值、初始化和启动条件；不创建另一套参数读取语义。 |
| 输出与 Observer（1 个；如 [StoreProof.lean](StoreProof.lean)） | 分析写入、frame、字节覆盖及最终观察；证明结论再由正确性入口组合。 |
| 输入与数学计算（5 个；如 [InputValueProof.lean](InputValueProof.lean)、[DecisionProof.lean](DecisionProof.lean)、[FirstScoreProof.lean](FirstScoreProof.lean)） | 恢复实际读取值或本 Kernel 的数学计算，所需来源条件仍来自原执行和内存模型。 |
| 轨迹、事件与关系（10 个；如 [ActiveAccessProof.lean](ActiveAccessProof.lean)、[ActiveRunProof.lean](ActiveRunProof.lean)、[BufferAccessProof.lean](BufferAccessProof.lean)） | 实际控制流、事件分类、关系或辅助不变量；通过 import 接入本目录的轨迹/正确性证明。 |
| [NativeAllocationFrameProof.lean](NativeAllocationFrameProof.lean)、[NativeAllocationPreSATProof.lean](NativeAllocationPreSATProof.lean)、[NativeAllocationCertificate.lean](NativeAllocationCertificate.lean) | 兼容附加视图下保持完整原生初始化和原Pre，独立构造零输入Pre，并从真实有限表生成完整观察域连接最终证书。 |
| [NativeRunFrameStates.lean](NativeRunFrameStates.lean)、[NativePrefixTickFrameProof.lean](NativePrefixTickFrameProof.lean)、[NativeRunFrameProof.lean](NativeRunFrameProof.lean)、[NativeCandidateFrameProof.lean](NativeCandidateFrameProof.lean) | 任意Oracle、有限步数的完整状态/错误保持，以及Complete和程序事件保持；逐步不变量不替代公共解释器。 |
| `NativeGraphSource*` / `NativeAccess*` / `NativeWriteSource*` / `NativeCompletion*` / `NativeMemoryRegime*` | 定位扩大图中的真实访问、保持物理字节及payload，证明完成cause、参数无写入和原mixed-size保护。 |
| `NativeInputSupport*` / `NativeInputValue*` / [NativeCorrectnessFrameProof.lean](NativeCorrectnessFrameProof.lean) | 从同一公共内存法则恢复两次实际分数读取，证明真实路由写入和最终Observer的原全称Post。 |
| `NativeWitnessInventory*` / `NativeWitnessGraph*` / `NativeWitnessOutput*` / `NativeWitnessOrder*` / `NativeWitnessPayload*` / [NativeNonvacuityFrameProof.lean](NativeNonvacuityFrameProof.lean) | 在完整扩大观察域上验证全部实际程序读和Observer来源，复用公共单写者构造证明逐Pre同候选全部22项Consistent/Complete。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

每个 route 等于两个原始分数确定的专家编号。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) 检查源程序与公共指令的对应。

兼容扩表的证明还保留任意错误数据回答、inactive提前退出和N=0；额外global视图、参数物理别名与route未写尾部均在完整域中检查。原生初始化不重置其他arena缓冲区。证明流程见[分配扩展说明](../../Docs/NATIVE_ALLOCATIONS.md#moerouting-的扩表完整证书)。

## 4. Launch and Memory Layout

一维 token 覆盖；三个指针与 N 共 28 字节入口参数。


每个有效线程比较同一 token 的两个专家分数，输出 top-1 专家编号；相等时选专家 0。PTX、源 AST、规约及全部专用证明都在本目录。

Kernel.lean 使用公共 PTX 指令和内存模型。三个指针及 N 由固定 28 字节 host 参数映像提供，ld.param 直接读取；保留实际参数读取事件，Oracle 查询保持 0。随后两个分数读取分别使用普通数据查询 0、1。

可选原生入口按偏移 0/8/16/24 接收三个64位指针及32位 N；ABI 有效字节数为28。设备输入是两块各含 N 个 binary32 字的实际 buffer。每个字由公共有限浮点解码器得到有理值，再进入论文的精确实数抽象；N=0 时数组为空。实际地址经原 arena 的映射定位物理字节，其他初值保留任意 base。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

`NativeMemory.original_pre_from_native_inputs` 从上述字节构造推出原 Pre 的参数及两块输入数据条件。保留原几何、覆盖、索引不回绕与 arena.Valid；对齐、地址界及互不重叠从原 arena 条件推导，不额外要求正确 Oracle 或预期 route。原来的任意实数 Pre/Post 仍保留，原生入口仅处理实际有限输入字的可表示子集。

## 6. Postconditions

每个 route 等于两个原始分数确定的专家编号。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. Proof.lean 检查源程序、ABI、准入及原始 Pre 的具体可满足实例。
2. ParameterFoundationProof.lean 定义本 Kernel 参数槽与固定参数记录；DirectParameterProof.lean 证明任意 Oracle 下实际参数前缀直接执行。
3. ParameterGraph/Dispatch/FirstScore/SecondScore/Run 系列分类任意完成轨迹；ThreadData 保存固定参数值与实际两次数据查询，不假设 Oracle 等于输入。
4. BufferAccess/ActiveAccess/InputValue 系列在同一公共 Consistent 图上从原始 Pre 推出真实输入值；CorrectnessProof.lean 经 Observer 得到原始 Post。
5. Witness 系列构造只含两个普通读取的 Oracle，证明同一候选完成并满足全部 22 项 CandidateConstraints，得到逐 Pre 联合非空洞性。
6. FrameProof.lean 证明未修改全局字节，为实际 MoE 顺序组合提供交接性质。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `MoERouting.universal_correctness`。

## 8. Non-vacuity Proof

`MoERouting.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

`MoERouting.NativeMemory.native_correctness_and_nonvacuity` 对满足原几何/分配条件、实际可解码的每组原生输入，将源启动、原 Pre、全称 Post 及同一候选的 Consistent∧Complete 联合提供。其非空洞性复用原公共模型证书，不给普通读取预设答案。

## 9. Satisfiability of Preconditions

`MoERouting.demo_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

`MoERouting.NativeMemory.native_pre_satisfiable` 用具体 host 参数与两块实际零字数组构造原生实例；未提供的全局字节仍可任意。它不以正确性或非空洞性为前提来假设 Pre。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/moerouting-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/MoERouting/Certificate.lean`；完整证明仍由 Lean 检查。

- `MoERouting.universal_correctness`
- `MoERouting.joint_nonvacuity`
- `MoERouting.demo_pre_satisfiable`
- `MoERouting.correctness_and_nonvacuity`

原生输入入口另外由 [原生输入证据](../../References/moerouting-native-memory-check.json) 绑定 `NativeCertificate.lean` 的完整依赖及同一 PTX 资产。检查结论包括 `native_correctness_and_nonvacuity` 与 `native_pre_satisfiable`，当前公共源码整合状态以 validation.json 为准。

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。

原生桥不证明驱动分配、真实 relocation 或所有编译器的 ABI；这里的槽偏移由本 PTX 源布局检查。输入有限格式解码也不引入 IEEE 运行算术、NaN/Inf 行为或任意位重解释。
