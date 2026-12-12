# MoECombine

## 1. Kernel Overview

逐元素相加两个专家输出，写入 Y。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeInputProof.lean](NativeInputProof.lean) | 检查E0/E1/Y/N/H共32个实际host字节，经原源码ABI得到原参数映像与同一启动。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 两块行主序N×H有限binary32数组经原arena写入I，推导原Pre；其余字节保留任意base。 |
| [NativeCertificate.lean](NativeCertificate.lean) | 从实际输入连接原全称正确性与同候选Consistent/Complete；独立给出原生Pre可满足性。 |
| [NativeAllocationCertificate.lean](NativeAllocationCertificate.lean) | 任意兼容分配扩展的完整证书入口：实际输入、原 Pre、全称原 Post、同候选全部22项 Consistent/Complete，以及从实际表生成的完整 Observer 域。 |
| [NativeAllocationFrameProof.lean](NativeAllocationFrameProof.lean)、[NativeAllocationPreSATProof.lean](NativeAllocationPreSATProof.lean) | 保留九块 arena、参数区及全部未提供初值；独立构造扩表后的原生零输入 Pre。 |
| NativeRunFrameStates / NativePrefixTickFrameProof / NativeRunFrameProof | 为真实解释器建立可达状态不变量，证明任意 Oracle 和有限步数下的完整状态一致，包括错误类型 fault 与行列越界退出。 |
| NativeControlFrameProof / NativeCompleteDataProof / NativeCandidateFrameProof | 从固定参数及真实控制流恢复完成执行的源码正常形；连接候选终态、Complete 和程序事件。 |
| NativeGraphSourceFrameProof / NativeAccessFrameProof / NativeCompletionFrameProof / NativeMemoryRegimeFrameProof | 分类完整扩表图的读写及物理来源，推出真实 store 到 Observer 的完成因果和整体 noMixed。 |
| NativeInputSupportFrameProof / NativeInputValueFrameProof / NativeOutputWriteFrameProof / NativeCorrectnessFrameProof | 从同一公共见证恢复两项输入，证明输出写入唯一性和任意合法完整候选的原加法 Post。 |
| NativeWitnessInventoryFrameProof / NativeWitnessGraphFrameProof / NativeWitnessOrderFrameProof | 复用原实际 Oracle/步数，证明完整新 Observer 图的事件身份、唯一性和顺序。 |
| NativeWitnessOutputFrameProof / NativeWitnessPayloadFrameProof / NativeNonvacuityFrameProof | 为所有新增观察字节、参数别名与输出尾部给出真实读源，构造同一个满足全部22项约束和 Complete 的见证。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 检查共享arena及本启动32字节参数区，连接两块实际输入、原Pre、全称正确性与同候选非空洞性。 |
| [WitnessLaunchProof.lean](WitnessLaunchProof.lean) | 从本 Kernel 的实际候选事件分解证明每个事件属于该次真实启动；用于共同历史身份与顺序证明。 |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 源程序解码、29条指令、参数布局及公共指令准入检查；最终功能结论见 Certificate，扩表结论见 NativeAllocationCertificate。 |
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
| Witness*.lean（7 个；如 [WitnessExecutionProof.lean](WitnessExecutionProof.lean)、[WitnessMemoryProof.lean](WitnessMemoryProof.lean)、[WitnessObservationProof.lean](WitnessObservationProof.lean)） | 逐 Pre 联合非空洞性：构造执行、Oracle、事件来源、关系和协议见证；这些选择不作为全称正确性的假设。 |
| 布局、地址与坐标（4 个；如 [AddressArithmeticProof.lean](AddressArithmeticProof.lean)、[AddressProof.lean](AddressProof.lean)、[CoordinateProof.lean](CoordinateProof.lean)） | 定位线程/矩阵元素/字节，处理分配、地址范围、描述符或布局对应；采用本 Kernel 的具体配置。 |
| 参数与入口（4 个；如 [ParameterFoundationProof.lean](ParameterFoundationProof.lean)、[ParameterGraphProof.lean](ParameterGraphProof.lean)、[ParameterProof.lean](ParameterProof.lean)） | 传播固定入口值、初始化和启动条件；不创建另一套参数读取语义。 |
| 输出与 Observer（2 个；如 [OutputThreadProof.lean](OutputThreadProof.lean)、[OutputWriteProof.lean](OutputWriteProof.lean)） | 分析写入、frame、字节覆盖及最终观察；证明结论再由正确性入口组合。 |
| 输入与数学计算（2 个；如 [InputValueProof.lean](InputValueProof.lean)、[ThreadDataProof.lean](ThreadDataProof.lean)） | 恢复实际读取值或本 Kernel 的数学计算，所需来源条件仍来自原执行和内存模型。 |
| 轨迹、事件与关系（15 个；如 [ActiveAccessProof.lean](ActiveAccessProof.lean)、[ActiveBodyProof.lean](ActiveBodyProof.lean)、[ActiveRunProof.lean](ActiveRunProof.lean)） | 实际控制流、事件分类、关系或辅助不变量；通过 import 接入本目录的轨迹/正确性证明。 |

扩表证书的阅读顺序：`NativeAllocationCertificate.lean` → `NativeRunFrameProof.lean` → `NativeCorrectnessFrameProof.lean` → `NativeNonvacuityFrameProof.lean`；各组名称对应同名 `.lean` 文件，均位于本目录。

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

Y[i,j]=E0[i,j]+E1[i,j]，包括原规格的空输出。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

线程按 token/输出列定位；三个指针与 N/H 共 32 字节入口参数。可选原生入口按0/8/16/24/28偏移接收host字节，并从两块行主序N×H设备输入推导原Pre；没有提供的Y和其他字节保留任意base。


对两个专家的输出矩阵逐元素求和。每个有效线程处理一个 token 和一个输出列，读取 E0、E1 并写入 Y；行或列越界时直接退出，覆盖任意符合原始 Pre 的尺寸与空输出情况。

Kernel.lean 定义实际公共 PTX 模型实例及原始 Pre/Post。三个指针、N 和 H 由固定 32 字节 host 参数映像提供。5 次 ld.param 直接读取这些字节，保留实际事件和指令时钟，Oracle 查询编号不变；两个全局数据读取随后使用查询 0、1。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

Y[i,j]=E0[i,j]+E1[i,j]，包括原规格的空输出。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. Proof/Admission/MemoryRegime/MemoryOrigin/MemoryGraph 检查源码、指令准入和任意实际轨迹的访存结构。
2. ParameterFoundationProof 定义本 Kernel 的 ABI 与唯一的参数记录；DirectParameterProof 证明任意 Oracle 下实际参数前缀；ParameterGraph 保留这些读取在实际执行图中的来源。
3. ParameterValue/Coordinate/Address/Guard/Dispatch/ActiveRun 系列将固定参数、坐标与实际计算段连接到任意完成轨迹。
4. ThreadData/BufferAccess/InputValue/Correctness 系列从同图公共内存约束恢复两项真实输入，并经 Observer 得到原始 Post。
5. Constructive 与 Witness 系列构造同一完成候选、读写来源和全部 22 项 CandidateConstraints，证明逐 Pre 联合非空洞性。
6. PreSatisfiabilityProof 给出原始 Pre 的实例；FrameProof 证明未修改全局字节，供实际 MoE 顺序组合使用。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `MoECombine.universal_correctness`。任意兼容扩表下的结论为 `MoECombine.NativeFrame.universal_correctness`；完整域保留新增 global 视图和物理别名，输入未 taint 与 noMixed 从真实图推导。

## 8. Non-vacuity Proof

`MoECombine.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。扩表结论 `MoECombine.NativeFrame.joint_nonvacuity` 保留原 Oracle/步数，在完整新 Observer 图上同时证明全部22项约束和 Complete，支持空输出及未写输出尾部。

这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`MoECombine.demo_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。`MoECombine.NativeAllocation.extended_zero_pre_instance` 独立构造任意兼容扩表下的原生零输入和原 Pre，不调用正确性或执行存在性结论。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/moecombine-direct-parameter-check.json) 和 [扩表证书](../../References/moecombine-native-allocation-certificate-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/MoECombine/Certificate.lean`；完整证明仍由 Lean 检查。

- `MoECombine.universal_correctness`
- `MoECombine.joint_nonvacuity`
- `MoECombine.demo_pre_satisfiable`
- `MoECombine.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
