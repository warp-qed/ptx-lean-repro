# ScalarMatmul

## 1. Kernel Overview

每个有效线程沿完整 K 维累加，计算一个 C[r,c]=Σj A[r,j]B[j,c]。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 从任意满足 Consistent/Complete 的实际执行推导 Post。 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 对原 Pre 构造同一个满足 Consistent 和 Complete 的候选。 |
| [Certificate.lean](Certificate.lean) | 汇集原有三份检查入口以及可选原生输入的最终结论，核对公理依赖。 |
| [NativeInputProof.lean](NativeInputProof.lean) | 将三个指针和 M/N/K 的36字节 host 参数接到原固定参数映像和源码启动。 |
| [NativeMatrixProof.lean](NativeMatrixProof.lean) | 将实际连续浮点数组的字节次序对应到原行主序 matrixByte 规约，覆盖零维度。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | A/B 设备输入初始化、原 Pre 推导、原正确性与联合非空洞性，以及正常/K=0 的独立原生 Pre 实例。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 动态 A/B/C 分配视图和40字节参数区的检查与原布局对应；真实ABI为36字节，保留空矩阵、K=0及独立Pre实例。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

扩充分配表的证明仍全部放在本目录。建议先读 `NativeAllocationCertificate.lean` 的结论，再沿下列组回溯；它们复用上面的原证明和同一个公共解释器。

| 文件组 | 作用 |
| --- | --- |
| `NativeAllocationFrameProof`、`NativeAllocationCertificate` | 检查兼容额外分配；连接实际初始化、原 Pre、全称 Post、同候选非空洞性和独立 Pre 实例。 |
| `NativeRunFrameStates`、`NativeRunFrameInvariant`、`NativeEntryFrameProof`、`NativeEntryProgressProof` | 分类实际入口前缀，固定参数直接读取，建立任意 Oracle 回答下的循环不变式。 |
| `NativeLoopFrameStates`、`NativeLoopRegisterFrameProof`、`NativeLoopAccessFrameProof`、`NativeLoopMemoryFrameProof`、`NativeLoopScalarProgressProof`、`NativeLoopProgressProof`、`NativeRunFrameProof` | 从真实循环读取、FMA、指针更新和输出存储证明：任意有限步数在原表和扩表上产生完全相同的 MachineState，包括 fault。 |
| `NativeCandidateFrameProof`、`NativeGraphSourceFrameProof`、`NativeAccessFrameProof`、`NativeCompletionFrameProof`、`NativeMemoryRegimeFrameProof` | 保持程序事件与 Complete；分类实际扩表图的全部访存，推导参数未写、API 完成 cause 和 noMixed。 |
| `NativeDataAccessFrameProof`、`NativeInputFrameProof`、`NativeHistoryFrameProof`、`NativeOutputInventoryFrameProof`、`NativeOutputCorrectnessFrameProof`、`NativeCorrectnessFrameProof` | 在实际扩表候选自己的 Consistent 见证中确定输入、累加、唯一输出写入和 Observer 结果，得到原 Post。 |
| `NativeWitnessInventoryFrameProof`、`NativeWitnessGraphFrameProof`、`NativeWitnessOrderFrameProof`、`NativeWitnessReadFrameProof`、`NativeWitnessOutputFrameProof`、`NativeWitnessPayloadFrameProof`、`NativeNonvacuityFrameProof` | 复用原实际 Oracle/步数，保留额外参数别名、输出尾部和其他分配的全部 Observer 字节，组装同一候选的完整22项约束。 |

## 2. Mathematical Specification

C 等于完整矩阵乘积；K=0 时写出零，越界线程退出。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

二维 grid 和二维 CTA；A/B/C 行主序、f32；入口参数共 36 字节。


[kernel.ptx](kernel.ptx) 是独立重建的 42 条指令标量矩阵乘。每个线程根据二维 CTA/线程坐标计算一个 C 元素，沿完整 K 维逐项读取 A、B 并累加：

\[
C_{r,c}=\sum_{j=0}^{K-1}A_{r,j}B_{j,c}.
\]

A、B、C 均按行存储，使用 f32 符号字节；公共模型采用实数算术。越界线程执行原退出分支；K=0 时保留零累加器并写回。

### 数据和入口参数

[Kernel.lean](Kernel.lean) 保留原 Pre/Post。Pre 包括二维线程覆盖、索引不溢出、缓冲区对齐/不溢出/不重叠，以及参数和输入矩阵字节；输出和无关内存初值任意。

六条 ld.param 读取 A/B/C 三个 64 位指针和 M/N/K 三个 32 位维度，字节偏移为 0、8、16、24、28、32。参数由固定启动映像直接解码，保留实际读取事件和指令时钟，不查询或消耗 Oracle。后续第 j 轮的两个普通输入读取使用查询 2j、2j+1。

### 可选原生输入

NativeInputProof 从上述六个实际 little-endian 参数字构造36字节缓冲区。NativeMemoryProof 接收 A 的 M×K 个和 B 的 K×N 个实际 binary32 字，经原 layout 写入同一 I。C、参数区未使用的 padding 及其他字节保持任意 base；没有预填输出。有限浮点值由实际字节解码确定，普通矩阵读取仍使用原 Oracle。

LayoutConditions 仅收集原 Pre 的非数据字段；空缓冲区原有的对齐和不重叠例外保留。NativeMatrixProof 将每个实际标量字节对应到原 matrixByte，原 Pre 的 parameterBytes/inputA/inputB 则由这些输入构造推导。一般证明不增加 M/N/K 的正数条件，K=0 的两块输入为空仍走原源码的零累加路径。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

C 等于完整矩阵乘积；K=0 时写出零，越界线程退出。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 检查 PTX 解码、参数布局、统一准入及 Pre 可满足性，包括单独的 K=0 实例。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明实际参数前缀。ParameterArgument 记录类型与字节编码；ThreadData.LaunchArguments 记录实际读取值和固定启动参数的对应。
3. [Proof.lean](Proof.lean) 从任意有限完成执行提取二维索引、边界分支、完整循环历史和最终写入。循环历史中的每轮数据来自实际公共解释器。
4. [CorrectnessProof.lean](CorrectnessProof.lean) 在同一执行图上推出公共内存规则的全局 mixed-size guard，连接每次实际输入读取与原始矩阵字节。对实际累加历史归纳，得到完整 K 维部分和；输出覆盖、唯一写入和 Observer 规则进一步确定 C 的所有字节，得到 universal_correctness。
5. [NonvacuityProof.lean](NonvacuityProof.lean) 为每个原 Pre 构造实际执行。其 Oracle 只提供普通矩阵读取，入口参数由固定字节独立读取。再验证同一图上的全部 22 项组件约束及完成性，得到 joint_nonvacuity。
6. 可选原生入口由 NativeInputProof → NativeMatrixProof → NativeMemoryProof 连接：参数和实际矩阵字节导出同一原 Pre，随后复用步骤4–5。原实数矩阵规约及证明域不变；原生接口处理可由有限 binary32 表示的输入。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `ScalarMatmul.universal_correctness`。扩表入口的 `NativeFrame.universal_correctness` 保留所有实际额外 Observer，在同一原始 Pre 下重新应用公共读源/因果法则；没有假定旧观察图 Consistent。

## 8. Non-vacuity Proof

`ScalarMatmul.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。`NativeFrame.joint_nonvacuity` 对任意合法兼容有限扩表保留同样的逐 Pre 结论。

## 9. Satisfiability of Preconditions

`ScalarMatmul.pre_satisfiable、ScalarMatmul.zero_inner_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

原来的 Proof、CorrectnessProof、NonvacuityProof 三个检查入口完整保留；另加 Certificate 汇集原生结论。native_correctness_and_nonvacuity 对任意原合法布局和实际有限输入给出同一源启动、原 Pre、全称 Post 和同候选 Consistent/Complete。native_pre_satisfiable 与 native_zero_inner_pre_satisfiable 独立构造实际源码启动及原 Pre，分别覆盖正常维度和 K=0；它们不依赖正确性或非空洞性定理。

`NativeAllocation.extended_zero_pre_instance` 还独立构造任意原合法布局（含 K=0 和空数组）的实际零字节输入及原 Pre，不调用正确性或非空洞性定理。扩表闭环及源码依赖见 [扩表证书](../../References/scalarmatmul-native-allocation-certificate-check.json)。

最终定理及证明依赖由 [当前证书](../../References/scalarmatmul-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/ScalarMatmul/Proof.lean、Kernels/ScalarMatmul/CorrectnessProof.lean、Kernels/ScalarMatmul/NonvacuityProof.lean`；完整证明仍由 Lean 检查。

- `ScalarMatmul.universal_correctness`
- `ScalarMatmul.joint_nonvacuity`
- `ScalarMatmul.pre_satisfiable`
- `ScalarMatmul.zero_inner_pre_satisfiable`
- `ScalarMatmul.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。

可选原生输入证明不把精确实数运算改成 IEEE 运算，也不认证 CUDA 驱动提供的分配/relocation 来源。非有限字和未支持编码仍由公共输入接口拒绝；原始任意实数 Pre/Post 没有因此缩小。
