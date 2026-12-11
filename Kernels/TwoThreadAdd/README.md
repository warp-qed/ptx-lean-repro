# TwoThreadAdd

## 1. Kernel Overview

两个线程分别计算 32 位模加法 C[t]=A[t]+B[t]，t∈{0,1}。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |
| [NativeInputProof.lean](NativeInputProof.lean) | 把实际 host 参数字节连接到同一 Kernel 启动及原规约。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 把实际 A/B buffer 字节连接到原初始内存及三项证明义务。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 由本 Kernel 的有限分配视图构造并检查公共内存布局，证明等于原布局；连接实际 host/device 字节，保持原 Pre 下全称正确性、联合非空洞性及独立 Pre 可满足性。 |
| [NativeAllocationFrameProof.lean](NativeAllocationFrameProof.lean) | 从任意合法兼容额外视图的实际检查推出原输入初始化和原Pre保持；完整执行和最终证书由下列文件继续连接。 |
| [NativeRunFrameProof.lean](NativeRunFrameProof.lean) | 从原程序/原Pre推导全部可达前缀，对任意Oracle和步数证明扩表前后完整状态、Complete与程序事件一致，并比较原输出的Observer字节；最终扩表证书见NativeAllocationCertificate。 |
| [NativeGraphFrameProof.lean](NativeGraphFrameProof.lean) | 对保留所有额外Observer的真实图证明访存/写入来源、参数未写和完整noMixedSizeRace；允许额外global视图别名到参数物理区。 |
| [NativeCorrectnessFrameProof.lean](NativeCorrectnessFrameProof.lean) | 在扩表后的统一Consistent/Complete下，从真实读源与内存法则推导原输入值及原Post，不假定原图Consistent可直接迁移。 |
| [NativeWitnessFrameProof.lean](NativeWitnessFrameProof.lean) | 使用原Oracle/步数构造真实扩表候选，证明事件归属、程序点唯一性、完成边和实际写入分类。 |
| [NativeNonvacuityFrameProof.lean](NativeNonvacuityFrameProof.lean) | 任意完整有限观察域下逐字节证明实际读值来源，组合公共IndependentWriterWitness得到同一候选的全部22项约束和Complete。 |
| [NativeAllocationCertificate.lean](NativeAllocationCertificate.lean) | 从实际检查通过的有限表构造完整观察域，连接任意合法兼容扩表、原生输入初始化、原Pre、全称Post及同候选联合非空洞性。 |
| [NativeGenericInputProof.lean](NativeGenericInputProof.lean) | 为本 Kernel 的 generic 指针输入建立解析、原 Pre 和原证书连接。 |
| [RaceCorrespondence.lean](RaceCorrespondence.lean) | 从本 Kernel 的实际轨迹建立当前 race/taint 表达的比较。 |
| [CoherenceCorrespondence.lean](CoherenceCorrespondence.lean) | 为本 Kernel 建立当前读源、读值或 coherence 表达的对应，具体量化范围见文件。 |
| [NativeABI/](NativeABI/README.md) | 本 PTX 的参数布局编译参考；只说明这份实际输出，不是通用 ABI 定理。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

输出字节等于两个实际输入的 32 位模加结果。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

一个 CTA、两个线程；A/B/C 各 8 字节，入口参数共 24 字节。


一个 CTA 中的两个线程分别计算 \(C[t]=A[t]+B[t]\)，其中 \(t\in\{0,1\}\)，加法为 32 位模加法。每个线程读两个 4 字节输入，写一个 4 字节输出。

### 源码与启动输入

[kernel.ptx](kernel.ptx) 有 13 条指令。[Kernel.lean](Kernel.lean) 定义同一程序、字节布局及 Pre/Post。入口三条 ld.param 读取 A/B/C 三个 64 位指针，参数映像共 24 字节，偏移依次为 0、8、16。

参数字节来自固定启动数据，读取不查询或消耗 Oracle，真实读取事件及指令时钟保留。普通全局读取仍使用 Oracle；每个线程的查询 0 和 1 分别对应其 A、B 读取。程序随后根据 tid.x 计算字节偏移 4t，并完成加法、写回和退出。

Pre 约束三个 8 字节缓冲区不重叠、地址对齐且不溢出，指定参数区和两个输入数组的字节。输出及无关字节的初值任意。Post 要求 C 的每个字节对应上述 32 位加法结果。

### 原生参数字节入口

[NativeInputProof.lean](NativeInputProof.lean)通过通用 [NativeParameters](../../Frontend/NativeParameters.lean) 将三个指针的24个 little-endian host 字节连接到同一启动，并保持原 Pre 下的正确性、联合非空洞性及 Pre 可满足性。它没有替换原逻辑输入映像或运行语义。当前是否已检查通过以 [validation.json](../../validation.json) 为准。

[NativeMemoryProof.lean](NativeMemoryProof.lean)把两组任意32位输入转换为各8字节的实际 buffer，交由通用 NativeMemory 按原 global 布局构造 A/B 初值。参数物理区单独来自同一24字节 host 输入，不预先提供 A/B 或输出；其他初值任意保留。证明在原 noWrap/aligned/disjoint 下得到原 Pre，再组合原全称正确性、逐输入同候选联合非空洞性，以及独立合法布局实例。该文件是本 Kernel 的布局桥接；驱动 generic 指针映射及所有设备 ABI 未因此认证。

[NativeGenericInputProof.lean](NativeGenericInputProof.lean)将同一 A/B buffer 的地址明确作为 generic 指针，调用公共 NativeGenericLaunch。对任意原 noWrap/aligned/disjoint，先证明所有已启动线程与输入字节均解析为原 global 地址且不是参数别名，再得到原 kernel 与原 Pre。generic_correctness_and_nonvacuity 保留原全称正确性及同候选 Consistent/Complete；generic_pre_satisfiable 保证任意输入存在合法启动。本 Kernel 的窗口表为空，驱动如何提供实际窗口及分配仍未认证。

[NativeABI](NativeABI/README.md)保存当前 PTX 在已有 CUDA13.2 ptxas/sm_80 下的参数元数据：每项8字节，偏移0/8/16，总长24。只做编译与 ELF 检查，无 GPU 执行；不宣称所有驱动/编译器布局相同。

[NativeAllocationProof.lean](NativeAllocationProof.lean) 的 `checkedMemory` 不要求调用者直接传入布局函数，而是检查本目录的输入、输出与参数分配视图。`layout_matches` 对任意原始合法指针证明查表布局等于原布局，`correctness_and_nonvacuity` 复用同一公共模型的原结论，`pre_satisfiable` 单独构造合法入口，不调用最终正确性或非空洞性定理。 真实驱动如何产生 allocation 身份、指针与地址窗口仍是未认证边界；具体字段和拒绝条件见 [NATIVE_ALLOCATIONS](../../Docs/NATIVE_ALLOCATIONS.md)。

扩表入口见 [NativeAllocationCertificate](NativeAllocationCertificate.lean)：`extra_allocations_certified_native_inputs` 对任意检查通过且与原表兼容的额外视图，保留整个实际初始化和原Pre，再证明所有统一Consistent/Complete执行满足原Post，并构造同一个合法完成候选。观察域来自实际有限表，涵盖所有global物理字节并去重别名；额外字节未被程序写入时，存在性见证的读取载荷由原初始值证明。此处不声称任意不同布局可重定位，也不认证驱动allocator或跨启动释放/重用。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

输出字节等于两个实际输入的 32 位模加结果。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 检查 PTX 解码、统一准入、参数地址/访问合法性，并证明任意两个输入数组都有满足 Pre 的启动实例。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 用公共参数解码规则证明三次实际 ld.param 读取固定指针，对任意 Oracle 成立。缺失或非法参数没有 Oracle 回退。
3. [Proof.lean](Proof.lean) 从任意有限完成执行提取完整轨迹。ThreadData.matchesLaunchAndQueries 分别记录已经读出的启动指针和两次普通内存查询，不包含参数 Oracle 答案。
4. 对参数区证明无写入；对普通访问证明大小为 4 且对齐，从实际事件推出公共内存规则的全局 mixed-size guard。再通过同一图上的内存规则、Pre 的不重叠条件及字节编码确定输入值。
5. 证明每个输出字节的实际写入及其到 Observer 的顺序关系，得到 universal_correctness。
6. 构造每个线程的两个真实输入读取答案及同一图上的全部组件见证，得到 joint_nonvacuity。它量化每个满足原 Pre 的启动；pre_satisfiable 独立保证 Pre 本身有实例。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `TwoThreadAdd.Unified.universal_correctness`。

[RaceCorrespondence.lean](RaceCorrespondence.lean)另从任意完成执行的原轨迹推出 plain 事件与 generic 访存清单，复用公共普通访存范围的 cause 转移证明，得到任意关系/协议见证下的字节 taint 与操作投影 taint 双向对应。这一语义审核不依赖 Pre 或 Consistent，不替代原正确性/联合非空洞性证明，也不认证带范围 proxy 的完整内存模型。

[CoherenceCorrespondence.lean](CoherenceCorrespondence.lean)从任意完成执行的原事件清单取得 generic 标记，并复用原 complete_no_mixed_size_race，消解公共联合比较中的形状/适用条件。对同一个 CandidateConstraints 见证，读源、读值与 coherence-race 均满足操作投影比较；不增加 Pre 或选择另一组有利的 rf/co。完整 ISA 行为包含关系仍需独立审核。

## 8. Non-vacuity Proof

`TwoThreadAdd.Unified.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`TwoThreadAdd.Unified.pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/twothreadadd-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/TwoThreadAdd/Proof.lean`；完整证明仍由 Lean 检查。

- `TwoThreadAdd.Unified.universal_correctness`
- `TwoThreadAdd.Unified.joint_nonvacuity`
- `TwoThreadAdd.Unified.pre_satisfiable`
- `TwoThreadAdd.Unified.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
