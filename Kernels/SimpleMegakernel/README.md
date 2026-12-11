# SimpleMegakernel

## 1. Kernel Overview

两个 CTA 各执行一次 counter 原子加一，按返回 ticket 分支写入 x=1 或 y=2。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [NativeInputProof.lean](NativeInputProof.lean) | 将三个真实64位 host 指针的字节包连接原参数映像与同一源启动。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 将设备 counter 的四个零初始化字节经原 layout 写入 I，从实际输入推出原 Pre，再复用原正确性和非空洞性；检查状态见 validation.json。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 从 counter/x/y 的三个4字节分配视图及24字节参数视图构造、检查布局；接入实际字节入口、原正确性及同候选非空洞性，另给出独立 Pre 实例。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |
| [audit.py](audit.py) | 执行 SimpleMegakernel 源码/论文对应与具体启动审计。 |
| [paper_audit.json](paper_audit.json) | 源码摘要及具体启动检查结果；不是通用全称证明。 |
| [PAPER_AUDIT.md](PAPER_AUDIT.md) | 解释原子 ticket 程序与论文结果的对应和审计范围。 |
| [paper_reference.json](paper_reference.json) | 论文示例的引用与比较资料。 |
| [source.json](source.json) | 本目录源程序的结构化资料。 |
| [CoherenceCorrespondence.lean](CoherenceCorrespondence.lean) | 为本 Kernel 建立当前读源、读值或 coherence 表达的对应，具体量化范围见文件。 |

### 任意合法兼容扩表的证明文件

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeRunFrameStates](NativeRunFrameStates.lean)、[NativeRunFrameProof](NativeRunFrameProof.lean) | 对实际程序的可达状态分类，包括任意ticket、两个job、no-job分支及错误停机；从原Pre证明任意Oracle/有限步数下的完整MachineState等价。 |
| [NativeCandidateFrameProof](NativeCandidateFrameProof.lean) | 保留同Oracle/步数的候选、Complete与程序事件；连接实际cell/参数访存的物理字节关系和完成轨迹。 |
| [NativeGraphFrameProof](NativeGraphFrameProof.lean) | 保留全部额外Observer，从实际写入/退出/API完成推出Observer因果边、参数未写及原mixed-size保护；允许额外global视图别名到参数物理区。 |
| [NativeCounterFrameProof](NativeCounterFrameProof.lean)、[NativeCounterOrderFrameProof](NativeCounterOrderFrameProof.lean) | 在扩表图的同一统一见证下恢复counter RMW，使用原coherence/atomicity等法则推导ticket为0/1及最终counter=2。 |
| [NativeCorrectnessFrameProof](NativeCorrectnessFrameProof.lean) | 由实际ticket和分支写入证明两个job各执行一次，再由公共Observer规则得到原Post。 |
| [NativeWitnessFrameProof](NativeWitnessFrameProof.lean)、[NativeWitnessPayloadFrameProof](NativeWitnessPayloadFrameProof.lean) | 原可执行Oracle/步数在扩表后的真实事件、程序点及写入分类；每个新增Observer字节由实际最终写入或未写W0支持，超出三个4B单元的物理偏移仍保留初值。 |
| [NativeWitnessMemoryFrameProof](NativeWitnessMemoryFrameProof.lean)、[NativeWitnessOrderFrameProof](NativeWitnessOrderFrameProof.lean)、[NativeWitnessAtomicityFrameProof](NativeWitnessAtomicityFrameProof.lean) | 对counter的两次真实RMW构造逐字节rank/co与实际读源，证明通信/因果、SingleCopy和RMWAtomicity；没有将counter当作单写者。 |
| [NativeNonvacuityFrameProof](NativeNonvacuityFrameProof.lean) | 在同一个扩表候选中验证原全部22项CandidateConstraints和Complete，组合全称正确性与逐原Pre联合非空洞性。 |
| [NativeAllocationCertificate](NativeAllocationCertificate.lean) | 从实际检查通过的有限表生成完整Observer域，连接任意合法兼容额外视图、实际host/counter初始化、独立原Pre、全称Post和同候选合法完成见证。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`SourceLaunchProof.lean` 看原结论，再由 `NativeMemoryProof.lean` 看原生输入桥、`NativeAllocationProof.lean` 看分配表如何构造该入口的布局 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

counter=2、x=1、y=2；两个合法原子顺序都被全称结论覆盖。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

两个 CTA，每个 CTA 一个线程；counter/x/y 为互不重叠的 32 位单元，入口参数共 24 字节。


本例对应论文 §4.2 的 simple megakernel，使用本目录的独立 PTX 重建。两个 CTA 各有一个线程，共享 counter、x、y 三个 32 位单元。每个线程原子执行 counter += 1，返回的旧值作为 ticket：ticket=0 时写 x=1，ticket=1 时写 y=2。

Pre 要求 counter 初值为 0、三个单元对齐、互不重叠且地址不溢出，并指定入口参数字节。Post 为 counter=2、x=1、y=2。

`NativeAllocation.regions` 给出任意原参数地址上的三个 global 视图和一个参数视图。`checked_memory_matches` 从原 noWrap/disjoint 推导全部范围、位宽、兼容性检查成功，并证明查表布局与原 `memory p` 逐地址相同；不要求调用者额外提供布局函数。随后 `NativeAllocation.decode` 读取真实 host 指针及 counter 零字节，输出单元仍保留任意初始字节。这不是 CUDA 驱动分配或重定位来源的认证。

### 程序与固定参数

[kernel.ptx](kernel.ptx) 有 15 条静态指令，包含三条 ld.param、一条带 gpu scope 的 relaxed 原子加法、ticket 分支、两个写回分支及退出。[Kernel.lean](Kernel.lean) 给出同一程序及完整字节规约。

入口读取 counter/x/y 三个 64 位指针，固定参数映像共 24 字节，偏移为 0、8、16。三次实际读取保留事件、PC 和指令时钟，不查询或消耗 Oracle。原子操作是每个线程的查询 0；它的返回值仍由公共 RMW 与内存一致性规则约束。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

counter=2、x=1、y=2；两个合法原子顺序都被全称结论覆盖。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 检查源程序解码、统一准入和参数访问，证明 Pre 可满足。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明三条实际 ld.param 直接读取固定启动指针。
3. [Proof.lean](Proof.lean) 从任意完成执行提取参数前缀、RMW 和实际分支轨迹。ThreadData.matchesLaunchAndQueries 记录固定指针及真正的原子查询。
4. 在同一图和一致性见证上证明全局 mixed-size guard。参数区无执行写入，普通/RMW 访问都是对齐的 4 字节访问。
5. 利用初始 counter=0、RMW 原子性和 coherence 确定两个实际 ticket 为 0、1，进而确定两个写回分支。完成同步和 Observer 规则连接 counter、x、y 的最终字节，得到 universal_correctness。
6. 为每个原 Pre 构造实际完成执行：两个 CTA 的原子查询分别返回 0 和 1，同时构造 RF、coherence 和其他必要组件见证。joint_nonvacuity 验证这个同一执行满足公共 Consistent、Complete 及 Post。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `SimpleMegakernel.Unified.universal_correctness`。

[CoherenceCorrespondence.lean](CoherenceCorrespondence.lean)从任意完成执行的原事件清单取得 generic 标记，并复用原 complete_no_mixed_size_race，消解公共联合比较中的形状/适用条件。对同一个 CandidateConstraints 见证，读源、读值与 coherence-race 均满足操作投影比较；不增加 Pre 或选择另一组有利的 rf/co。完整 ISA 行为包含关系仍需独立审核。

## 8. Non-vacuity Proof

`SimpleMegakernel.Unified.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`SimpleMegakernel.Unified.pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/simplemegakernel-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/SimpleMegakernel/Proof.lean`；完整证明仍由 Lean 检查。

- `SimpleMegakernel.Unified.universal_correctness`
- `SimpleMegakernel.Unified.joint_nonvacuity`
- `SimpleMegakernel.Unified.pre_satisfiable`
- `SimpleMegakernel.Unified.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。

原生输入桥由 [NativeMemoryProof.lean](NativeMemoryProof.lean) 复用公共 native 参数/设备输入接口：三个指针来自实际 host 字节，counter 的四个初始零字节经原 global layout 写入，x/y 的其余初值保持任意 base。原 noWrap/aligned/disjoint 仍是分配条件，未用输入预设 ticket 或最终输出。原子两种执行顺序与原 Pre/Post 保持；新增原生入口的专项 Lean 检查已通过，[源码绑定记录](../../References/simplemegakernel-native-memory-check.json) 列明完整依赖；全项目整合仍以 validation.json 的范围和 pending 标志为准。

扩表最终入口为 `NativeAllocation.extra_allocations_certified_native_inputs`：额外视图通过范围、位宽和原/新交叉兼容检查；初始化仍只读取实际24字节参数和counter输入，其他初值任意保留。该定理不增添原Pre字段，不预设正确ticket、noMixed或期望Oracle。完整有限Observer域由实际表生成，物理别名去重而不排除；驱动allocator、通用指针重定位和跨启动释放重用仍未认证。来源与检查范围见 [NATIVE_ALLOCATIONS](../../Docs/NATIVE_ALLOCATIONS.md#simplemegakernel-的扩表完整证书)。
