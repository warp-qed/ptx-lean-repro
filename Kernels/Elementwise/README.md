# Elementwise

## 1. Kernel Overview

有效线程计算 y[i]=α·x[i]+β，越界线程退出。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [Certificate.lean](Certificate.lean) | 集中导出最终结论并检查其公理依赖；阅读最终结果从这里开始。 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 从任意满足 Consistent/Complete 的实际执行推导 Post。 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 对原 Pre 构造同一个满足 Consistent 和 Complete 的候选。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [LaunchArgumentsProof.lean](LaunchArgumentsProof.lean) | 从原 Pre 的参数字节得到实际参数解码值。 |
| [NativeInputProof.lean](NativeInputProof.lean) | 将实际28字节 host 参数接到原参数映像；alpha/beta 从各自有限 binary32 字节解码。 |
| [NativeMemoryProof.lean](NativeMemoryProof.lean) | 将任意长度的实际 X 字节经原 layout 写入 I，推导原 Pre，并闭环原正确性、联合非空洞性和原生 Pre 实例。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 由本 Kernel 的有限分配视图构造并检查公共内存布局，证明等于原布局；连接实际 host/device 字节，保持原 Pre 下全称正确性、联合非空洞性及独立 Pre 可满足性。 |
| [NativeAllocationFrameProof.lean](NativeAllocationFrameProof.lean) | 合法兼容扩表保持整个实际输入初始化和原 Pre，包括 N=0。 |
| [NativeRunFrameStates.lean](NativeRunFrameStates.lean)、[NativeRunFrameProof.lean](NativeRunFrameProof.lean) | 对实际解释器可达状态分类，证明任意 Oracle/步数下原布局与扩表布局的完整 MachineState 相同，包括错误停机。 |
| [NativeCandidateFrameProof.lean](NativeCandidateFrameProof.lean)、[NativeGraphSourceFrameProof.lean](NativeGraphSourceFrameProof.lean)、[NativeAccessFrameProof.lean](NativeAccessFrameProof.lean)、[NativeCompletionFrameProof.lean](NativeCompletionFrameProof.lean) | 连接实际候选、程序事件、逐字节物理访问及真实退出/API完成关系；保留新增 Observer。 |
| [NativeMemoryRegimeFrameProof.lean](NativeMemoryRegimeFrameProof.lean)、[NativeInputCorrectnessFrameProof.lean](NativeInputCorrectnessFrameProof.lean)、[NativeCorrectnessFrameProof.lean](NativeCorrectnessFrameProof.lean) | 从扩表实际事件推出原 noMixed 与输入未 taint，再使用同一 Consistent 见证证明原 Post。 |
| [NativeWitnessInventoryFrameProof.lean](NativeWitnessInventoryFrameProof.lean)、[NativeWitnessGraphFrameProof.lean](NativeWitnessGraphFrameProof.lean)、[NativeWitnessOrderFrameProof.lean](NativeWitnessOrderFrameProof.lean)、[NativeWitnessOutputFrameProof.lean](NativeWitnessOutputFrameProof.lean)、[NativeWitnessPayloadFrameProof.lean](NativeWitnessPayloadFrameProof.lean)、[NativeNonvacuityFrameProof.lean](NativeNonvacuityFrameProof.lean) | 用实际程序构造一个满足原全部22项约束且完成的候选，检查每个程序读取和全部新增 Observer 的读源/读值。 |
| [NativeAllocationCertificate.lean](NativeAllocationCertificate.lean) | 扩表证书入口：实际有限表检查和完整 Observer 域、原生输入初始化、全称原 Post、同候选联合非空洞性及独立 Pre 实例。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。扩表证明从 `NativeAllocationCertificate.lean` 的最终结论回查，依次阅读初始化、运行对应、实际图上的正确性及存在性四组。

## 2. Mathematical Specification

每个有效输出字节编码相应仿射映射结果。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

一维 grid，每个有效线程负责一个元素；固定 host 参数与普通 X/Y 数据区分开。


[kernel.ptx](kernel.ptx) 的 18 条指令计算 \(Y_i=\alpha X_i+\beta\)。线程索引为 blockIdx.x * blockDim.x + threadIdx.x；越界线程走原退出分支。输入、输出按 f32 符号字节存储，算术遵循公共模型的实数抽象。

### 固定启动参数

五条实际 ld.param 读取 X/Y 两个 64 位指针、32 位 N、f32 alpha/beta，偏移为 0、8、16、20、24，共 28 字节。

alpha/beta 保持任意实数。原 Pre 已规定初始参数区的这些字节，因此 [Kernel.lean](Kernel.lean) 用本次初始内存中 allocation 2 的 28 字节构造固定启动映像。该映像在执行开始前固定；后续读写事件不会修改它。参数解码不查询或消耗 Oracle，缺失/非法字节报错。每条读取的事件、PC 和指令时钟保留。唯一普通输入读取使用每个线程的查询 0。

Pre/Post 原样保留：覆盖和索引不溢出、对齐/不溢出/不重叠，以及参数和 X 的字节约束；Post 要求 Y 的每个字节是上述仿射变换结果。

### 可选原生字节入口

NativeInputProof 接收 X/Y 指针、N、alpha/beta 的实际 little-endian host 字节。两个浮点参数由源码声明的 f32 类型转换为原模型实数片段。NativeMemoryProof 按 X 指针及原 layout 初始化恰好 N 个实际 binary32 输入；N=0 使用空 buffer 和空字段列表。未提供的 Y 和其他字节保留任意 base，不预置输出。

值由实际有限浮点字节解码确定，不作为数据 Oracle 或预期输出传入。原始证明仍量化任意实数输入，原 Pre/Post 保持；此接口建立有限原生输入到该抽象的桥接，不认证 IEEE 运算误差或 CUDA 驱动分配来源。

[NativeAllocationProof.lean](NativeAllocationProof.lean) 的 `checkedMemory` 不要求调用者直接传入布局函数，而是检查本目录的输入、输出与参数分配视图。`layout_matches` 对任意原始合法指针证明查表布局等于原布局，`correctness_and_nonvacuity` 复用同一公共模型的原结论，`pre_satisfiable` 单独构造合法入口，不调用最终正确性或非空洞性定理。 N=0 仍使用空视图，未增加正尺寸条件。 真实驱动如何产生 allocation 身份、指针与地址窗口仍是未认证边界；具体字段和拒绝条件见 [NATIVE_ALLOCATIONS](../../Docs/NATIVE_ALLOCATIONS.md)。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

每个有效输出字节编码相应仿射映射结果。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 检查 PTX、参数布局、统一准入及任意 alpha/beta 下的 Pre 可满足性。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 从实际解释器的成功参数读取推出固定映像来源及逐字节关系。argumentSource/parameterValueSource 是实际字节解码等式，不是 Oracle 答案或新的一致性条件。
3. [LaunchArgumentsProof.lean](LaunchArgumentsProof.lean) 从原 Pre 的参数字节构造全部五个参数的实际解码证明，包括任意 alpha/beta 和零值。它复用公共整数/实数参数编解码证明。
4. [Proof.lean](Proof.lean) 从任意完成执行提取完整实际轨迹，覆盖越界退出及正常读入、FMA、写回路径。
5. [CorrectnessProof.lean](CorrectnessProof.lean) 由固定映像确定参数，再用同一图上的公共内存规则确定 X 的读取值和 Y 的最终 Observer 字节，得到 universal_correctness。
6. [NonvacuityProof.lean](NonvacuityProof.lean) 对每个原 Pre 构造真实执行。Oracle 只提供普通 X 读取；参数由固定字节读取。再证明同一图上的全部 22 项组件和完成性，得到 joint_nonvacuity。
7. [NativeInputProof.lean](NativeInputProof.lean) 和 [NativeMemoryProof.lean](NativeMemoryProof.lean) 先归一化可选原生入口的参数和 X，从原几何/分配条件推导原 Pre，再复用步骤5–6；没有新增数据或输出 Oracle 假设。

[Certificate.lean](Certificate.lean) 同时检查上述全称正确性、逐 Pre 联合非空洞性及独立 Pre 可满足性。公理依赖仅为 propext、Classical.choice、Quot.sound。源码哈希及检查范围见 [验证记录](../../References/elementwise-direct-parameter-check.json)；完整论文模型与 ISA 语义对应仍由项目总状态另行记录。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `Elementwise.universal_correctness`。

### 7.7 Compatible Allocation Extensions

`NativeAllocationCertificate.checked_extension_certificates` 接受实际成功的有限分配表和 `NativeMemoryExtends`，由该表生成整个合法 Observer 域，再在扩表图本身证明原 Post。`extra_allocations_certified_native_inputs` 将实际 X 字节初始化连接到该结论；N=0、任意有限输入、任意 alpha/beta 的原实数证明及未提供初始字节均保留。

证明先由原 Pre 排除扩表启用额外程序行为，得到任意 Oracle/有限步数的完整状态对应；再从实际参数/输入/输出事件及 API 完成推出原 noMixed、输入未 taint 和输出读源。新增 global 视图可以兼容地别名到参数物理区，也可以覆盖 Y 尾部；没有假设所有观察字节都在原输出范围内。运行等价没有被误用为整个事件图等价或 Consistent 自动保持。

## 8. Non-vacuity Proof

`Elementwise.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

`NativeFrame.joint_nonvacuity` 对每个原 Pre 和任意合法兼容扩表构造同一个完整候选。全部 Observer 字节分别来自实际输出写入或无写入字节的 W0，包括参数物理别名和未写的 Y 尾部；不将这些值加入全称证明的 Oracle 前提。

## 9. Satisfiability of Preconditions

`Elementwise.pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

扩表入口另有 `NativeAllocation.extended_pre_satisfiable`，直接从实际零值输入、合法额外分配和初始化保持推出原 Pre，不调用最终正确性或联合非空洞性定理。

## 10. Validation Results

原生入口另有 Elementwise.NativeMemory.native_correctness_and_nonvacuity 与 native_pre_satisfiable，后者给出实际零值输入、合法布局及同候选 Consistent/Complete。一般原生入口的全称证明不局限于此实例。

最终定理及证明依赖由 [当前证书](../../References/elementwise-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/Elementwise/Certificate.lean`；扩表入口为 [NativeAllocationCertificate.lean](NativeAllocationCertificate.lean)，完整源码闭包见 [扩表验证记录](../../References/elementwise-native-allocation-certificate-check.json)。二者均由项目 Audit 接入；完整证明仍由 Lean 检查。

- `Elementwise.universal_correctness`
- `Elementwise.joint_nonvacuity`
- `Elementwise.pre_satisfiable`
- `Elementwise.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。扩表证书不认证驱动 allocator、指针重定位或跨启动释放重用。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
