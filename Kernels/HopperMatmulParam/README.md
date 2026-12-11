# HopperMatmulParam

## 1. Kernel Overview

本目录独立重建一个双缓冲 TMA / mbarrier / WGMMA 矩阵乘。128 个线程组成一个 warpgroup，线程 0 搬运数据，所有线程计算，最后每个线程写出 4 个输出元素。

这是按值描述符入口版本：MapA、MapB 各占 128 字节，C、T 为标量参数。[kernel.ptx](kernel.ptx) 共 68 条指令；作者的 98 条 Hopper PTX 和 Lean 源码尚未取得，本目录不声明源码相同。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [UniversalCorrectnessProof.lean](UniversalCorrectnessProof.lean) | 汇总任意合法完整执行的输出推导，给出全称正确性。 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 对原 Pre 构造同一个满足 Consistent 和 Complete 的候选。 |
| [PreProof.lean](PreProof.lean) | 证明原 Pre 有合法实例，排除前提不可满足。 |
| [CombinedProof.lean](CombinedProof.lean) | 组合全称正确性、逐 Pre 联合非空洞性和 Pre 可满足性结论。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 检查A/B/C、global参数别名、显式参数视图及4624字节shared区域，连接原类型化参数映像和原证书；不认证原生opaque描述符编码。 |
| [ProducerConsumerLayoutProof.lean](ProducerConsumerLayoutProof.lean) | 在原Pre和完整执行下，从真实WGMMA issue恢复A/B实际描述符，并复用公共布局桥接核对两套TMA缓冲的地址；不增加Pre或改变原输出证明。 |
| Witness*.lean（182 个；如 [WitnessFullMemoryProof.lean](WitnessFullMemoryProof.lean)、[WitnessMatrixExecutionProof.lean](WitnessMatrixExecutionProof.lean)、[WitnessExecutionProof.lean](WitnessExecutionProof.lean)） | 逐 Pre 联合非空洞性：构造执行、Oracle、事件来源、关系和协议见证；这些选择不作为全称正确性的假设。 |
| 布局、地址与坐标（26 个；如 [BarrierAddressProof.lean](BarrierAddressProof.lean)、[DescriptorAccessLayoutProof.lean](DescriptorAccessLayoutProof.lean)、[DescriptorProof.lean](DescriptorProof.lean)） | 定位线程/矩阵元素/字节，处理分配、地址范围、描述符或布局对应；采用本 Kernel 的具体配置。 |
| 复制与 shared 数据（86 个；如 [AllSourceTmaCompletionProof.lean](AllSourceTmaCompletionProof.lean)、[BulkIssueProjectionLoopProof.lean](BulkIssueProjectionLoopProof.lean)、[CopyWriteBaseProof.lean](CopyWriteBaseProof.lean)） | 分类实际复制/shared 访问，并证明数据来源、发布和缓冲区复用所需的性质。 |
| 参数与入口（7 个；如 [EntryFramesProof.lean](EntryFramesProof.lean)、[EntryProof.lean](EntryProof.lean)、[EntrySnapshotProof.lean](EntrySnapshotProof.lean)） | 传播固定入口值、初始化和启动条件；不创建另一套参数读取语义。 |
| barrier 与阶段同步（65 个；如 [AllBarrierGraphProof.lean](AllBarrierGraphProof.lean)、[ArrivalWaitPhaseOrderProof.lean](ArrivalWaitPhaseOrderProof.lean)、[BarrierArrivalOrderProof.lean](BarrierArrivalOrderProof.lean)） | 分析同步事件的编号、阶段和匹配，用于原公共协议约束。 |
| 矩阵和循环计算（36 个；如 [AccumulatorUseProof.lean](AccumulatorUseProof.lean)、[AllSourceMatrixDataProof.lean](AllSourceMatrixDataProof.lean)、[ComputeActualInputBindingProof.lean](ComputeActualInputBindingProof.lean)） | 在真实轨迹中追踪矩阵指令、循环不变量或部分和；每个文件的适用范围由其声明限定。 |
| 输出与 Observer（21 个；如 [EventOwnershipOutputProof.lean](EventOwnershipOutputProof.lean)、[GlobalStoreObserverOrderingProof.lean](GlobalStoreObserverOrderingProof.lean)、[GlobalWriteSourceProof.lean](GlobalWriteSourceProof.lean)） | 分析写入、frame、字节覆盖及最终观察；证明结论再由正确性入口组合。 |
| 输入与数学计算（14 个；如 [InputElementValueProof.lean](InputElementValueProof.lean)、[InputReadValueProof.lean](InputReadValueProof.lean)、[InputReadonlyProof.lean](InputReadonlyProof.lean)） | 恢复实际读取值或本 Kernel 的数学计算，所需来源条件仍来自原执行和内存模型。 |
| 轨迹、事件与关系（64 个；如 [CollectiveGenerationProof.lean](CollectiveGenerationProof.lean)、[CollectiveSourceOrderProof.lean](CollectiveSourceOrderProof.lean)、[ConsistentGroupProof.lean](ConsistentGroupProof.lean)） | 实际控制流、事件分类、关系或辅助不变量；通过 import 接入本目录的轨迹/正确性证明。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

[TensorMapArgumentsProof.lean](TensorMapArgumentsProof.lean) 构造本 Kernel 的 A/B 类型化 CUDA API 参数，从原 Pre 推出其转换为原 aMap/bMap，并证明设备参数别名的64字节对齐；它不处理原生128字节编码。详见 [参数接口](../../Docs/TENSOR_MAP_ARGUMENTS.md)。

## 2. Mathematical Specification

令 K=16T，计算

```text
A : 64 × K，f16，行主序
B : K × 8，f16，列主序
C : 64 × 8，f32
C[i,j] = Σ(k=0,…,K−1) A[i,k] × B[k,j]
```

数值沿用论文的精确实数抽象。[Kernel.lean](Kernel.lean) 定义原始 Pre/Post；[MatrixPrefixProductProof.lean](MatrixPrefixProductProof.lean) 把逐分块部分和连接到上述矩阵积。

## 3. PTX Implementation

线程 0 先预取分块 0、1。第 t 轮所有线程消费第 t mod 2 组 shared 缓冲：

1. 通过 acquiring mbarrier wait 等待当前分块的真实完成。
2. 执行 `wgmma.mma_async.m64n8k16`，累加到原寄存器。
3. 使用 commit、wait_group 0 和 CTA 屏障完成计算及缓冲消费。
4. 若 t+2<T，线程 0 向刚消费的缓冲搬入分块 t+2。

[SourceProof.lean](SourceProof.lean) 检查 PTX 与公共 program 的对应；[SourceLaunchProof.lean](SourceLaunchProof.lean) 的 `source_launch_decoded` 检查同一源码的启动解码。

## 4. Launch and Memory Layout

一个 CTA 内的 128 个线程参与同一 warpgroup。A/B 为 global 输入，C 为 global 输出；两套 shared 数据缓冲按分块奇偶复用，mbarrier 管理其阶段。实际 WGMMA descriptor、TMA shared 地址和 swizzle 对应由本目录的布局证明连接。

MapA/MapB 的地址来自真实 `cvta.param`。描述符内容从实际入口字节映像读取；[ParameterInputProof.lean](ParameterInputProof.lean) 逐片段恢复完整对象。generic/global 参数别名也读取同一固定输入，没有旧的 Oracle 描述符路径。普通矩阵数据仍经公共 Oracle 和内存模型处理。

## 5. Preconditions

`Pre p initial a b` 约束 T≥2、坐标范围、地址对齐和不回绕、分配不重叠、参数窗口及实际初始参数字节，以及 A/B 的矩阵输入映像。参数窗口最低覆盖 268 字节，允许合法 padding。

正确读取、未污染性、noMixedSizeRace、copy phase、输出正确性均不是额外 Pre 条件。精确字段以 [Kernel.lean](Kernel.lean) 为准。

## 6. Postconditions

`Post p a b e.observe` 要求同步后观察到的 C 的每个字节均为矩阵积的相应 f32 符号字节。观察值来自公共 Observer 事件，并非由 Post 计算器替代读取。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

[RawExecutionProof.lean](RawExecutionProof.lean) 的 `complete_raw_execution` 从任意满足原 Pre 的实际 Complete 运行恢复入口、预取、所有有限失败轮询、循环、回填、输出和 ret。给定 Complete 的轨迹分解与构造 Complete 执行分别证明。

### 7.2 Event Structure

[GraphMemoryRegimeProof.lean](GraphMemoryRegimeProof.lean) 分类同一执行图的所有访问；[NoMixedProof.lean](NoMixedProof.lean) 的 `complete_pre_no_mixed` 据此推出全局 noMixedSizeRace，继而启用原公共内存公理。访问列表的枚举顺序不作为跨线程顺序。

### 7.3 Relation Reasoning

实际 source 日志把每个 producer arrival、copy issue、copy complete-tx、consumer wait 和 WGMMA 绑定到同一轮循环及正确阶段。较早轮次的缓冲写入、当前写入、未来覆盖均通过原同步和 proxy 规则比较；相同地址或字节数本身不足以证明 phase 匹配。

### 7.4 Oracle Reasoning

[PrefillMatrixDataProof.lean](PrefillMatrixDataProof.lean)、[RefillMatrixDataProof.lean](RefillMatrixDataProof.lean) 和 source-copy 证明恢复实际搬运的 f16 矩阵字节。共享读取的当前来源及未污染性由实际因果关系推出，不要求调用者提供 correctOracle 或 untainted 假设。

### 7.5 Computational Correctness

原 WGMMA 寄存器和内存同步条件得到证明后，才应用公共的 guarded 矩阵计算规则。循环累加器逐轮等于矩阵部分和，最后由 `matrix_prefix_eq_product` 转为完整乘积。所有线程组、寄存器和 buffer 证明均来自同一次实际运行。

### 7.6 Observer Reasoning

每个 C 字节有一个实际输出存储。API 完成同步将存储置于 Observer 读取之前；原公共内存公理排除旧来源，ValueAgreement 给出存储值。[UniversalCorrectnessProof.lean](UniversalCorrectnessProof.lean) 的 `universal_correctness` 因此证明：

```text
∀ p profile initial a b,
  Pre p initial a b →
  ∀ e, Consistent e → Complete e → Post p a b (observe e)
```

此结论量化任意合法完整执行，不使用存在性证明所选的 Oracle 或 RF/co。

## 8. Non-vacuity Proof

[NonvacuityProof.lean](NonvacuityProof.lean) 的 `joint_nonvacuity` 对每个原 Pre 输入构造同一个实际候选，使完整公共 `Consistent` 和 `Complete` 同时成立。

证明从 [WitnessMatrixExecutionProof.lean](WitnessMatrixExecutionProof.lean) 的实际有限运行出发。矩阵输入、复制字节、WGMMA 寄存器结果和最终候选字节是这一存在性见证的选择；它们不限制全称正确性中的任意执行。

具体 RF/co 在实际事件上构造。辅助 clock key 仅用于证明这些关系满足原约束，不向模型添加 SC 调度或同步边。值证明分为三个穷尽的读取类别：

| 实际读取 | 证明依据 |
| --- | --- |
| 输入及参数 | [WitnessGraphInitialReadValueProof.lean](WitnessGraphInitialReadValueProof.lean)：实际执行读取初始字节，且无实际写入。 |
| shared WGMMA 输入 | [WitnessMemorySharedValueProof.lean](WitnessMemorySharedValueProof.lean)：每个读取均有真实 WGMMA 来源和输入 slot；当前 copy 的同字节写入值相等，因果区间确定具体 RF 来源。 |
| 输出 C 的 Observer | [WitnessMemoryOutputValueProof.lean](WitnessMemoryOutputValueProof.lean)：真实存储值等于矩阵积，API 可见性和唯一写入确定 RF 来源。 |

[WitnessFullMemoryProof.lean](WitnessFullMemoryProof.lean) 将这些结果组成原 ValueAgreement，再与已证明的其他内存公理和实际 CTA/mbarrier/TMA/WGMMA 协议组成全部 22 项 CandidateConstraints，最终得到 `matrix_observed_consistent`。不存在把完整一致性作为待假设前提的最终定理。

## 9. Satisfiability of Preconditions

[PreProof.lean](PreProof.lean) 的 `pre_satisfiable` 单独提供合法启动及输入，排除不可满足 Pre。它与“每个合法输入存在一致完整执行”是两个不同结果。

## 10. Validation Results

统一入口为 [Proof.lean](Proof.lean)，[CombinedProof.lean](CombinedProof.lean) 导出：

- `HopperMatmulParam.universal_correctness`
- `HopperMatmulParam.joint_nonvacuity`
- `HopperMatmulParam.pre_satisfiable`
- `HopperMatmulParam.correctness_and_nonvacuity`

已发布检查在项目隔离环境运行。允许的证明依赖仅为 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。具体检查时间、源码及传递依赖哈希见[当前证书](../../References/hopperparam-direct-parameter-check.json)和根目录 validation.json；未运行或失败的范围不计为通过。

## 11. Assumptions and Limitations

本目录完成的是当前统一公共模型下这一独立按值描述符变体的证明。仍需区分：

- 68 条独立重建源码与作者未公开的 98 条源码。
- 当前数学模型中的正确性与完整论文/ISA 语义覆盖审核。
- 符号 tensor-map 对象与 CUDA 原生描述符位编码的对应。
- 精确实数功能正确性与 IEEE 浮点误差、UB-freedom、编译器及硬件正确性。

完整论文模型和原生硬件对应的认证状态仍为未完成。全部 Kernel 专用证明保留在本目录，公共 PTX 语义没有为本 Kernel 增加专用接受条件。

[SequentialProtocolProof.lean](SequentialProtocolProof.lean)从原Pre和实际完整轨迹证明本阶段的固定入口描述符顺序协议，对所有incoming初始map和所有完整执行成立。EntryTensorMapsBase/Entry/LoopProof按原源程序传播来源；参数只读性由输出/shared与参数分配号区分推出。此项不新增多kernel正确性/非空洞性证书，可变global描述符缓存历史仍未实现。
