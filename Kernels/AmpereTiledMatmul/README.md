# AmpereTiledMatmul

## 1. Kernel Overview

warp 分块矩阵乘：cp.async 搬入共享内存，经 ldmatrix 与 mma.sync 累加，再写出 C。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际验证的 PTX 源程序；先看线程计算、分支、访存和同步。 |
| [Ptx.lean](Ptx.lean) | 由 parser/exporter 导出的源语法树及源码摘要；不是另写的一套执行语义。 |
| [Kernel.lean](Kernel.lean) | 定义程序、启动布局、初始输入以及原始 Pre/Post，是规格入口。 |
| [Proof.lean](Proof.lean) | 本 Kernel 的证明入口；有些 Kernel 也在这里完成轨迹分析或最终定理，具体见第 7–10 节。 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 从任意满足 Consistent/Complete 的实际执行推导 Post。 |
| [SourceProof.lean](SourceProof.lean) | 建立源 PTX 解码与本目录公共 Program 的对应，具体附加结论见源码。 |
| [SourceLaunchProof.lean](SourceLaunchProof.lean) | 连接源模块解码、启动元数据和本 Kernel 的实际启动。 |
| [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) | 证明实际源模块及指令通过公共支持范围检查。 |
| [NativeInputProof.lean](NativeInputProof.lean)、[NativeMatrixProof.lean](NativeMatrixProof.lean)、[NativeMemoryProof.lean](NativeMemoryProof.lean)、[NativeCertificate.lean](NativeCertificate.lean) | 分别连接实际36字节host参数、A行主序/B列主序矩阵字节、原布局初始化到原Pre，以及原全称正确性/同候选联合非空洞性和独立原生Pre实例；包含K=0，未改原规约。 |
| [NativeAllocationLayoutProof.lean](NativeAllocationLayoutProof.lean) | 三个动态global视图、40字节参数区及任意grid中每个CTA的768×warps字节shared视图；从原条件检查位宽/兼容性并证明与原布局逐地址相同。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 经检查的分配表连接实际36字节参数与两块binary16输入，保留A行/B列布局、K=0、原全称正确性与同候选非空洞性；Pre实例独立证明。 |
| [NativeAllocationFrameProof.lean](NativeAllocationFrameProof.lean) | 任意合法兼容附加分配下保持实际输入初始化及原Pre。 |
| `NativePrefix*` / `NativeEntry*` / `NativeGuard*` / `NativeLoopTail*` / `NativeLowRegister*` | 原入口和实际循环的控制/寄存器保持；只使用原Pre，不指定预期Oracle。 |
| `NativeMatrixRow*` / `NativeSharedFootprint*` / `NativeCompleteRow*` / `NativeGraphMatrixRow*` / `NativeMatrixSupplier*` / `NativeMatrixCoverage*` / `NativeMatrixDataCoverage*` | 全路径实际ldmatrix记录、公共协议选中的真实供数lane及原shared分配的逐字节覆盖。 |
| `NativeCopyAccess*` / `NativeActualCopyReverse*` / `NativeActualMatrixReverse*` | 实际copy/矩阵答案及完整下一状态迁回原布局；不替换payload或削弱协议。 |
| `NativeOpcode*` / `NativeForwardRun*` / `NativeIteration*` / `NativeHistory*` / `NativeOutput*` / [NativeCompletedRunFrameProof.lean](NativeCompletedRunFrameProof.lean) / [NativeCandidateFrameProof.lean](NativeCandidateFrameProof.lean) | 连接任意实际完成且满足公共约束的扩大候选与原始运行、相同步数的Complete及全部程序事件。扩大Observer域的Post与逐Pre联合非空洞性均已证明；详见[证明范围](../../Docs/AMPERE_ALLOCATION_FRAME.md)。 |
| [NativeGraphPhysicalFrameProof.lean](NativeGraphPhysicalFrameProof.lean)、[NativeOriginalObservedFrameProof.lean](NativeOriginalObservedFrameProof.lean) | 原物理覆盖、相同实际 Oracle/步数的辅助候选完成性；不假设旧图一致。 |
| `NativeGlobalWriteLoopFrameProof` / `NativeOutputSourceFrameProof` / [NativeGraphGlobalWriteSourceProof.lean](NativeGraphGlobalWriteSourceProof.lean) | 实际全局写入到四条输出 store 及真实退出事件的来源追踪。 |
| [WriteOriginProof.lean](WriteOriginProof.lean)、[NativeObserverCompletionFrameProof.lean](NativeObserverCompletionFrameProof.lean) | 非全局写入的真实异步身份；完整扩展 Observer 域的完成因果关系及双向无竞争，不预设输出值。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 证明入口参数直接读取固定启动字节，不向 Oracle 索取参数。 |
| [export_kernel.py](export_kernel.py) | 本目录 PTX 的导出/一致性检查适配器；不会替换公共解释器。 |
| [test_frontend.py](test_frontend.py) | 检查本 Kernel 的独立源码结构，不能代替 Lean 证明。 |
| Witness*.lean（119 个；如 [WitnessAssemblyProof.lean](WitnessAssemblyProof.lean)、[WitnessExecutionProof.lean](WitnessExecutionProof.lean)、[WitnessAbsentProtocolProof.lean](WitnessAbsentProtocolProof.lean)） | 逐 Pre 联合非空洞性：构造执行、Oracle、事件来源、关系和协议见证；这些选择不作为全称正确性的假设。 |
| 布局、地址与坐标（19 个；如 [AccessAllocationProof.lean](AccessAllocationProof.lean)、[ActualAccessAllocationProof.lean](ActualAccessAllocationProof.lean)、[ComponentInputCoordinatesProof.lean](ComponentInputCoordinatesProof.lean)） | 定位线程/矩阵元素/字节，处理分配、地址范围、描述符或布局对应；采用本 Kernel 的具体配置。 |
| 复制与 shared 数据（48 个；如 [ClassifiedCopyPositionProof.lean](ClassifiedCopyPositionProof.lean)、[ClassifiedCopyValueProof.lean](ClassifiedCopyValueProof.lean)、[ComponentACopyByteProof.lean](ComponentACopyByteProof.lean)） | 分类实际复制/shared 访问，并证明数据来源、发布和缓冲区复用所需的性质。 |
| 参数与入口（2 个；如 [LaunchKHistoryProof.lean](LaunchKHistoryProof.lean)、[ParameterValueProof.lean](ParameterValueProof.lean)） | 传播固定入口值、初始化和启动条件；不创建另一套参数读取语义。 |
| barrier 与阶段同步（8 个；如 [BarrierCompleteHistoryProof.lean](BarrierCompleteHistoryProof.lean)、[BarrierGenerationAlignmentProof.lean](BarrierGenerationAlignmentProof.lean)、[BarrierGenerationListProof.lean](BarrierGenerationListProof.lean)） | 分析同步事件的编号、阶段和匹配，用于原公共协议约束。 |
| 矩阵和循环计算（46 个；如 [MatrixLoadProof.lean](MatrixLoadProof.lean)、[AccumulationLinkProductProof.lean](AccumulationLinkProductProof.lean)、[AccumulationProductProof.lean](AccumulationProductProof.lean)） | 在真实轨迹中追踪矩阵指令、循环不变量或部分和；每个文件的适用范围由其声明限定。 |
| 输出与 Observer（18 个；如 [OutputObserverValueProof.lean](OutputObserverValueProof.lean)、[ActualOutputStoreEventProof.lean](ActualOutputStoreEventProof.lean)、[GlobalStoreClassificationProof.lean](GlobalStoreClassificationProof.lean)） | 分析写入、frame、字节覆盖及最终观察；证明结论再由正确性入口组合。 |
| 输入与数学计算（7 个；如 [ComponentAInputValueProof.lean](ComponentAInputValueProof.lean)、[ComponentBInputValueProof.lean](ComponentBInputValueProof.lean)、[ComponentRealValueProof.lean](ComponentRealValueProof.lean)） | 恢复实际读取值或本 Kernel 的数学计算，所需来源条件仍来自原执行和内存模型。 |
| 轨迹、事件与关系（7 个；如 [ActualPrefixProof.lean](ActualPrefixProof.lean)、[DirectLaunchControlProof.lean](DirectLaunchControlProof.lean)、[DispatchProof.lean](DispatchProof.lean)） | 实际控制流、事件分类、关系或辅助不变量；通过 import 接入本目录的轨迹/正确性证明。 |

`NativeSharedWriteHistoryFrameProof`、`NativeSharedWriteCompleteFrameProof`、`NativeGraphSharedWriteSourceProof` 定位完整扩大图中的真实 shared 写入及 K 迭代；`NativeSharedCopyUniformityFrameProof` 比较同类/异类 copy 区间。`NativeCopyCompletionEventFrameProof`、`NativeCopyCompletionFrameProof`、`NativeSliceCopyCompletionFrameProof` 在同一实际图中连接 issue、效果、commit 与 wait_group 0，并用原唯一性约束识别任意已分类效果。这些特化来源与完成引理已接入完整图 mixed-size guard，数值 Post 和完整联合见证由下列模块继续组合。

`NativeSharedReadHistoryFrameProof`、`NativeSharedReadCompleteFrameProof`、`NativeGraphSharedReadSourceProof` 给出完整实际 shared 读来源。`NativeBarrierHistoryFrameProof`、`NativeBarrierCompleteFrameProof`、`NativeBarrierInventoryFrameProof`、`NativeBarrierPairFrameProof` 覆盖全部真实到达/返回；`NativeBarrierGenerationListFrameProof`、`NativeBarrierGenerationAlignmentFrameProof`、`NativeSliceBarrierFrameProof` 保留稀疏代次、退出豁免及原匹配约束。

`NativeSharedPublicationFrameProof`、`NativeSharedReuseFrameProof`、`NativeSharedAccessOrderingFrameProof` 证明实际发布/复用排序；`NativeSharedPhysicalFrameProof`、`NativeSharedReadWriteCauseFrameProof` 保留物理/proxy端点；`NativeSharedOverlapFrameProof`、`NativeSharedRaceUniformityFrameProof` 比较实际 shared 冲突。`NativeReadLayoutLoopFrameProof` 和 `NativeNonCReadCompleteFrameProof` 推导实际程序不读 C，未假设辅助旧布局候选 Consistent。`NativeGlobalWriteShapeFrameProof`、`NativeGlobalRaceUniformityFrameProof` 处理实际 C 写入及 Observer 排序，最终 [NativeNoMixedFrameProof.lean](NativeNoMixedFrameProof.lean) 在原Pre和同一见证下启用原内存法则。数学 Post、逐Pre联合非空洞性与独立原生初始化Pre均已证明，完整扩表证书覆盖六个Kernel。

兼容扩表的数值证明接入以下文件组，阅读主线为实际输入字节 → shared 当前写源 → ldmatrix → MMA → 循环累加 → store：

| 文件组 | 用途 |
| --- | --- |
| `NativeInputWriteExclusion*` / `NativeCopyReadValue*` / `NativeCopySourceRead*` / `NativeCopyValueTransport*` / `NativeSliceCopy*` / `NativeClassifiedCopyValue*` | 在完整扩大图中恢复真实 copy 读写字节，保持原 Oracle 和异步协议。 |
| `NativeCopySlotIdentity*` / `NativeSharedWriteOrdering*` / `NativeSharedWriteByteOrdering*` / `NativeSharedWriteNoRace*` / `NativeSharedWriteRaceExclusion*` / `NativeSharedUntainted*` | 实际 copy 身份、跨轮 shared 复用、逐字节顺序、无竞争和未 taint。 |
| `NativeDirectionalSharedOrdering*` / `NativeSharedCopyByteIdentity*` / `NativeClassifiedCopyPosition*` / `NativeGraphCopyPosition*` / `NativeCurrentSliceReadValue*` | 量化整个图的所有写者，推出矩阵读取等于当前迭代 copy 的实际写入。 |
| `NativeMatrixA/BComponentAddress*` / `NativeComponentA/B*` / `NativeActualMatrixEvent*` / `NativeActualSliceMatrixRecords*` / `NativeActualSliceInputBytes*` / `NativeActualSliceMatrixValues*` / `NativeMmaInputValue*` | 公共协议选出的实际 lane、矩阵字节地址、真实事件与寄存器元素值。 |
| `NativeMma*Inventory*` / `NativeActualSliceMmaEvent*` / `NativeMmaSourceIdentity*` / `NativeMmaGeneration*` / `NativeMmaSliceAlignment*` / `NativeMmaGroupInputValue*` / `NativeMmaTileProduct*` | 完整实际 MMA 清单、稀疏代次、同 K 迭代的 lane 分组及矩阵 tile 乘加。 |
| `NativeMatrixSegmentWitness*` / `NativeIterationWitness*` / `NativeMmaHistory*` / `NativeAccumulation*` / `NativeOutputHistory*` / [NativeOutputProductValueFrameProof](NativeOutputProductValueFrameProof.lean) | 同一候选的实际 MMA 链、完整矩阵积累加、输出寄存器和四条真实 store 的矩阵积 payload。最终扩大域 Observer Post 和逐 Pre 联合非空洞性均已证明。 |
| `NativeOutputPrefix*` / `NativeActualOutputStoreEvent*` / `NativeGlobalStoreClassification*` / `NativeGlobalStoreProductData*` | 实际输出时钟、store 入图、任意真实全局写入的来源和矩阵积字节。 |
| `NativeOutputByteUniqueness*` / `NativeOutputUntainted*` / `NativeOutputObserverValue*` / `NativeOutputCellByte*` / [NativeCorrectnessFrameProof](NativeCorrectnessFrameProof.lean) | 从原所有者映射推出 C 写者唯一及未 taint，使用原因果/内存法则证明扩大 Observer 域的原全称 Post。联合非空洞性尚未完成。 |
| `NativeWitnessExecution*` / `NativeWitnessObserved*` / `NativeWitnessProgramGraph*` / `NativeWitnessProgramKey*` / `NativeWitnessFinalByte*` | 构造实际扩大执行、完整观察域及来自实际写入的观察字节，覆盖 global 到 shared 的物理别名；不改变公共 observe。 |
| `NativeWitnessObserverSource*` / `NativeWitnessObserverRank*` / `NativeWitnessObserverValue*` / `NativeWitnessProgramMemory*` / `NativeWitnessProgramRf*` / `NativeWitnessProgramValue*` / `NativeWitnessValueAgreement*` | 保持全部实际写入和程序 RF，合并程序读与额外 Observer，证明原 ValueAgreement。 |
| `NativeWitnessProtocolProjection*` / `NativeWitnessMatrixProtocol*` / `NativeWitnessBarrierProtocol*` / `NativeWitnessAsyncProtocol*` / `NativeWitnessAssembly*` / `NativeWitnessRankedAssembly*` | 迁移全部非内存协议和 RF/co 端点；与下述完整内存法则组合为同一 Consistent/Complete 联合见证。 |
| `NativeWitnessProgramRank*` / `NativeWitnessBarrierRank*` / `NativeWitnessCopyDataRank*` / `NativeWitnessCopyWaitRank*` / `NativeWitnessBaseRank*` / `NativeWitnessProxyRank*` / `NativeWitnessCausalityLaws*` | 证明实际 po、完成、屏障、复制及完整 cause 与构造 key 相容，推出 coherence、causality 和 SC-per-location。 |
| `NativeWitnessCopyHistory*` / `NativeWitnessCopyCompletion*` / `NativeWitnessWriteAccess*` / `NativeWitnessWriteRace*` | 保持真实提交计数/组完成、共享缓冲区复用和实际物理端点，独立证明原写竞争法则。 |
| [NativeWitnessJointCertificateFrameProof.lean](NativeWitnessJointCertificateFrameProof.lean) | 将全部11项内存法则和原22项约束接入同一实际完整候选，证明逐原Pre联合非空洞性及原矩阵积Post。 |
| [NativeAllocationCertificate.lean](NativeAllocationCertificate.lean)、[NativeAllocationPreSATProof.lean](NativeAllocationPreSATProof.lean) | 从实际有限表构造完整观察域并认证原生输入；另行独立构造binary16零输入Pre。 |

建议阅读顺序：`Kernel.lean` 了解规格 → `kernel.ptx` 看实际程序 → `Proof.lean`/`Certificate.lean` 看结论 → 按第 7–9 节回查专用证明。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

C[i,j]=Σq A[i,q]B[q,j]；包含原规格的 K=0 和空输出。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

每 CTA 含 W 个 warp，1≤W≤32；每 warp 输出 16×8 tile，每轮 K 前进 16，共享区每 warp 768 字节。


验证对象是本目录的独立 PTX 重建程序 [kernel.ptx](kernel.ptx)，不是作者原始 PTX 的逐字复刻。它有 109 条指令；论文所报告程序的指令数为 94。源码边界见 [源码与规格清单](../../References/ampere-source-and-contract.json)。

本 Kernel 计算

\[
C_{i,j}=\sum_{q=0}^{K-1}A_{i,q}B_{q,j}.
\]

A 按行存储，B 按列存储，二者使用 f16 的符号字节表示；C 按行存储，使用 f32 的符号字节表示。

可选原生入口把A/B/C和M/N/K的36个实际host字节转换为原固定参数映像，再把两块实际有限binary16输入经原layout写入I。NativeMatrixProof保留A行主序和B列主序，NativeMemoryProof从这些字节推出未修改的Pre；C及其余未提供字节保持任意base。NativeCertificate连接同一源码启动及原正确性/联合非空洞性，并独立给出普通维度、K=0的源码启动/Pre实例。有限原生输入是原任意实数规约的可表示子集，不替换或加强原Pre；一般驱动/relocation和IEEE计算仍未认证。源码绑定见[原生输入记录](../../References/ampere-native-memory-check.json)。算术采用公共模型的实数语义，结论不包含 IEEE 浮点舍入误差。

### 线程与数据布局

每个 CTA 有 W 个完整 warp，原 Pre 要求 \(1\le W\le32\)。令

\[
g=\mathrm{blockIdx.x}\,W+\mathrm{warpId},\qquad
T=(M/16)(N/8).
\]

第 g 个 warp 在 \(g<T\) 时计算一个 \(16\times8\) 输出 tile，其 tile 坐标是 \((g/(N/8),g\bmod(N/8))\)。其余 warp 走原程序的提前退出分支。

每个 warp 使用 768 字节共享内存：512 字节保存 A 的 \(16\times16\) tile，256 字节保存 B 的 \(16\times8\) tile。每个 lane 分别复制 16 和 8 字节。每轮沿 K 方向前进 16：

~~~ptx
cp.async.ca.shared.global [%r12], [%rd9], 16;
cp.async.ca.shared.global [%r13], [%rd10], 8;
cp.async.commit_group;
cp.async.wait_group 0;
bar.sync 0;
ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%a0,%a1,%a2,%a3}, [%r14];
ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%b0,%b1}, [%r15];
mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32
  {%c0,%c1,%c2,%c3}, {%a0,%a1,%a2,%a3}, {%b0,%b1}, {%c0,%c1,%c2,%c3};
bar.sync 0;
~~~

第一处 barrier 配合复制完成规则发布本轮共享数据，第二处保证读取完成后才复用共享缓冲区。每个 lane 最终写回四个累加器。原 Pre 保留 M、N、K 分别整除 16、8、16，tile 覆盖、对齐、地址不溢出及输入输出缓冲区不重叠等条件；没有增加 race-free、noMixed 或正确 Oracle 等前提。K=0 和空输出仍在原规格范围内。

### 六个入口参数直接读取

参数映像共有 36 字节：

| 参数 | A 指针 | B 指针 | C 指针 | M | N | K |
| --- | --- | --- | --- | --- | --- | --- |
| 字节偏移 | 0 | 8 | 16 | 24 | 28 | 32 |
| 字节数 | 8 | 8 | 8 | 4 | 4 | 4 |

[Kernel.lean](Kernel.lean) 用本次启动的数据构造 memory p 的固定参数映像。公共解释器 [Memory.lean](../../Common/PTX/Semantics/Memory.lean) 的 readLoadValue 在 .param 分支解码这些字节；缺失或格式错误直接报错，没有 Oracle 回退。

[DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明实际六条 ld.param 读取上述参数。六次真实读取事件、程序计数器和指令时钟全部保留；外部查询游标保持 0。因此后续循环的第一个复制读取使用查询 0。普通内存读取、ldmatrix 和 MMA 的 Oracle 查询及其一致性约束仍按公共模型处理。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

C[i,j]=Σq A[i,q]B[q,j]；包含原规格的 K=0 和空输出。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 连接源 PTX、解析后的程序、公共指令准入及原始 Pre，并给出 Pre 可满足性。
2. DirectParameterProof.lean 确定入口寄存器。[DirectLaunchControlProof.lean](DirectLaunchControlProof.lean) 和 [LaunchKHistoryProof.lean](LaunchKHistoryProof.lean) 据此确定 tile 分支及完整 K/16 轮实际执行历史，不通过内存公理反推参数。
3. [CopySourceByteValueProof.lean](CopySourceByteValueProof.lean) 等文件把实际复制访问连接到原 A/B 字节。[NoMixedProof.lean](NoMixedProof.lean) 在同一执行图和关系见证上推出公共内存规则所需的全局 guard；该 guard 没有被删除或写入新的 Pre。
4. 矩阵地址与分量证明把实际 ldmatrix 读取连接到当前 tile；MMA 输入、分组及累加证明进一步把每轮实际结果连接到矩阵乘法的部分和。
5. 输出覆盖、写入唯一性、无 taint 和 Observer 证明确定最终 C 的每个字节。[CorrectnessProof.lean](CorrectnessProof.lean) 得到 Verification.original_pre_correct：

   \[
   \mathrm{Pre}(p,I,A,B)\Longrightarrow
   \forall e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
   \Longrightarrow \mathrm{Post}(p,A,B,\mathrm{observe}(e)).
   \]

6. Witness*.lean 为每个原 Pre 构造一个实际执行，并验证同一执行满足公共 Consistent 与 Complete。入口参数不由该见证的 Oracle 生成；[WitnessQueryProof.lean](WitnessQueryProof.lean) 只为每轮的 26 次复制、矩阵读取和 MMA 查询提供构造值。[WitnessJointCertificateProof.lean](WitnessJointCertificateProof.lean) 的 original_pre_joint_nonvacuity 证明：

   \[
   \mathrm{Pre}(p,I,A,B)\Longrightarrow
   \exists e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
   \land\mathrm{Post}(p,A,B,\mathrm{observe}(e)).
   \]

[Proof.lean](Proof.lean) 是公共证明入口，同时导出全称正确性、同一模型下的联合非空洞性及独立 Pre 可满足性。以上三项已在当前直接参数模型下通过 Lean 检查，依赖仅为 propext、Classical.choice、Quot.sound。源码哈希、检查范围及证明入口见 [验证记录](../../References/ampere-direct-parameter-check.json)。其他 Kernel 迁移及完整论文/ISA 语义审查仍单独记录，未由本证书宣称完成。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `AmpereTiledMatmul.Verification.original_pre_correct`。

## 8. Non-vacuity Proof

`AmpereTiledMatmul.Witness.original_pre_joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`AmpereTiledMatmul.pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/ampere-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/AmpereTiledMatmul/Proof.lean`；完整证明仍由 Lean 检查。

- `AmpereTiledMatmul.Verification.original_pre_correct`
- `AmpereTiledMatmul.Witness.original_pre_joint_nonvacuity`
- `AmpereTiledMatmul.pre_satisfiable`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
