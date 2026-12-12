# Ampere：兼容分配扩展中的实际执行、内存法则与矩阵积写入

AmpereTiledMatmul 的 A/B/C、参数和逐 CTA shared 分配可以附加其他合法兼容视图。当前已证明实际输入初始化保持，并将任意满足原 Pre、公共约束和 Complete 的扩大分配候选，连接到原始分配环境中的同一程序执行。完整扩展 Observer 域中所有实际写入到观察的完成因果关系及观察事件无竞争已证明；同一完整图的 mixed-size guard 与原内存法则启用也已证明。实际 copy 读取/写入的输入字节、同迭代 shared 读值、ldmatrix 元素和 MMA 片段均已从同一完整扩大图推出。稀疏 MMA 代次按真实全事件清单对齐，进而证明逐轮乘加、完整 K 累加和四条真实 store 的矩阵积 payload；普通数据与集体答案仍由实际 Oracle 提供。最终 Observer 的原矩阵积全称 Post 也已证明。该扩大域中同候选全部22项联合非空洞性和独立实际初始化 Pre 构造也已证明。

## 为什么不能直接对任意 Oracle 比较运行

`NativeMemoryExtends before after` 保持地址解释、固定入口参数及所有原来已分配字节的物理映射。因此，原来成功的访存仍然成功。但是，附加视图也可能覆盖原来的空洞。

`ldmatrix` 的 Oracle 提供伙伴行地址；这些答案必须由同一候选中的 `LdMatrixProtocol` 约束到真实供数线程。单独运行解释器时，新增分配可能让错误的地址答案通过访问检查。以下无条件推论不成立：

```text
NativeMemoryExtends before after
  ⇒ 对任意 Oracle、任意步数，run(before) = run(after)
```

实际证明保留公共模型中的 Oracle 和集体协议，先恢复真实来源，再证明需要的访问确实落在原始分配内。没有添加 expectedOracle、noMixed、未 taint 或预期矩阵输出作为 Pre。

## 从实际运行到实际供数地址

1. `ld.param` 直接读取同一份不可变启动映像。原坐标、分支和 shared 地址初始化建立循环入口的 `LoopRegisters`；不需要假设原始环境中的执行已经完成。
2. 每轮实际 `cp.async`、提交、等待、barrier、`ldmatrix`、MMA 和循环尾部保留源指针、计数器及行地址寄存器。累加器使用实际 MMA 返回的实数值，此时不声称该值已经等于数学矩阵积。
3. 对任意有限 K 循环归纳，并覆盖 inactive 退出、K=0、最终 guard、输出计算、四次 store 和退出。因此，完整图中的每个 `ldmatrix` 记录都来自实际 PC82/83 和真实 lane 的行地址。
4. 对同一个 `CandidateConstraints e w`，公共 `LdMatrixProtocol` 选出同 CTA、同 warp、ISA 指定 lane 的真实供数事件。x2 的供应 lane 小于16；选中列小于8。结合原 warps 上限，每个实际半精度元素的两个字节都属于原始 shared 分配。
5. 使用原访存构造器恢复同一数据记录在原始环境中的成功求值。读取顺序、payload、query、寄存器/backing、异步事件和完整下一状态保持。

普通 copy 的实际 payload 同样保持。其源/目的分配和对齐只复用原 Pre 的地址算术，不把 payload 换成预期输入。当前 Ampere 源指令保留自身 sm_80+ 地址义务；通用 `ldmatrix` 扩展规则仍保留 sm_75 全 lane 检查。

## 目前成立的端到端运行结论

令 `e` 为扩大环境中的实际候选，`w` 为该候选的同一个公共约束见证。对原 Pre 中的每组合法输入：

```text
Pre(p, I, A, B)
∧ NativeMemoryExtends (memory p) larger
∧ CandidateConstraints e w
∧ Complete(e)
⇒ 对每个 thread、每个 index：
     run(original, e.oracle(thread), index)
       = run(larger, e.oracle(thread), index)
```

这是 [completed_consistent_run_eq](../Kernels/AmpereTiledMatmul/NativeCompletedRunFrameProof.lean) 的量化范围。它以实际候选的协议证据为前提，并不声称所有任意 Oracle 运行均相同。

[NativeCandidateFrameProof](../Kernels/AmpereTiledMatmul/NativeCandidateFrameProof.lean) 进一步保留同一 Oracle、同一逐线程步数处的完整状态、Complete 和拼接后的全部程序事件。原始环境的完成性由实际执行及原 Pre 推导，未循环假设原始环境已经正确或完整。

## 保留完整 Observer 域的完成证明

扩表后的全局视图可能具有不同的虚拟代表，甚至观察到原 shared 物理 backing。证明保留实际域中的每个 Observer，不把它们替换成原始域，也不从程序事件相同推出两个完整图相同。

1. [NativeGraphPhysicalFrameProof](../Kernels/AmpereTiledMatmul/NativeGraphPhysicalFrameProof.lean) 从完整运行保持推导所有实际程序访存的原分配覆盖和物理 payload 对应。[NativeOriginalObservedFrameProof](../Kernels/AmpereTiledMatmul/NativeOriginalObservedFrameProof.lean) 仅构造复用同一 Oracle/步数的原布局辅助候选，并证明其 Complete；没有假设或声称该辅助候选已满足 Consistent。
2. [NativeGlobalWriteLoopFrameProof](../Kernels/AmpereTiledMatmul/NativeGlobalWriteLoopFrameProof.lean)、[NativeOutputSourceFrameProof](../Kernels/AmpereTiledMatmul/NativeOutputSourceFrameProof.lean) 和 [NativeGraphGlobalWriteSourceProof](../Kernels/AmpereTiledMatmul/NativeGraphGlobalWriteSourceProof.lean) 将每个实际全局写入定位到活跃线程的四条输出 store，保留实际未知累加器、事件身份与真实退出事件。
3. [WriteOriginProof](../Kernels/AmpereTiledMatmul/WriteOriginProof.lean) 对源程序所有有限前缀证明：非全局写入必为本线程真实的 generic-proxy cp.async 效果。它不要求预先知道输出值、Complete 或 Consistent。
4. [NativeObserverCompletionFrameProof](../Kernels/AmpereTiledMatmul/NativeObserverCompletionFrameProof.lean) 在同一扩展图中证明：全局 store 经真实 threadExit 和 kernelEnd 到达观察；异步效果经公共异步完成规则和 kernelEnd 到达观察。保留实际物理字节和 proxy 端点。
5. 因而，每个实际 Observer 与图内任意其他事件之间的两个方向均无 dataRace。此结论不要求额外的 noMixedSizeRace 假设。程序事件之间的 mixed-size guard 由下面的实际来源和排序证明独立推出。

以下依次给出完整图的原 mixed-size 保护、实际数值证明和完整约束见证；最终逐 Pre 联合非空洞性见后文。

## 实际 shared 写入的迭代与完成组

[NativeSharedWriteHistoryFrameProof](../Kernels/AmpereTiledMatmul/NativeSharedWriteHistoryFrameProof.lean)、[NativeSharedWriteCompleteFrameProof](../Kernels/AmpereTiledMatmul/NativeSharedWriteCompleteFrameProof.lean) 和 [NativeGraphSharedWriteSourceProof](../Kernels/AmpereTiledMatmul/NativeGraphSharedWriteSourceProof.lean) 将完整扩大图中每个 shared 写入定位到真实 CTA、活跃线程、K 迭代和 A/B copy 身份。证明覆盖入口、K=0、循环、四次输出及退出，并保留实际未知累加器。复用原单轮来源证明仅依赖已证明的原运行 Complete，不假设旧图 Consistent。

[NativeSharedCopyUniformityFrameProof](../Kernels/AmpereTiledMatmul/NativeSharedCopyUniformityFrameProof.lean) 证明 A16/B8 写入区间不发生虚拟重叠；同类写入重叠时具有相同对齐区间。这没有排除同类写竞争，也没有改变其 taint 规则。

[NativeCopyCompletionEventFrameProof](../Kernels/AmpereTiledMatmul/NativeCopyCompletionEventFrameProof.lean) 保留几何、指令及地址窗口准入检查，通过公共实际前缀单调性定位真实 issue/effect、commit 和 wait。[NativeCopyCompletionFrameProof](../Kernels/AmpereTiledMatmul/NativeCopyCompletionFrameProof.lean) 与 [NativeSliceCopyCompletionFrameProof](../Kernels/AmpereTiledMatmul/NativeSliceCopyCompletionFrameProof.lean) 将任意实际迭代的两个 copy 写连接到同图中的真实 wait_group 0；原 asyncSlots 唯一性再识别任意已分类写入与该真实完成效果。

这些来源及完成边已用于下述 copy/ldmatrix 排序和完整图 noMixedSizeRace 证明。原内存法则已由原保护条件启用，未新增公理；最终数值 Post 已由下述实际输出链推出；逐 Pre 联合非空洞性已由后文完整见证证明。

## 完整图 mixed-size guard 与原内存法则

这里的目标不是预先假设整个执行无竞争。对同一扩大候选和原22项约束见证，证明链如下：

1. `NativeSharedReadHistoryFrameProof`、`NativeSharedReadCompleteFrameProof`、`NativeGraphSharedReadSourceProof` 覆盖实际入口、K循环、输出与退出，把每个 shared 读定位到真实活跃线程的两条 ldmatrix。
2. `NativeBarrierHistoryFrameProof`、`NativeBarrierCompleteFrameProof`、`NativeBarrierInventoryFrameProof` 给出全部真实到达记录及其双向来源；`NativeBarrierPairFrameProof` 定位同一图内真实到达/返回事件。
3. `NativeBarrierGenerationListFrameProof`、`NativeBarrierGenerationAlignmentFrameProof`、`NativeSliceBarrierFrameProof` 从原 full-CTA 就绪、退出豁免和顺序约束推导活跃同CTA线程的稀疏代次序列相同。不假设代次连续或从事件列表位置选择匹配。
4. `NativeSharedPublicationFrameProof`、`NativeSharedReuseFrameProof`、`NativeSharedAccessOrderingFrameProof` 连接实际 copy 完成、发布 barrier、ldmatrix 读及后续复用；`NativeSharedPhysicalFrameProof` 保留实际物理字节/proxy端点，再由 `NativeSharedReadWriteCauseFrameProof` 得到逐字节 cause。`NativeSharedOverlapFrameProof` 和 `NativeSharedRaceUniformityFrameProof` 据此证明 shared 写竞争必为 uniform-size；同类写竞争没有被假设不存在。
5. `NativeReadLayoutLoopFrameProof` 仅用当前源程序的实际原布局完成性证明循环读避开 C，不假设辅助候选 Consistent；`NativeNonCReadCompleteFrameProof` 覆盖全部实际线程路径并保持原分配覆盖，推出任何读取 C 物理字节的事件都是真实 Observer。
6. `NativeGlobalWriteShapeFrameProof` 证明实际全局写入属于 C，宽度为4且对齐；`NativeGlobalRaceUniformityFrameProof` 结合真实 Observer 完成因果关系，推出剩余全局写竞争为 uniform-size。
7. [NativeNoMixedFrameProof](../Kernels/AmpereTiledMatmul/NativeNoMixedFrameProof.lean) 在完整图上合并两类写端点和竞争对称性，再调用原 `CandidateConstraints.enabled_memory_laws`：

```text
Pre(p, I, A, B) ∧ NativeMemoryExtends (memory p) larger
∧ Complete(e) ∧ CandidateConstraints e w
  ⇒ noMixedSizeRace(g.po, w.cause e)
  ⇒ EnabledMemoryLaws(g.po, w.cause e)     where g = w.graph e
```

这保留同一真实候选、同一见证、全部原保护条件和完整 Observer 域。这一步本身不提供数值 Post；下文继续从实际读写推导最终 Post，联合非空洞性仍需独立构造。

## 从实际读取到矩阵积写入

本段保持原 Pre、同一实际候选 `e`、同一原22项约束见证 `w` 和完整扩大 Observer 域。

1. `NativeInputWriteExclusionFrameProof` 和 `NativeCopyReadValueFrameProof` 从全部实际写入分类证明 A/B 没有写者且未 taint，使用已启用的原内存法则确定 copy 源字节。
2. `NativeCopySourceReadFrameProof`、`NativeCopyValueTransportFrameProof` 及 `NativeSliceCopy*` 定位真实 copy 前缀、源读和目的写，保留实际 payload、query 和 asyncSlots；推出每轮 A16/B8 写入的输入字节。
3. `NativeSharedWriteOrdering*`、`NativeSharedWriteByteOrdering*`、`NativeSharedWriteNoRace*`、`NativeSharedUntainted*` 及 `Native*CopyPosition*` 在整个实际图上量化所有写者，证明相同迭代的 copy 是矩阵读取对应字节的当前来源。后续迭代写入由实际 barrier 复用顺序排除。
4. `NativeMatrixA/BComponentAddress*`、`NativeComponentA/B*` 用公共 ldmatrix 协议实际选出的供数 lane 和 ISA 分量坐标连接输入字节。`NativeActualSliceMatrixRecords*`、`NativeActualSliceInputBytes*`、`NativeActualSliceMatrixValues*` 与 `NativeMmaInputValue*` 将真实事件、读取编码、寄存器值和 MMA 操作数接通。
5. `NativeMma*Inventory*` 给出包括 inactive、K=0、输出和 ret 的全部真实 MMA 事件；`NativeMmaGeneration*`、`NativeMmaSliceAlignment*` 从原协议推出稀疏代次对齐。`NativeMmaGroupInputValue*` 和 `NativeMmaTileProduct*` 因而得到实际 32 lane 组的原矩阵 tile 乘加结果，不预设连续代次。
6. `NativeMatrixSegmentWitness*`、`NativeIterationWitness*`、`NativeMmaHistory*` 保留同一图的实际 MMA 链；`NativeAccumulation*` 以该链归纳到完整矩阵积。`NativeOutputHistory*` 连接真实输出寄存器，最终 [NativeOutputProductValueFrameProof](../Kernels/AmpereTiledMatmul/NativeOutputProductValueFrameProof.lean) 证明四条真实 store 的 payload 是原数学矩阵积。

```text
原 Pre + 合法兼容扩表 + Complete(e) + CandidateConstraints(e,w)
  ⇒ 原 noMixed 保护成立 ⇒ 原内存法则启用
  ⇒ 实际 copy 输入字节 ⇒ 同轮 shared 读字节
  ⇒ 实际 ldmatrix 元素 ⇒ 同 K 迭代的实际 MMA 组
  ⇒ 每轮 tile 乘加 ⇒ 完整 K 累加 ⇒ 四条真实 store 的矩阵积 payload
```

`NativeFrame.MmaLink` 和 `NativeFrame.AccumulationHistory` 仅记录公共执行的真实状态、事件及同一见证的匹配关系，未添加第二套解释器。原布局的数据构造证据只在完整状态对应及原访问覆盖已经证明后复用；没有假设辅助候选 Consistent。数值结论使用论文的精确实数抽象，不是 binary16/binary32 舍入误差证明。

## 最终 Observer 的全称 Post

1. `NativeOutputPrefixFrameProof` 给出全部四条 store 和后续 ret 前缀的真实运行状态及动态时钟。`NativeActualOutputStoreEventFrameProof` 将已证明矩阵积 payload 的真实 store 定位到同一扩大图。
2. `NativeGlobalStoreClassificationFrameProof` 和 `NativeGlobalStoreProductDataFrameProof` 分类任意真实全局写入，并恢复其公共访问构造器及矩阵积字节。
3. `NativeOutputByteUniquenessFrameProof` 由原 tile/lane/寄存器所有者映射、真实物理字节覆盖及原 unique-program-point 规则证明：C 的任意两个字节写者必为同一真实 store，值也唯一。这里没有增加唯一写入或无竞争 Pre。
4. `NativeOutputUntaintedFrameProof` 保留实际全图冲突与原 taint 定义；程序不读 C，真实 Observer 受完成同步排序，实际 C 写入因而没有数据竞争，C 字节未 taint。
5. `NativeOutputObserverValueFrameProof` 使用原来源、值一致、coherence 和 cause 法则确定真实 Observer 的读值；`NativeOutputCellByteFrameProof` 覆盖每个输出矩阵单元的全部四个字节。
6. [NativeCorrectnessFrameProof](../Kernels/AmpereTiledMatmul/NativeCorrectnessFrameProof.lean) 最终证明：

```text
∀ p profile I A B larger extension e,
  Pre p I A B → NativeMemoryExtends (memory p) larger
  → Consistent e → Complete e → Post p A B (observe e)
```

实际 Lean 声明以源码的依赖类型为准：`e` 是 `extendedKernel p profile I larger` 的候选，`extension` 是兼容扩表证据。定理量化完整实际 Observer 域，保留任意合法额外 global 视图及物理别名。全称结论独立于见证构造；下节另行证明同一扩大候选的联合非空洞性。



## 完整扩大候选、内存法则与联合非空洞性

`NativeWitnessExecutionFrameProof` 复用原构造的实际 Oracle 和步数，独立证明兼容扩表后的完整状态、Complete、FaultFree 及程序事件保持。`NativeWitnessObservedFrameProof` 保留完整 `GlobalObservationDomain`；`NativeWitnessProgramGraphFrameProof` 仅提供实际写入清单，不替代完整观察图或公共解释器。

扩大域可能通过 global 视图观察 shared 物理字节。`NativeWitnessFinalByteFrameProof` 从实际写入按构造 key 选择源和值；没有写者的字节取初始化来源。该选择只构造一个存在性候选，不改变公共 `observe`，不作为 Pre，也不填入预期矩阵积。

证明顺序如下：

1. `NativeWitnessProgramKey*`、`NativeWitnessProgramMemory*`、`NativeWitnessProgramRf*` 保持实际程序 ID、物理字节/值及原程序读取的 RF 选择。`NativeWitnessObserverSource*`、`NativeWitnessObserverRank*`、`NativeWitnessObserverValue*` 连接全部额外 Observer 的真实源和值。`NativeWitnessValueAgreement*` 将两类读取合并为同一图的原 ValueAgreement。
2. `NativeWitnessProgramRank*` 证明实际 po 和全部四类 API 完成边增加构造 key。`NativeWitnessBarrierRank*`、`NativeWitnessCopyDataRank*`、`NativeWitnessCopyWaitRank*` 保留真实屏障代次、异步数据次序及等待协议。`NativeWitnessBaseRank*`、`NativeWitnessProxyRank*` 再证明完整 base/proxy/cause 增加该 key，包括 observation 前缀。
3. `NativeWitnessCausalityLaws*` 用实际 cause 排序证明 coherence、两条 causality 和 SC-per-location。`NativeWitnessCopyHistory*` 保持实际提交计数、requiredGroup 及完整组完成关系。`NativeWitnessCopyCompletion*`、`NativeWitnessWriteAccess*`、`NativeWitnessWriteRace*` 保留实际同线程共享缓冲区复用和物理/proxy 端点，证明重叠写相同或有因果顺序，进而证明原 CoherenceRaceFreedom。
4. `NativeWitnessProtocolProjection*`、`NativeWitnessMatrixProtocol*`、`NativeWitnessBarrierProtocol*`、`NativeWitnessAsyncProtocol*` 保留 MMA/ldmatrix/barrier 的全部匹配、退出豁免和异步身份。`NativeWitnessAssembly*`、`NativeWitnessRankedAssembly*` 汇集全部非内存约束与 RF/co 端点，保留原22项约束。
5. [NativeWitnessJointCertificateFrameProof](../Kernels/AmpereTiledMatmul/NativeWitnessJointCertificateFrameProof.lean) 证明同一候选的全部11项 EnabledMemoryLaws，再应用上述组件得到统一 Consistent。实际 Complete 和任意合法完整图的原 Post 与该 Consistent 在同一候选上合并，得到逐原 Pre 的联合非空洞性。
6. [NativeAllocationCertificate](../Kernels/AmpereTiledMatmul/NativeAllocationCertificate.lean) 从实际检查通过的有限分配表生成完整观察域，连接真实原生输入初始化、原 Pre、全称正确性与联合非空洞性。[NativeAllocationPreSATProof](../Kernels/AmpereTiledMatmul/NativeAllocationPreSATProof.lean) 独立用 binary16 零输入构造原 Pre，保留原空尺寸/K=0 规则，不调用正确性或非空洞性证明。

令 `e` 为上述扩大候选。当前结论为：

```text
Pre(p,I,A,B) ∧ NativeMemoryExtends (memory p) larger
  ⇒ 对每个实际完整观察域 domain，存在同一 e：
       Consistent e ∧ Complete e ∧ Post p A B (observe e)
```

全称正确性仍量化所有满足原公共约束的实际完整候选，而非只验证构造的这一个。`EnabledMemoryLaws` 已由实际证明给出，不再作为最终证书的外加前提。该结果不声称所有执行必然终止，也不认证完整 PTX/ISA 或硬件对应。

## 文件与依赖

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeAllocationFrameProof](../Kernels/AmpereTiledMatmul/NativeAllocationFrameProof.lean) | 附加合法兼容分配后保持真实 host/device 输入初始化和原 Pre。 |
| [NativeCopyFrameRules](../Frontend/NativeCopyFrameRules.lean)、[NativeMatrixFrameRules](../Frontend/NativeMatrixFrameRules.lean) | 通用成功求值的正向保持，保留完整 MachineState。 |
| [NativeReverseAccessFrameRules](../Frontend/NativeReverseAccessFrameRules.lean)、[NativeMatrixReverseFrameRules](../Frontend/NativeMatrixReverseFrameRules.lean) | 已证明实际 footprint 原来已分配后，恢复原构造器和矩阵读取求值；不省略 header 检查。 |
| `Kernels/AmpereTiledMatmul/NativePrefix*`、`NativeEntry*`、`NativeGuard*`、`NativeIteration*`、`NativeHistory*` | 本 Kernel 原入口、循环、寄存器和实际逐轮状态迁移；固定 PC、尺寸和布局保留在 Kernel 目录。 |
| [NativeCompleteRowFrameProof](../Kernels/AmpereTiledMatmul/NativeCompleteRowFrameProof.lean)、[NativeMatrixSupplierFrameProof](../Kernels/AmpereTiledMatmul/NativeMatrixSupplierFrameProof.lean) | 全路径记录来源与同一公共协议选出的实际供数线程。 |
| [NativeMatrixDataCoverageFrameProof](../Kernels/AmpereTiledMatmul/NativeMatrixDataCoverageFrameProof.lean)、[NativeActualMatrixReverseFrameProof](../Kernels/AmpereTiledMatmul/NativeActualMatrixReverseFrameProof.lean) | 所有实际元素字节的原分配覆盖，以及同一实际矩阵指令完整下一状态的迁回。 |
| [NativeCopyAccessFrameProof](../Kernels/AmpereTiledMatmul/NativeCopyAccessFrameProof.lean)、[NativeActualCopyReverseFrameProof](../Kernels/AmpereTiledMatmul/NativeActualCopyReverseFrameProof.lean) | 任意实际 copy payload 的原 Pre 分配/对齐检查及整个结果状态保持。 |
| [LdMatrixExecutionRules](../Common/Proof/Execution/Collectives/LdMatrixExecutionRules.lean)、[ScalarMatrixEventRules](../Common/Proof/Execution/State/ScalarMatrixEventRules.lean) | 所有 Kernel 通用的实际矩阵事件入图桥和标量指令不能新增 ldmatrix 记录的来源引理。 |
| [NativeCompletedRunFrameProof](../Kernels/AmpereTiledMatmul/NativeCompletedRunFrameProof.lean)、[NativeCandidateFrameProof](../Kernels/AmpereTiledMatmul/NativeCandidateFrameProof.lean) | 实际完整运行、原完成性及程序事件的最终连接。 |
| [NativeAllocatedAccessFrameRules](../Frontend/NativeAllocatedAccessFrameRules.lean) | 任意已覆盖 footprint 在合法扩表下保持完整物理字节/值关系，适用于任意 Byte 类型。 |
| [NativeGraphPhysicalFrameProof](../Kernels/AmpereTiledMatmul/NativeGraphPhysicalFrameProof.lean)、[NativeOriginalObservedFrameProof](../Kernels/AmpereTiledMatmul/NativeOriginalObservedFrameProof.lean) | 实际程序访存的原物理覆盖；辅助候选 Complete 及共同已分配全局字节的 observe 值对应。 |
| `NativeGlobalWriteLoopFrameProof`、`NativeOutputSourceFrameProof`、`NativeGraphGlobalWriteSourceProof` | 实际全局写入、四次 store 和真实退出的来源。 |
| [WriteOriginProof](../Kernels/AmpereTiledMatmul/WriteOriginProof.lean)、[NativeObserverCompletionFrameProof](../Kernels/AmpereTiledMatmul/NativeObserverCompletionFrameProof.lean) | 实际写入身份、公共完成因果关系与完整 Observer 域无竞争；不预设最终值。 |
| [ampere-native-execution-frame-check.json](../References/ampere-native-execution-frame-check.json) | 当前入口、真实传递依赖闭包、检查范围及未完成义务。 |

## 尚未闭合的证书

## 当前边界

当前完整扩表证书覆盖五个独立 Kernel，其中包括 AmpereTiledMatmul。其他五个的扩表证书、通用重定位、真实驱动分配/窗口来源及跨启动释放重用仍待完成。完整论文模型和 ISA 整体行为包含关系未认证；原模型仍采用论文的实数浮点抽象。源码绑定证据见 [ampere-native-execution-frame-check.json](../References/ampere-native-execution-frame-check.json)。
