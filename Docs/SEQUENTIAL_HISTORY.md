# 顺序启动历史与统一 Consistent

单启动与共同历史现在使用同一个 `Consistent` 和同一份 22 项 `CandidateConstraints`。这是公共接口与约束的接入；具体多启动历史的同一见证仍须构造。已有 10 个 Kernel 的单启动证书与 MoE 阶段契约组合不等于共同历史已获得非空洞性证书。当前源码检查结果见 [validation.json](../validation.json)。

## 为什么需要保留跨启动读源

后继若通过 tensormap proxy 读到较早版本，需要引用真实历史写入。不能把旧值伪装成本次初值，也不能先要求每次启动的局部 Consistent，过滤掉需要历史读源的候选。

论文 “Multi-Kernel Pipelines” 将后继 global 输入连接到前驱输出，同时保留 tensormap proxy 例外。固定 [PTX9.4 §8.9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-synchronization) 规定同 stream 相邻任务完成→开始同步；generic→tensormap 在 Kernel 开始时不自动 acquire。版本与哈希见 [固定依据](../References/sequential-history-reference-basis.json)。

## 实际候选与事件身份

| 文件 | 作用 |
| --- | --- |
| [SequentialStage](../Common/PTX/Composition/SequentialStage.lean) | 启动输入、原阶段契约计划和通用流的控制/能力准入。 |
| [SequentialTraceCore](../Common/PTX/Composition/SequentialTraceCore.lean) | 原解释器候选、各次实际输入、快照、共享事件编号、完成及 API 边。模型层不依赖 Consistent。 |
| [SequentialTraceRules](../Common/PTX/Composition/SequentialTraceRules.lean)、[IndexRules](../Common/PTX/Composition/SequentialTraceIndexRules.lean)、[APIRules](../Common/PTX/Composition/SequentialTraceAPIRules.lean) | 原访问、身份反查及实际相邻启动边的推导。 |
| [SequentialTrace](../Common/PTX/Composition/SequentialTrace.lean) | 原阶段证书历史与原始 trace 之间的显式转换桥。 |

```lean
| cons (head : ObservedExecution (stage.launch initial))
    {nextIncoming : InitialMemory}
    (tail : SequentialTrace rest nextIncoming final) :
    SequentialTrace (stage :: rest) initial final
```

`nextIncoming` 是后继的实际输入。不同 Kernel 的局部分配编号可以不同，因此不能直接要求两份原始字节函数相等。准入通过共同资源身份核对持久字节的实际交接，见 [分配与初始化](SEQUENTIAL_INITIALIZATION.md)。`TerminalAligned` 排除最后一次实际启动后的虚构终端输入；统一输出由实际 Observer 导出计算。

每个历史事件保留实际 Kernel、局部 `Fin` 编号、原地址映射、线程/异步身份、proxy 和载荷。共享编号为 `offset(stage) + localId`；它只表示身份，不产生线程顺序。历史 po 来自原事件程序点，两端属于同一个实际启动。

原 `SequentialHistory` 仍保留阶段契约证明。它转换为 trace 后满足 `DirectHandoffs`；反向恢复原固定布局契约历史需显式提供此条件、局部证书及完成证明。通用重映射历史不被强制转成这个较窄的契约表示。

## 连接现有公共 ExecutionGraph

[SequentialTraceGraph](../Common/PTX/Composition/SequentialTraceGraph.lean) 保存原局部地址解释，用于原事件/访问对应。[SequentialMemoryGraph](../Common/PTX/Composition/SequentialMemoryGraph.lean) 再将每个真实访问通过生命周期映射到共同身份，并用实际出生初始化构造原 `ExecutionGraph` / `ByteGraph`。

前者是来源表示；最终流上下文使用后者。二者都没有第二套内存公理。有效访问必须满足 `Covers`，不能因部分映射而被静默删掉。历史写源仍是 `.event globalId`，每个共同身份的 W0 只来自实际输入或实际出生映像。

## API 控制边与内存可见性

[ExecutionContext](../Common/PTX/MemoryModel/ExecutionContext.lean) 有两种输入：

```lean
.single (observed : ObservedExecution kernel)
.stream (trace : SequentialTrace stages incoming final)
        (memory : SequentialMemoryPlan)
```

[ComponentConsistency](../Common/PTX/MemoryModel/ComponentConsistency.lean) 在这个输入域上定义唯一的见证图、base、cause 及 22 项约束：

```text
Consistent context = context.Admitted ∧ ∃ w, CandidateConstraints context w
B_stream = TC(B_original ∪ actual_API_edges ∪ logical_output_cut)
Sync_stream = original_completion_SW ∪ logical_output_cut
cause_stream = 原 proxy / synchronization / observation 公式使用 B_stream 和 Sync_stream
```

单启动的图、base、cause、准入、完成和输出按定义归约到原表示。流把实际相邻启动的 API 边与逻辑输出交接加入 base；不对逐字节 cause 取传递闭包。

[ExecutionContextRules](../Common/Proof/Composition/ExecutionContextRules.lean) 证明 API 边进入共同 base，并通过原 completion/proxy 路线连接可见性。该路线保留 `py ≠ tensormap`。API 边不能隐式刷新 tensormap proxy；原方向性 fence/范围/作用域要求继续有效。

中间阶段的 Observer 是论文输出/输入边界上的逻辑读，不是与后继 Kernel 并发的真实 host load。`outputCutSW` 依据同一实际 trace，连接已完成阶段的真实 Observer 站点与相邻实际启动。它进入 base，并作为原同步可见性公式的一个明确实例：同一物理字节的实际端点、proxy 和 `py ≠ tensormap` 条件全部保留。这也覆盖 Observer 与后继通过不同虚拟别名访问同一字节的交接。

只接 kernelEnd→kernelStart 而遗漏这道逻辑 cut，会使中间 b8 Observer 与后继宽 store 表面上无序，制造 mixed-size race 并关闭原内存规则。`stream_output_cut_excludes_byte_race` 在每个实际覆盖字节上排除该表示伪竞争，不假设 noMixed，不改 Kernel Pre。实际 Observer 站点到 cut 的生成和单启动无 cut 分别由 `completed_observer_output_cut`、`singleton_no_output_cut` 证明。它是论文输出/输入边界的数学表示，不宣称 CUDA API 会执行这些逻辑字节读取。

barrier、shuffle、MMA、ldmatrix、WGMMA 采用每个实际启动的协议视图：保留共同图的全部内存、关系、编号和同一匹配见证，只隐藏其他启动的非内存协议记录。WGMMA 使用真实执行寄存器前缀及共同 cause。其余约束直接检查共同图；原 mixed-size/taint 适用保护不变。

## 准入、已验闭环及剩余范围

流准入要求：启动编号互异、同设备、每阶段原能力检查、通用 TMA 实际输入来源协议、实际资源准入和终端对齐。`ComponentConsistent` 仅表示同一个关系/协议见证满足 22 项；最终 `Consistent` 还必须证明源与资源准入。

仍需完成：

1. 从实际 allocator / relocation / 状态空间资料生成并证明共同分配表及资源义务，不能把调用者给出的映射本身当作已认证来源。
2. 对真实多启动程序，源准入和共同地址性质应从实际程序推导；固定布局 MoE 已从原 Pre 构造同一共同关系见证并证明全部22项、Complete 与原 FinalSpec。其他历史和真实原生来源仍须各自完成，不能从 MoE 的具体布局外推。
3. 保留原 noMixedSizeRace 和 taint 保护，不能从全图受保护公理直接无条件投影出局部公理，不能向原 Pre 增加保护结论。
4. 可变 global tensor-map 的已表示 global-address 更新/发布/消费历史已接入完整源准入及同一 Consistent/Complete；原生opaque编码、其余字段与任意候选新鲜度仍未完成。TMA源能力量化任意实际成功调用，不能用一个碰巧成功的Oracle替代。

实际 MoE 的阶段契约组合保持。其 [HistoryResourceAdmissionProof](../Kernels/MoEPipeline/HistoryResourceAdmissionProof.lean) 已从三个真实阶段、原 arena 和实际 DirectHandoffs 推导全部七项 SourceAdmitted，并结合原 Config.Valid 得到 ExecutionContext.Admitted；证明不使用局部 Consistent、正确 Oracle 或新增 Kernel Pre。[HistoryObservationProof](../Kernels/MoEPipeline/HistoryObservationProof.lean) 将统一流输出逐 arena 字节对应到真实终端映像，保留原 FinalSpec。

[HistoryMemoryRaceProof](../Kernels/MoEPipeline/HistoryMemoryRaceProof.lean) 还从真实 generic/global32 访问、参数区无写入及同一/较早/较晚阶段 Observer 顺序，推导任意共同见证下整个 MoE 图的原 noMixedSizeRace。非相邻实际阶段只在 base 中拼接控制路径；逐字节 cause 仍使用一次原同步/proxy 公式。由此可在同一 CandidateConstraints 上启用原内存法则，没有加强 Kernel Pre 或修改保护。

[HistoryWriteRegionsProof](../Kernels/MoEPipeline/HistoryWriteRegionsProof.lean) 从实际候选、直接入口参数与原 Config.Valid 证明 Routing 仅写分配2，Experts 仅写7/8，Combine 仅写9。分数0/1、token4及权重5/6因此全程无实际写入，也无 taint；同一公共候选的原来源/值法则推出这些输入的任意实际读取等于流入口真实 W0。原 Kernel 的输入内容假设没有被用于这项区域证明。

[HistoryReadSourceProof](../Kernels/MoEPipeline/HistoryReadSourceProof.lean) 利用已推导的真实 Observer 顺序和同一原因果法则，排除较早 Observer 的未来写源及完成后的陈旧 W0 读源。[HistoryWriterUniquenessProof](../Kernels/MoEPipeline/HistoryWriterUniquenessProof.lean) 已证明同一物理字节的实际写事件和载荷唯一；只投影无条件程序点身份，不假定局部 Consistent。[HistoryObserverValueProof](../Kernels/MoEPipeline/HistoryObserverValueProof.lean) 由此推出真实 Observer 无 taint，并区分写者启动前的共同初始值与写者完成后的实际写值。[HistoryRawReadOrderingProof](../Kernels/MoEPipeline/HistoryRawReadOrderingProof.lean) 已将真实退出/API/启动路径接到跨阶段普通读写的逐字节 cause。具体 load 的完整四字节范围及生产者字节对应已由 [HistoryProducedInputProof](../Kernels/MoEPipeline/HistoryProducedInputProof.lean) 连接。进一步，[HistoryRoutingValueProof](../Kernels/MoEPipeline/HistoryRoutingValueProof.lean) 从原始分数初始化恢复真实 Routing 操作数与 route store 值；[HistoryExpertRouteValueProof](../Kernels/MoEPipeline/HistoryExpertRouteValueProof.lean) 证明实际 Experts route load 消费该真实产物，得到原始专家选择。Experts 的实际 token/权重读取、循环内积、未选专家写零及各单元真实 store 已完成；Combine 的实际消费和求和已连接。[HistoryCorrectnessProof](../Kernels/MoEPipeline/HistoryCorrectnessProof.lean) 已从同一个共同见证和原 InitialSpec 推导最终真实 Observer 的 FinalSpec，得到统一流 Consistent/Complete 下的全称正确性，不假定局部 Consistent。共同 rf/co/sc/匹配及同一候选的全部22项/Complete 已由 [HistoryNonvacuityProof](../Kernels/MoEPipeline/HistoryNonvacuityProof.lean) 构造，对每个原 Pre 证明联合非空洞性。

实际固定布局 MoE 的共同图全称正确性与逐 Pre 联合非空洞性现已在同一统一模型闭环；[证书入口](../Kernels/MoEPipeline/HistoryCorrectnessCertificate.lean) 同时检查原 Pre 可满足性。共同图证书已与当前公共模型整合重验，完整依赖与检查范围见验证记录。源码证明不等于完整论文/硬件行为包含关系。

共同见证的来源构造采用 [ForwardSingleWriterSourceRules](../Common/Proof/Witness/ForwardSingleWriterSourceRules.lean)：每个实际 read 单独选择先行的唯一 store，尚未来到该 store 时保留共同 W0。它只选择 rf/co，保留原操作、地址上下文及初始映像；在调用侧证明全部真实读值、写入唯一性和 po/cause 顺序后，可以推出原内存字段，包括存在的前向 from-read、single-copy atomicity 和 SC-per-location。这个证明组件不改变统一 Consistent、原 Kernel Pre 或异步协议，也不宣称所有 PTX 执行满足全局 SC。

实际构造由 [HistoryCandidateProof](../Kernels/MoEPipeline/HistoryCandidateProof.lean) 复用三个 Kernel 的真实候选；共同程序点、po/completion、API/output-cut 与完整 proxy/cause 的顺序另行证明。所有读取经实际分配图映射；[HistoryWitnessPayloadProof](../Kernels/MoEPipeline/HistoryWitnessPayloadProof.lean) 从真实 Observer 交接归纳每个前缀的根 W0/先行 store 来源，保留较早 Observer 对未来输出的初值读取。[HistoryWitnessProtocolsProof](../Kernels/MoEPipeline/HistoryWitnessProtocolsProof.lean) 组装全部原协议字段，最终同一个 trace 同时满足 Consistent 与 Complete。构造侧局部候选证据不加入原 Pre，也不筛选全称定理的任意 raw trace。

[跨启动 tensor-map 发布](PROXY_FENCE_CORRESPONDENCE.md#不同启动和实际共同历史) 已接入实际 trace.apiSW、共同 base/cause、独立启动环境和原有 guard；同一候选内存法则排除已发布写入以前的来源。完整 cause 的必要 acquire 范围由实际运行来源推出，不依赖 entry-only 准入。[TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md) 的实际两阶段源/资源准入及同一22项 Consistent/Complete 联合见证已完成。其普通描述符仍使用Oracle和原内存法则，不据一个存在性证书宣称任意候选的新鲜度。
