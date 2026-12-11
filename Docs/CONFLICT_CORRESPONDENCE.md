# 冲突定义与实际访存事件的对应

固定依据为 [PTX ISA9.4 §8.2.1、§8.7.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations-conflict-and-data-races)。规范通过虚拟地址区间定义重叠；两个重叠操作中至少一个为写入时，两者冲突。rf/co 等模型关系则按物理字节索引。这两个表示之间需要连接，不能仅因定义形式相似就认定一致。

## 对应结论

[ConflictSpecification](../Common/Proof/Correspondence/ConflictSpecification.lean) 独立定义：

```text
VirtualConflictSpecification g x y :=
  x ≠ y ∧ virtualOverlap g x y ∧ (x 有写入分量 ∨ y 有写入分量)
```

对给定 x、y，若这两个操作形状合法，且其读写分量的每个虚拟字节均有物理映射，则：

```text
g.conflict x y ↔ VirtualConflictSpecification g x y
```

合法形状保证同一原子操作的读写分量覆盖同一区间。反向证明选择真实重叠地址，再用映射获得物理字节，构造现有物理字节冲突。无需映射单射，也不要求图中其他操作满足额外前提。该证明没有修改 conflict、CandidateConstraints 或 Kernel Pre。

## 连接解释器实际事件

[ConflictEventRules](../Common/Proof/Execution/State/ConflictEventRules.lean) 从公共解释器成功执行的普通标量 load/store 推出：实际事件位置存在对应操作，该操作形状合法，且其全部访存字节已经映射。映射来源是实际 makeMemoryAccess 的检查，不是用户需要另行假设的正确 Oracle 或输入条件。图与执行环境采用相同 layout 的等式仅对齐两种表示。

evalStore_load_conflict_iff_virtual 将上述等价直接用于同一个实际执行图中的成功 store/load 两条指令。其前提保留实际 eval 成功结果及事件在图中的位置，不另设解释器。下面的公共运行不变量将所需前提贯穿所有当前 Opcode，不再局限于普通标量事件。

[ConflictMapping](../Tests/MemoryModel/ConflictMapping.lean) 检查映射前提的必要性：一个刻意没有任何物理映射的关系级图仍有虚拟冲突，却没有物理字节冲突。另一个结论证明成功 makeMemoryAccess 必有映射字节，因此不会产生这种完全未映射访问。这个反例是非法关系组件边界，不是可执行 PTX、完整 Consistent/Complete 候选或 GPU 行为。

## Atomic 与 bulk 的实际事件前提

[AtomicMemoryCorrespondence](../Common/Proof/Correspondence/AtomicMemoryCorrespondence.lean)从任意成功 evalAtomic 的真实新增访存事件推导：操作形状合法、读写分量都已映射，且读写覆盖同一完整虚拟区间。区间关系来自实际 wellFormed 检查，映射来自两次实际 makeMemoryAccess，不是新增的 Kernel Pre 或 Oracle 正确性假设。保留实际 RMW 单一事件身份。

[BulkMemoryCorrespondence](../Common/Proof/Correspondence/BulkMemoryCorrespondence.lean)从任意成功 bulkCopyChunk 及完整 evalBulkCopy 推导同类前提，覆盖 incoming/outgoing 路线：新增的实际访存操作合法，每个分量大小16字节、基址自然对齐16字节且全部字节已映射。issue/complete-tx 控制记录不会被当成访存操作；原有 source/destination 数据传输、query、逻辑身份及完成规则保持。

固定 [PTX9.4 §9.7.10.28.4.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-bulk)明确为 relaxed bulk 指定按 .type 的元素原子大小；当前已表示的 .b128 对应16字节，不能直接套用普通标量至多8字节的分解规则。前端已经要求该形式的 PTX9.3及 sm_90a/受支持10x或11x family 能力。该局部核对没有扩大当前支持的 route/限定符集合。

对于 weak bulk，定理只描述目前实现的16字节事件分组及其实际检查，不宣称它与所有 ISA 分解方式等价。[现有 async_weak_not_strong](../Common/Proof/Execution/Collectives/AsyncWeakMemoryRules.lean)表明实际无 po 点且无 effective scope 的弱异步事件不会获得 morally-strong 关系，因此不能仅凭分组大小推断16字节 single-copy atomicity；完整弱分解及 race/coherence 联合对应仍待审核。

上述两类事件的结论由以下统一来源证明复用。

## 所有当前 Opcode 到完整执行图

[MemoryEventInvariantRules](../Common/Proof/Execution/Memory/MemoryEventInvariantRules.lean)定义证明侧性质 MemoryEventsWellFormedAndMapped：列表中每个实际访存操作形状合法，且每个读写分量的所有虚拟字节都有物理映射。它不是新的 Consistent 约束、支持范围筛选或 Kernel Pre。

普通标量、向量、寄存器宽度转换、atomic 和 bulk 均从实际成功调用及 makeMemoryAccess 检查保持该性质。[VectorComponentProvenance](../Common/Proof/Execution/Memory/VectorComponentProvenance.lean)同时保留分量地址/宽度/排列及实际合法性/映射信息。[CollectiveMemoryEventInvariantRules](../Common/Proof/Execution/Collectives/CollectiveMemoryEventInvariantRules.lean)复用 ldmatrix、WGMMA、TMA 描述符/数据及 cp.async 的真实读取与事件来源；[ControlMemoryEventInvariantRules](../Common/Proof/Execution/State/ControlMemoryEventInvariantRules.lean)证明 mbarrier、shuffle、寄存器 MMA、proxy fence、copy-mbarrier 和普通 barrier 不新增访存事件。控制记录没有被伪装成访存，WGMMA 数据也没有因 issue 而额外获得可见性。

[UnifiedMemoryEventInvariantRules](../Common/Proof/Execution/State/UnifiedMemoryEventInvariantRules.lean)覆盖 Opcode 的每个构造，再经真实 step/tick/run 归纳。定理 run_memory_ready 对任意程序、Oracle、线程及任意有限步数成立，包含谓词为假、已退出和故障前缀；不要求 dataProfile、额外指令子集、Consistent、Complete 或输入规约。

[GraphMemoryEventInvariantRules](../Common/Proof/Execution/Memory/GraphMemoryEventInvariantRules.lean)把同一性质贯穿所有线程的实际事件拼接，再连接原有同步观察事件。观察访问的映射仅来自既有 domain.resolved；该证明不设定观察结果，也不新增非空洞性见证。对任意实际 ObservedExecution 和任意 rf/co/sc，得到：

~~~text
graph_memory_ready:
  每个图中访存操作均合法，且全部访问字节已映射

graph_conflict_iff_virtual:
  (e.toGraph rf co sc).toByteGraph.conflict x y
    ↔ VirtualConflictSpecification (e.toGraph rf co sc).toByteGraph x y
~~~

因此，完整实际图中的冲突表示等价不再需要额外提供操作形状或映射假设。结论覆盖当前模型已表示的每种事件来源；它不扩大已支持的 PTX 形式，也不认证 weak bulk 的全部 ISA 分解、实际 cause/race/taint 或整组 coherence 约束。

## Observation 链与实际 cause 的端点

[ObservationIntervalRules](../Common/Proof/Observation/ObservationIntervalRules.lean)证明：Observation 的直接 morally-strong 边与仅允许 RMW 的中间节点，使整条链保留完整虚拟访问区间和 proxy。证明没有把 scope 包含关系或 morally strong 当作传递关系。对于完整公共模型实际生成的图，graph_observation_accessesAddress_iff 进一步证明链的两端访问同一组虚拟地址及其物理映射；端点合法性由真实 run 推出，不增加 Pre、Consistent、Complete 或指令子集前提。

[CauseEndpointRules](../Common/Proof/Relations/CauseEndpointRules.lean)将这个结果用于最终实际 wgmmaAwareCause：其显式双向/方向性 proxy、API、bulk、group wait、copy-mbarrier、WGMMA 和 descriptor 完成分支均保留两端真实地址；Observation 前缀将桥接源地址传回原始源操作。因此，同一个 ConsistencyWitness.cause e byte x y 的两个端点均实际访问 byte，并各自具有真实读/写分量与该字节 payload。该性质对任意实际候选、Oracle、有限前缀和关系见证成立，检查 CandidateConstraints 之前就可推出。

这些是实际完整 cause 的来源与局部性结论，不是逐字节 cause 相同、cause 可传递或完整 ISA 行为包含证明。尤其，固定 PTX9.4 §9.7.15.4 的方向性 acquire 只保证指定128字节范围；Observation 保留完整区间不能替代后续范围受限 bridge 的逐项核对。不能以额外 uniform-cause 假设加强 Kernel Pre。

[TensormapCauseRules](../Common/Proof/Relations/TensormapCauseRules.lean)已将范围义务连接到完整实际 cause：任意 generic→tensormap 因果边只能由原方向性发布路径及可选 Observation 前缀产生，实际 acquire 必须覆盖目的真实字节。依据为全部当前 Opcode/任意有限运行的 fence 元数据来源，而非新增 Consistent 字段。这个分类仍不表示不同字节的 cause 相同，也不补齐全部发布通信/别名与 memory/coherence 的独立对应，详见 [PROXY_FENCE_CORRESPONDENCE](PROXY_FENCE_CORRESPONDENCE.md)。

## 字节 race 与操作投影的比较

[RaceSpecification](../Common/Proof/Correspondence/RaceSpecification.lean)显式定义 ByteUnionCause(x,y) := ∃byte, cause(byte,x,y)，再以虚拟冲突、该投影中双向均无因果边及非 morally strong 定义 OperationRaceSpecification。它是比较谓词，未替换实际字节 cause，也不声称该投影已经等于 ISA 的完整操作因果关系。

在比较端点形状合法、字节已映射时，OperationRaceSpecification 蕴含当前 dataRace。因此当前 noMixedSizeRace 蕴含按上述操作投影写出的 no-mixed 条件；按该投影定义的两类 taint 也蕴含当前 tainted。逆向 race 等价额外需要：任一字节上的因果边能传递到该操作对的每个冲突字节。模型没有假定这个性质，更没有把它加到 Kernel Pre。

[RaceProjection](../Tests/MemoryModel/RaceProjection.lean)展示为什么不能省略该义务：两个形状合法、完整重叠且已映射的操作，在字节0有显式因果边、字节1没有；当前字节模型仍在字节1检测到 race，但按 ByteUnionCause 投影后操作对已排序。这个关系级边界显式提供 cause，不是实际集成 cause、完整候选或硬件反例。它证明无条件的投影等价不成立，尚未证明实际解释器与协议会生成该情形。

这些单向包含也不等于整组内存公理的行为包含证明。CoherenceRaceFreedom 同样依赖具体字节 race，必须连同 co、rf、实际 cause 及适用保护共同审核，不能仅由 taint 或 no-mixed 的单向比较宣称整模型可靠。

## 普通访存范围的 race/taint 双向对应

[OrdinaryRaceCorrespondence](../Common/Proof/Correspondence/OrdinaryRaceCorrespondence.lean)进一步使用同一个实际 wgmmaAwareCause，而不是任意给定的 cause。在实际图中没有 mbarrier、asyncWait 和 proxyFence 事件时，所有指令特定完成与显式 proxy 切换分支都由原定义排除。API 同步仍在原 base 中；普通 barrier、release/acquire、SC 或其他已经形成的 base 边没有被删除。此时任一实际字节 cause 都可还原成与物理字节无关的 base 边，或 Observation 前缀加 base 边。

对于同为 generic 且完全重叠的操作对，任何实际冲突字节都能选择两端共同的虚拟地址，无需 layout 单射。Observation 前缀保留区间和 proxy，因而上述次序可重建到每个冲突字节。这里的 uniform-byte transfer 是证明结论，不是新增的 Pre 或 Consistent 字段；它只适用于上述实际事件范围，不能推广到带范围的 proxy acquire。

据此，同一实际 cause 的 dataRace 与 OperationRaceSpecification 对统一大小的 generic 端点双向等价。tainted 的读写及写写两类分支本来就包含 uniformSize，所以当图中访存均为 generic 时，两类 taint 整体双向等价。ConsistencyWitness 的包装定理从实际 run/Observer 的 graph_memory_ready 推出合法性和映射，不把这些条件交给 Kernel Pre。

[TwoThreadAdd/RaceCorrespondence](../Kernels/TwoThreadAdd/RaceCorrespondence.lean)从任意完成的原执行提取实际事件清单和 generic 标记，进而证明对任意 rf/co/sc/协议匹配见证、任意 read 和物理 byte 的 taint 对应。它不依赖原 Pre、Consistent 或特定非空洞性见证，也没有新建执行程序或改动原证明。

上述结果仍以 ByteUnionCause 为操作比较关系；未认证其等于全部 ISA 操作因果关系。非统一大小 race 的 guard、范围受限/跨 proxy 路径、以及与 coherence 等全部约束的联合对应仍未完成，不能据此宣称整组 MemoryAxioms 或完整模型已经等价。

## 保留全部完成协议的统一大小转移与联合约束

[UniformProxyTransferRules](../Common/Proof/Relations/UniformProxyTransferRules.lean)利用实际 fence 记录来源证明双向 fence 没有字节 range，状态空间覆盖对同一操作的各个字节保持。九类双向/alias 路径因此可转移到另一个两端共同访问的真实虚拟字节；不要求 layout 单射，也不删除原 scope、CTA、base 或 fence 条件。

[UniformCauseTransferRules](../Common/Proof/Relations/UniformCauseTransferRules.lean)逐项覆盖最终模型中全部现有 proxy/完成分支，保留相同的逻辑身份、wait、匹配、完成与 base 保护，再处理原 Observation 前缀。只要目的操作不是 tensormap，同一个共同虚拟字节即可重建原因果边；完全重叠的访问由此在每个冲突字节上导出 cause 转移。该结论允许图中存在 proxy fence、mbarrier、bulk、copy 和 WGMMA 完成，已经不依赖“没有异步操作”的条件。带范围的 tensormap 发布仍保留上一节的实际 acquire 范围义务。

[UniformRaceCoherenceCorrespondence](../Common/Proof/Correspondence/UniformRaceCoherenceCorrespondence.lean)据此证明非 tensormap 统一大小操作对的 race 双向对应，并把读源、读值和 coherence-race 三项约束一起比较。比较保留原图、同一 rf/co、同一 cause 和原 noMixedSizeRace 适用条件；OperationReadSourceSpecification、OperationValueAgreementSpecification、OperationCoherenceRaceSpecification 仅为证明侧比较谓词，未加入另一套 Consistent。

关系级 taint 与三项联合比较以 UniformConflictsAvoidTensorMap 表示完全重叠的冲突操作对没有 tensormap 端点。[GraphMemoryWidthRules](../Common/Proof/Execution/Memory/GraphMemoryWidthRules.lean)在显式 ProgramReadOnlyTensorMaps 程序范围内，从真实执行推导这一性质，并贯穿任意有限 run、线程拼接及原有观察事件。128B描述符更新不满足原小写入前提，不能据此排除其统一大小冲突。因此，对上述程序的实际 ObservedExecution 不再需要额外提供该形状假设；它也没有被加入 Kernel Pre、准入或 CandidateConstraints。原字节 mixed-size guard 与另一套操作级 guard 的等价仍未证明。

[TwoThreadAdd](../Kernels/TwoThreadAdd/CoherenceCorrespondence.lean)和[SimpleMegakernel](../Kernels/SimpleMegakernel/CoherenceCorrespondence.lean)已从各自任意完成执行的原事件清单推出 generic 标记及原 noMixedSizeRace，再对同一 CandidateConstraints 见证取得上述三项操作比较结论；没有新增 Pre、正确 Oracle、untainted 或外部 noMixed 假设。原正确性和联合非空洞性证书保持。

这仍是对显式 ByteUnionCause 投影的比较，不认证该投影等于独立的完整 ISA 因果关系。其余公理的联合对应、其他访问分解的 ISA 对应、非统一大小 guard 与方向性发布/别名协议仍待完善。

## 真实事件宽度与通用比较

[TensorMapConflictShape](../Common/Proof/Correspondence/TensorMapConflictShape.lean)使用证明侧性质 TensorMapWidthSeparated：

~~~text
每个 write 分量的 size ≤16
proxy = tensormap ⇒ 存在128B read，且 write = none
~~~

[ScalarMemoryWidthRules](../Common/Proof/Execution/Memory/ScalarMemoryWidthRules.lean)、[VectorMemoryWidthRules](../Common/Proof/Execution/Memory/VectorMemoryWidthRules.lean)及[AtomicCopyMemoryWidthRules](../Common/Proof/Execution/State/AtomicCopyMemoryWidthRules.lean)从成功的真实 evaluator 推导该性质：普通标量/向量分量至多8B，atomic 编码至多16B，cp.async 目的分量为4/8/16B，bulk 分量为16B。寄存器扩展/截断复用原访存事件，不生成更宽的内存操作。

[CollectiveMemoryWidthRules](../Common/Proof/Execution/Collectives/CollectiveMemoryWidthRules.lean)连接现有 ldmatrix、WGMMA、TMA 描述符及数据事件来源：矩阵读取不产生写入；TMA 数据分量至多8B，描述符读取为只读128B tensormap 事件。控制 Opcode 复用原“不新增访存事件”证明。[UnifiedMemoryWidthRules](../Common/Proof/Execution/State/UnifiedMemoryWidthRules.lean)显式覆盖无描述符更新的 Opcode，再经同一个 step/tick/run 归纳；已退出、故障前缀和假谓词均包括在内。全运行定理显式要求 ProgramReadOnlyTensorMaps，不要求 Pre、Consistent、Complete、正确 Oracle 或映射单射；该分类属于共享证明的适用范围，不进入运行准入或候选约束。

如果完全重叠的冲突操作对中有 tensor-map 读取，另一端必须存在同为128B的写入，与实际写入至多16B矛盾。这给出 graph_uniform_conflicts_avoid_tensormap。原观察事件仅被用于“只读 generic”事件分类；没有证明新的观察输出、可见性或存在性见证。

[ActualRaceCoherenceCorrespondence](../Common/Proof/Correspondence/ActualRaceCoherenceCorrespondence.lean)因此对无描述符更新程序的任意实际 ObservedExecution、任意 rf/co/sc 和协议匹配见证，给出统一大小 race 及两类 taint 与显式操作投影的双向比较。读源、读值、coherence-race 三项在同一关系见证和原 noMixedSizeRace 保护下联合等价。CandidateConstraints.operation_read_value_coherence_actual 和 Consistent.operation_read_value_coherence_actual 将这个结果连接同一已接受候选，后者保留原适用保护作为蕴含，不增加 Kernel Pre。

这些结论覆盖当前已表示的实际事件来源，没有扩大指令准入，也不证明 ByteUnionCause 就是独立的完整 ISA 操作因果关系。未来新增更宽写入或新的 tensor-map 事件来源时，需要重新证明相应实际事件性质，不能把当前宽度结论变成静默拒绝新形式的模型规则。

## 操作地址表达

[操作因果对应](OPERATION_CAUSALITY.md)已经将当前全部显式/方向性/API/完成路线及 Observation 前缀写成无字节 cause 参数的 OperationCausalitySpecification，并与完整实际 cause 的操作投影双向对应。定义直接保留虚拟地址、物理别名及真实协议条件；实际 ObservedExecution 不需外部合法性假设。在显式无描述符更新程序范围中，统一大小 race、两类 taint 和同一候选的三项联合内存比较已连接该表达，原 noMixedSizeRace 保护保持。此结果不认证全部基本协议与 ISA 的独立对应；操作级 mixed-size 保护目前只有原字节保护推出它的方向，不能替换原模型保护。

## 未完成边界

当前认证了 conflict 表示、全部当前 Opcode/实际图的合法性/映射；宽度接入和统一大小 race、两类 taint 及三项联合约束的操作投影比较显式限于无描述符更新程序；完整独立 ISA race/taint/cause 对应仍未认证。最终字节 cause 还依赖地址/proxy 路径及完成规则；不能把上述存在某个冲突字节的等价直接提升为字节 race、全局 mixed-size guard 或 taint 的等价。也未修改论文的 mixed-size 适用保护、NTA/Fence-SC 省略或已验证的异步语义。

当前 10 个原规约 Kernel 与实际 MoE 组合的来源闭包未改变；新证明模块通过当前源码检查后由项目 Audit 审计。验证范围以 [validation.json](../validation.json) 和 [verification.json](../References/verification.json) 为准。

[保留字节覆盖的整组内存表达](ADDRESS_INDEXED_MEMORY.md)已将当前 cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段与虚拟地址/协议路径双向对应，并连接同一 CandidateConstraints/Consistent 见证。这里保留指定字节的范围信息；任意字节操作投影的保护逆向仍未认证。五个不依赖 cause 的字段原样复用，基本协议/字段与完整ISA的独立对应仍需审核；没有修改运行约束或 Pre。
