# 可变 tensor-map 的实际生产与消费

本目录保存一条跨启动描述符链所需的真实 PTX 与证明。生产者读取 host 传入的描述符地址和新 tensor 地址，执行整个128B对象的 `tensormap.replace.tile.global_address`，随后执行 generic→tensormap release。消费者在另一启动中读取固定参数，执行覆盖128B的 acquire，初始化本 CTA 的 mbarrier，并经 shared async proxy fence 发起2D TMA，等待16B传输完成后读取两个64位字，最终使 barrier 无效并退出。

这条执行使用同一公共模型：两个任意64位输入字对应的实际历史、同一个 rf/co/同步匹配、完整22项 `CandidateConstraints`、七项资源与输入源接纳、终端对齐以及同一历史的 `Consistent ∧ Complete` 已连接。具体通过范围以源码绑定检查记录为准。本目录同时给出联合非空洞性证书、任意完整候选的来源与未 taint 证明，以及整体原noMixed和原inputImage下无条件的描述符新鲜度；当前两阶段程序的完整端到端全称功能正确性已完成，范围为实际R1/R2和全部160个已分配global字节。没有向原 Kernel Pre 添加 Oracle、race/taint guard 或期望输出条件。

stream 的 TMA 源能力量化任意成功的公共调用，保留参数/普通存储两条实际读取路径、query变化、完整128B访问、64B对齐、允许的描述符存储及真实事件来源。普通 global 描述符仍由 Oracle 回答，再由同一22项关系及 proxy/完成规则约束；API 边界不自动刷新 tensormap。输入源能力不把某个程序的预期新鲜度当作普遍接纳条件。

| 文件 | 内容 |
| --- | --- |
| `producer.ptx`、`consumer.ptx` | 两个不同启动的实际程序；参数符号表示地址槽，运行时直接读取固定 host 字节。 |
| `ProducerSource.lean`、`ConsumerSource.lean` | 固定 parser 导出的完整源码 AST 与源文件哈希。 |
| `Model.lean` | 同一公共 Opcode 构造的程序、单线程启动、参数、互不重叠的分配和候选 Oracle。Oracle 定义只是提出一种执行，不是接受条件。 |
| `SourceProof.lean` | 完整模块解码结果与实际公共程序相等，及公共指令接纳。 |
| `ParameterProof.lean` | 参数原始字节、解码结果、地址有效性和零 Oracle 查询。 |
| `AccessProof.lean` | 描述符、共享字及 mbarrier 的完整足迹、分配与不同对齐要求。 |
| `ProducerProof.lean` | 两次实际参数加载、完整128B弱读、后续完整128B弱写、实际 release 和退出。 |
| `ProducerMemorySourceProof.lean` | 对任意完整生产者提取未知旧描述符、真实写事件和固定128B足迹，不预设旧值等于初始化。 |
| `ConsumerMemorySourceProof.lean` | 对任意完整消费者和任意有限轮询，从实际 TMA 构造推出全部写分量均属于本 CTA 的 shared 区，保留未知 map、元素宽度和数据。 |
| `ArbitraryLayoutSourceProof.lean` | 任意历史的实际事件局部 layout、分配身份和入口 W0；由真实映射排除 shared/参数字节冒充描述符物理写入。 |
| `ArbitraryProducerEventProof.lean` | 任意完整历史中的真实旧对象读/新对象写、内部 po/moral-strength、release、退出和 kernelEnd。 |
| `ArbitraryProducerReadProof.lean` | 无须 noMixed 即排除生产者描述符 taint；在原 noMixed 保护下，从唯一真实写入与原因果法则推出旧对象只能读 W0。 |
| `ArbitraryConsumerEventProof.lean` | 任意完整消费者的真实 acquire、descriptor issue/read、所属 layout 和实际跨启动 API 边；不固定 Observer 域长度或等待次数。 |
| `ArbitraryPublicationProof.lean` | 对每个真实描述符字节连接 release/API/ranged acquire/issue/data，量化任意完整历史，不预设 Consistent、noMixed 或 map 值。 |
| `ArbitraryDescriptorReadProof.lean` | 推导实际写字节、消费者描述符未 taint，以及原 noMixed 保护内的更新值；最终 Consistent 结论保留同一个全部22项见证。 |
| `ArbitraryControlSourceProof.lean` | 任意完整共同历史的全部真实 mbarrier 控制投影，保留未知 map 的 complete-tx 字节数与全部失败轮询。投影顺序不作为对象串行化顺序。 |
| `ArbitraryControlIdentityProof.lean` | 对任意有限等待次数证明控制事件无重复，并从真实图推出同一完整控制事件的 ID 唯一。 |
| `ArbitraryControlObjectProof.lean` | 从实际事件局部布局与分配映射推出所有控制操作的对象均为 shared 物理字节6:128。 |
| `ArbitraryControlMatchingProof.lean` | 将同一原 CandidateConstraints 的每个匹配条目连接真实控制事件、对象地址及原 apply 状态转移，不固定 phase 或完成位置。 |
| `ArbitraryControlSerializationProof.lean` | 原匹配历史恰为真实控制投影的排列，事件数为失败轮询次数+5；其他对象的匹配历史为空。最终结论复用同一 Consistent 见证。 |
| `ArbitraryControlAnchorsProof.lean` | 从原匹配历史定位真实初始化、到达、异步完成、成功等待和失效事件，并用原 programOrder 推出普通控制事件的索引链。 |
| `ArbitraryControlStepSourceProof.lean` | 分类每个原匹配条目的实际操作，证明初始化必须是第一步，排除隐藏的预初始化状态。 |
| `ArbitraryControlIntervalProof.lean` | 只在实际区间中省略已验证的等待转移，恢复原初始化计数、实际更新和成功等待的 phase 关系。 |
| `ArbitraryCompletionOrderProof.lean` | 由原状态转移排除完成晚于成功等待；完成在到达前或后两种情况均保留。 |
| `ArbitraryControlBudgetProof.lean` | 将两种真实更新顺序接到公共有符号预算守恒，推出实际完成先于等待且为16B；覆盖每个真实 complete-tx 记录和其中的 map，保持同一原 Consistent 见证。 |
| `ArbitraryWriteSourceProof.lean` | 将两个来源结论接到任意完整两阶段历史及其真实统一图；同一个 CandidateConstraints 见证的 programPoints 推出所有 global 写入均为事件5。 |
| `ProducerUnknownMapSourceProof.lean`、`ProducerCandidateSourceProof.lean` | 对任意 Oracle 和任意完整生产者候选，提取真实未知旧描述符，并把全部线程最终状态和事件归约到该描述符的实际五步运行；不先假定旧描述符等于初始化值。 |
| `ConsumerControlProof.lean` | 参数加载、范围 acquire、barrier 初始化、async fence 和16B期待计数。 |
| `ConsumerUnknownMapSourceProof.lean` | 对任意 Oracle 和任意已退出有限运行，证明实际描述符读取出现在完整线程事件中，并从公共 guard 推导未知描述符有效性；不预先固定 map、元素数、数据值或等待轮数，不据此宣称新鲜度。 |
| `ConsumerUnknownMapDataSourceProof.lean` | 从任意成功 TMA 调用推出源码中的零坐标、共享基址和 barrier，保留未知 map/数据/元素数；对任意完成运行，将真实描述符读取与真实 complete-tx 的字节数绑定到同一个未知 map。 |
| `ConsumerPollingStepSourceProof.lean`、`ConsumerPollingSourceProof.lean` | 从真实 wait/分支求值提取任意有限次失败轮询和第一次成功；完成性用于排除永远留在循环的有限候选，没有假定第一轮成功或给等待设定上限。 |
| `ConsumerCandidatePollingSourceProof.lean`、`ConsumerTailSourceProof.lean`、`ConsumerCandidateSourceProof.lean` | 同一个任意完整候选的 TMA 前缀、真实轮询、两次共享加载、失效和退出连接为整个事件列表；未知 map、TMA 数据效果、读值及轮询次数均保留，未预设传输16B或新鲜度。 |
| `ReplacementSelfSourceProof.lean` | 使用整对象准备形状及原输入映像的压缩单事件字节图，证明全部11项内存法则和 noMixed 仍允许自身写入作为读源，且读字节可不同于初始化。它是读取分量表示的边界诊断，不是解释器生成的双事件执行，也不是完整 CandidateConstraints/Consistent 执行反例。 |
| `ConsumerDataProof.lean` | TMA 的独立描述符读取与两个数据读取/共享写入事件。 |
| `ConsumerFinishProof.lean` | 实际等待、共享加载与 barrier 失效。 |
| `ExecutionProof.lean` | 从实际公共 run 逐步连接到退出、两个结果寄存器和查询计数。 |
| `ControlInventoryProof.lean` | 由整个共同事件图证明恰有五个 mbarrier 控制记录，观察事件不会伪造控制记录。 |
| `ControlEventProof.lean` | 五个实际控制事件的源身份及同一共享对象的物理分配。 |
| `ControlProtocolProof.lean` | 对该实际共同图证明完整 MBarrierProtocol，包括生命周期、等待、token 来源和阶段复用条件；base 序列化由 BaseOrderProof 单独证明。 |
| `MemoryPlanProof.lean` | 持久/私有分配、原始 W0 与按启动生效的映射；证明不同启动的私有存储不能混用。 |
| `WitnessProof.lean` | 对共同图选择一个 rf/co/同步匹配见证，并逐项建立其证据；见证定义不等于22项约束通过。 |
| `EventProof.lean` | 由实际 run 推出的事件正规形与每个启动的共同图查询。 |
| `LayoutProof.lean` | 每个历史事件的原启动地址图及其公共分配映射；描述符128字节保持物理身份。 |
| `PublicationEventProof.lean` | 更新、release/acquire、实际启动边界与异步描述符代理的真实身份。 |
| `PublicationBaseProof.lean` | 从原始公共 base 规则连接 release→API→acquire→实际异步读取。 |
| `PublicationProof.lean` | 在公共最终 cause 中逐字节连接128B描述符的实际发布路径；将旧对象读取逐字节连接原因果读源排除定理，明确保留原 noMixed 适用条件，不冒充无条件新鲜度证明。 |
| `HistoryProof.lean` | 提出两个实际执行的共同历史候选，连接真实观察交接、Complete 与相邻启动 API 边；22项总证明见 ComponentProof，最终接纳见 ConsistencyProof。 |
| `HistoryDomainProof.lean` | 后续共同历史所需的160个实际全局观察站点，证明覆盖全部已分配全局字节且不重复；不是新的 Observer 语义或一致性见证。 |
| `CandidateProof.lean` | 公共 ExecutionCandidate 的每个已启动线程均已退出；完整 Consistent 由后续 ConsistencyProof 组装。 |

| `ProjectionProof.lean` | 对原事件列表的通用 getter 正规形；保留全部 Observer 和原事件编号。 |
| `AsyncIssueProof.lean`、`AsyncIdentityProof.lean` | 证明实际两个 issue 及其数据/描述符代理身份，不混淆 mbarrier 完成与 bulk group。 |
| `BulkCompletionProof.lean`、`CopyMBarrierProof.lean` | 实际 complete-tx、作用域、成功等待与完整完成协议；未使用的 copy-mbarrier 分支从真实事件库存排除。 |
| `IdentityProof.lean`、`OwnershipProof.lean` | 原程序点与异步 slot 不重复、事件参与者正确、真实执行无 fault。 |
| `VocabularyProof.lean`、`InactiveProtocolProof.lean` | 根据实际程序证明未使用的 collective/placement getter 不存在，并在保留所有内存事件的逐启动视图中满足对应协议。 |
| `OrderInventoryProof.lean`、`EventOrdinalProof.lean` | 程序点、异步效果、边界和 Observer 的真实位置，用作已有关系的严格度量；不以列表先后生成语义边。 |
| `ReleaseInventoryProof.lean` | 内存操作没有 release facet，且不存在普通 fence；真实 mbarrier release 保留。 |
| `BaseOrderProof.lean`、`CauseOrderProof.lean` | 完整公共 base、API/输出交接、所有适用最终 cause 分支的顺序性质，以及同一 mbarrier 生命周期与 base 的兼容性。 |
| `WriteInventoryProof.lean`、`WriteBytesProof.lean` | 恰有三个实际写入足迹；证明每个物理字节最多一个实际写事件，128B descriptor 更新保留非原子读写语义。 |
| `ReadInventoryProof.lean`、`ReadAddressProof.lean` | 每次实际读取的足迹、物理身份、固定参数的私有启动 W0 和 tensor 的持久 W0。 |
| `PayloadSourceProof.lean`、`ReadSourceFactProof.lean`、`ReadPayloadProof.lean` | 给出每个实际读字节的初始源或先前写源，覆盖两个完整 Observer 域。 |
| `AssemblyProof.lean` | 在同一个见证下组装所有非 memory 字段，明确显示 memory 仍须提供证明。 |
| `ComponentProof.lean` | 接入完整 memory 证明，消去上行剩余前提，得到完整 CandidateConstraints 与 ComponentConsistent+Complete 的联合非空洞性；最终 stream 接纳由 ConsistencyProof 单独组装。 |

| `ResourceLayoutProof.lean` | 实际两个快照、完整存储类、分配映射恒等与每个实际访问的覆盖。 |
| `ResourceOwnerProof.lean` | 真实参数/CTA/持久对象的所有者及别名相容性，不以数值地址混合不同启动的私有存储。 |
| `ResourceAdmissionProof.lean` | 私有/持久出生与存活、持久地址身份、真实 Observer 输入交接、全部七项 SourceAdmitted、终端对齐和逐快照准入。 |
| `TensorMapInputSourceProof.lean` | 实际消费者使用普通可变 descriptor，且不属于更强的 immutable-entry 属性。 |
| `ConsistencyProof.lean` | 将通用TMA源能力、资源/输入准入、同一22项见证和 Complete 连接为完整 Consistent/Complete 联合非空洞性。 |

公共 `Common/Proof/Relations/ProxyMeasureRules.lean` 只提供适用于任意事件图的 proxy 路径严格度量引理；本目录专用的源程序、地址、见证和 payload 证明全部留在本目录。

阅读顺序：PTX → Model → SourceProof → ProducerProof/ConsumerControlProof/ConsumerDataProof → ExecutionProof → CandidateProof → History/Witness → Base/Cause/ReadPayload → ComponentProof → ResourceAdmission/ConsistencyProof。所有 Lean 检查仅在项目隔离环境运行；具体成功范围以实际检查回执为准。

规范依据为固定 [PTX ISA9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)：§9.7.10.29（弱整对象更新）、§9.7.15.4（定向 proxy fence）、§9.7.15.16（mbarrier 生命周期）及2D TMA指令章节。符号 tensor-map 字节沿用论文数学表示，不宣称对应未公开的驱动二进制编码。

通用TMA源协议及其任意调用证明分别见 Common/PTX/Composition/TensorMapSourceProtocol.lean 和 Common/Proof/Composition/TensorMapSourceProtocolRules.lean；SequentialTensorMapSourceRules 将其接到 stage 能力。它们不选择描述符值、rf/co 或 Post。

## 端到端证明的表示与语义边界

`completed_consumer_candidate_source` 已覆盖同一任意完整消费者的整个事件列表，包含任意有限次失败等待；它只证明执行来源，不选择 `rf/co`，也不证明未知描述符与初始化或生产者结果相同。

`ReplacementSelfSource.actual_initial_image_boundary` 说明不能将弱读写的准备形状压成一个执行编号。公共解释器生成两个完整128B弱访问，slot/phase 分别为0/0和1/1，保持同一指令及一次 query；不增加原子性。实际共同历史保留160个全局观察字节/启动，完整 mbarrier 协议、定向发布和全部22项约束均使用同一双事件执行。

`PublicationProof.actual_update_rejects_later_write` 保留原noMixed适用保护。该保护现已由 `accepted_actual_no_mixed_size_race` 从完整实际历史推出；原inputImage下的两次描述符读取未taint与旧/新值恢复因此没有额外前提。实际预算、完成观察和全部shared读写cause已接入；最终TMA数据值、实际R1/R2与全部已分配global输出均已证明。

## 任意完整历史的写入来源

上述三个来源模块量化任意初始图、普通数据 Oracle、有限执行步数、消费者等待轮数和 Observer 输出；不要求采用本目录非空洞性见证。`complete_trace_write_source` 覆盖两个实际启动的全部写事件，`complete_stream_global_write_source` 使用同一个分配计划和统一图。任意完整历史的实际生产者写入位于事件5；`accepted_stream_global_write_is_five` 再使用同一候选原有的 programPoints 唯一性，排除额外 global 写事件。没有增加准入条件或将预期读值放进 Oracle。

写入来源清单已接入全部实际写字节的物理分配分类，并用于整体原noMixed证明。原inputImage下的两次描述符读取已无条件恢复旧/新map；最终数据值、实际R1/R2和全部已分配global输出已证明。该入口自身的来源证据见 [tensor-history-write-source-check.json](../../../References/tensor-history-write-source-check.json)，整体结论见下方导读。

## 任意候选的描述符读取

使用同一个真实共同图，证明链为：事件局部 layout 与分配身份 → 描述符物理写入只能是事件5 → 生产者128B读/写的内部 po 与完整同址 generic 访问 → 旧对象读取未 taint；另一条链为真实 release → 实际 API 边 → 覆盖同一128B的 acquire → descriptor issue/data → 消费者读取未 taint。未 taint 的两项结论不要求全局 noMixed。

在原内存法则的全局 noMixed 保护内，生产者读取排除事件5这个后续来源，只能取入口 W0；消费者读取通过实际发布和初始化 coherence 排除 W0，只能取事件5。原 `inputImage` 因而恢复 `oldMap` 与 `newMap`。`consistent_initialized_descriptor_reads` 将所有字节的未 taint 和三个真实事件值放在同一个原22项见证中；没有对子启动分别假定 Consistent，也没有把最终 cause 传递闭包化。

**当前闭环范围：** `ArbitraryMemoryRegimeProof.consistent_initialized_descriptor_reads_unconditional` 在同一个原22项见证中推出整体noMixed和原inputImage下三个实际描述符事件的值，不再把原内存保护留作外部条件。完整TMA数据值、真实load结果及最终Observer/M现已通过下方完整证明接入；描述符新鲜度模块自身仍只证明其源码声明的范围。

## 任意候选的控制匹配来源

`complete_trace_control_source` 从原公共 run 提取整个共同图的控制事件：一次 initialize(1)、一次 arrive/expect_tx(16)、一次 complete_tx(map.transferBytes)、任意有限次失败 wait、一次成功 wait，以及一次 invalidate。即使数据 effects、map 或等待次数未知，也没有其他控制事件；这个投影保留源事件排列，不将该排列当成异步完成顺序。

`consistent_control_serialization_source` 使用同一个原22项见证，证明其 mbarrier 匹配历史与该真实控制投影互为排列，逐项保留原 lifecycle apply 状态转移。实际事件局部 layout 将它们全部定位到消费者 shared 对象6:128；其他对象历史为空。没有选择新的序列、限定 selectedPhase 或假定完成位于某次等待之前。

**尚需推导：** 原 protocol 的 programOrder、成功等待和计数转移现已推出完成先于成功等待，以及每个真实 complete-tx 和其中 map 的传输字节数均为16。完成在 arrive/expect_tx 前或后两种顺序保留。整体noMixed和实际完成可见性已接入；最终数据值、实际R1/R2和全部已分配global输出已证明。记录见 [tensor-history-control-source-check.json](../../../References/tensor-history-control-source-check.json)。

## 从实际协议推出完成预算

`actual_control_transfer_budget` 不假定完成顺序或字节数。初始化首先恢复 primary=0、pending=1、transactions=0。普通控制事件按原 programOrder 排序；原 matching 中实际 wait 的 apply 保持整个生命周期状态，因此只有已定位的 arrive/expect_tx 和 complete_tx 改变计数。若 complete_tx 在成功 wait 之后，成功 wait 前的正预算无法使 primary 前进，与原成功等待规则矛盾。

完成必在成功等待之前；它可以在 arrive/expect_tx 前或后。两种情况下均使用原有符号 transactions 转移，保留 complete_tx 先发生时允许的负余额。成功 primary wait 要求 phase 已前进，而原 finish 只能在预算清零时前进，因此实际 map.transferBytes=16。`accepted_actual_complete_tx_bytes` 覆盖每个真实完成记录，`accepted_actual_tma_map_bytes` 覆盖真实完成事件中的任意 map；不是只对某个展示用存在量 map 得出结论。所有结论都不依赖 noMixed、期望 Oracle、Observer 输出或预设的新描述符。

通用引理位于 Common/Proof/Execution/Collectives/MBarrierTraceStutterRules.lean 和 MBarrierSingleTransferRules.lean：前者只处理原匹配索引与实际等待区间，后者量化正预算 B 和完成量 C，支持两种原更新顺序。固定16B、v0单次到达与源码控制位置保留在本目录。同phase/lifetime的真实acquiring completion、shared字节cause和整体noMixed均已接入，最终数据值与完整输出已由下方功能证书证明。记录见 [tensor-history-control-budget-check.json](../../../References/tensor-history-control-budget-check.json)。

## 任意候选的完成观察与 shared 竞争

这里处理任意完整的两阶段实际执行，使用原 Consistent 的同一个匹配见证；不选择预期 Oracle、描述符或轮询次数。

1. 从实际计数转移推出完成所在 primary 为0、成功 wait 选择 phase0；从原程序顺序推出 invalidation 在成功等待之后，因此两者 epoch 相同。
2. 原完成协议提供真实 issue 与 complete-tx 的来源关系。将上面的事实接入 `observesBulkCompletion`、release.cluster/本 CTA 作用域和 acquire wait，得到原 `bulkAcquiringCompletion`。
3. 所有实际 shared 写入均属于该 issue 的数据效果；所有实际 shared 读取均来自成功等待后的两条 load。真实布局保证同一物理 shared 字节具有相同的本 CTA 虚拟地址。
4. 通过原 bulk-completion cause 分支逐字节得到写入先于读取，排除这两类读写竞争。该完成前缀不加入 base 的传递闭包，字节 cause 也不取传递闭包。
5. 任意两个实际 shared 写入使用同一次真实描述符读取确定的元素宽度，并保持自然对齐；发生重叠时足迹完全相同。因此 shared 分配上的所有实际 race 均为 uniform size。

| 文件 | 用途 |
| --- | --- |
| `ArbitraryControlPhaseProof.lean` | 从原匹配历史推导完成 primary、wait 的 selectedPhase 和等待前的生命周期；连接原完成观察谓词。 |
| `ArbitraryControlAcquireProof.lean` | 从原完成协议恢复实际 issue、作用域和 acquire，并保留实际异步 identity。 |
| `ArbitrarySharedWriteAcquireProof.lean` | 覆盖所有实际 shared 写入的 TMA 来源、async proxy 和完成 acquire。 |
| `ArbitrarySharedReadSourceProof.lean` | 排除参数、描述符、全局 TMA 读和 Observer，保留实际成功等待与其后的两条 shared load。 |
| `ArbitrarySharedReadOrderProof.lean` | 将任意有限轮询的实际读取连接到同一个成功等待的原 po。 |
| `ArbitrarySharedVisibilityProof.lean` | 核对本 CTA 的事件局部物理映射，推出同字节写读 cause 和双向无 race。 |
| `ArbitrarySharedRaceRegimeProof.lean` | 从同一次实际 map 推导全部 shared 写入的共同宽度/对齐，证明 shared race 的 uniform-size 义务。 |

公共 `Common/Proof/Execution/State/ObservedReadSourceRules.lean` 仅说明任意 Kernel 的非全局读取不能来自全局 Observer；本目录的程序、地址、phase0/预算16等结论均留在本目录。

以上完成shared分配的适用义务，并已与下述global/API/Observer清单合并为整体原 `noMixedSizeRace`。原inputImage下未知map已无条件恢复为更新对象；最终数据值、实际寄存器结果及端到端输出已由下方功能证书证明。

## 整体内存保护与无条件新鲜度

证明链使用任意完整实际历史和同一原22项见证，保留两份PTX及原初始化：

1. 保留真实load的地址来源，证明两个tail load只能读取本CTA shared。global读取完整分类为生产者128B描述符、消费者128B描述符、真实TMA数据效果及两个完整Observer域。
2. 对TMA数据读取，使用真实producer exit→API→consumer start→issue→data路径；对Observer，使用其所属实际启动的完成边界。原tensormap-proxy例外保持，API不替代描述符定向发布。
3. 描述符读写都是完整128B，重叠时尺寸一致；数据/Observer读写由上面的实际完成cause排除race；shared读写/写写由上一节处理。
4. 所有真实写字节仅在descriptor分配0或消费者shared分配6，其他物理分配不能产生写冲突。因此 `accepted_actual_no_mixed_size_race` 推出整体原保护。
5. 在原 `inputImage first second` 下应用原读源/读值条款，得到生产者读取 `oldMap`、更新为 `newMap`、消费者读取 `newMap`。`consistent_initialized_descriptor_reads_unconditional` 将保护和三个实际事件值保留在同一个原Consistent见证中。

| 文件 | 用途 |
| --- | --- |
| `ConsumerTailAddressSourceProof.lean` | 从真实load求值保留shared地址空间，并贯穿同一任意完整消费者事件列表。 |
| `ArbitraryGlobalReadSourceProof.lean` | 完整分类两个实际启动及其Observer的全部global读取。 |
| `ArbitraryDataReadCompletionProof.lean` | 定位真实数据issue，连接实际producer完成/API与consumer数据读取的原cause。 |
| `ArbitraryObserverCompletionProof.lean` | 恢复消费者真实exit/end，为两个实际Observer域连接原完成可见性。 |
| `ArbitraryGlobalRaceRegimeProof.lean` | 覆盖全部descriptor分配冲突：128B描述符访问uniform，TMA数据/Observer读写由cause排除race。 |
| `ArbitraryMemoryRegimeProof.lean` | 全部写字节物理分类、整体原noMixed证明和原inputImage下无条件描述符新鲜度。 |

公共 `Common/Proof/Execution/State/ObservedMemorySourceRules.lean` 只分类任意Kernel观察图的内存事件来源，不包含此程序的地址或规约。

当前两阶段程序的真实TMA输入/共享数据值、两个load的寄存器结果和全部已分配global Observer/最终M输出已完成。论文其他必要机制及原生接口的全部对应仍未完成。没有新增测试程序或Oracle/Observer候选，原Kernel Pre和模型约束保持。整体保护证据见 [tensor-history-memory-regime-check.json](../../../References/tensor-history-memory-regime-check.json)；完整功能证据见 [tensor-history-functional-check.json](../../../References/tensor-history-functional-check.json)。


## 完整功能正确性与原有见证复用

证明量化原 `inputImage first second` 下任意实际完整历史。Oracle、执行步数、有限失败轮询和实际Observer域均不固定，也不额外要求race/taint保护。

```text
实际解释器完整来源
  → 整体原noMixed + 描述符oldMap/newMap新鲜度
  → tensor没有写入、未taint，原读源/读值法则推出同一W0的输入字节
  → 两组真实TMA读/写效果携带first与second
  → 原完成观察/acquire和非传递cause，推出真实shared读取的字节值
  → unsigned64类型来源 + integerBytes注入性，推出最终R1=first、R2=second
  → 实际完整Observer域的读源/读值 + 原TerminalAligned，推出最终M
```

`HistoryFunctionalPost` 包含两个部分：消费者所有实际启动线程的R1/R2，以及最终M中全部已分配global输出：128B更新描述符、16B原tensor和16B新tensor。原tensor保持原输入图中的3/7，新tensor保持任意first/second。未分配或私有字节不属于该global输出规约。

`consistent_complete_history_correct` 对任意原Consistent/Complete历史证明上述Post。`functional_joint_nonvacuity` 直接复用原 `history` 的完整Consistent/Complete候选，并应用该全称定理；没有新建Oracle或Observer见证，也没有将 `proposedOutput` 加入全称证明前提。

| 文件 | 用途 |
| --- | --- |
| `AcceptedConsumerMapSourceProof.lean` | 将已证明的新鲜度连接到真实消费者Oracle答案、完整source列表、实际事件局部layout和全部shared写入来源。 |
| `AcceptedTensorInputValueProof.lean` | 由真实写入分类排除两个tensor的写入/taint，使用原保护内的读源/读值条款推导入口W0字节。 |
| `ConsumerElementDataSourceProof.lean` | 反演真实两元素TMA求值，保留两次普通byte输入、四次真实访问构造和完整四事件列表。 |
| `AcceptedElementPayloadProof.lean` | 将每个真实输入元素的字节映射到tensor分配2，推出完整编码载荷。 |
| `AcceptedConsumerDataValueProof.lean` | 组合实际输入字节与求值来源，推出两组复制效果及Oracle答案；这些答案是结论。 |
| `AcceptedSharedWriteValueProof.lean` | 从完整来源和原async-origin唯一性确定两个实际store、每个写字节的值及唯一写入者。 |
| `AcceptedSharedReadValueProof.lean` | 构造真实写字节，推出shared load未taint，并由完成cause与原coherence排除读取W0。 |
| `ConsumerTailWordSourceProof.lean` | 从真实u64 load保留未知word、完整访问、Oracle来源及状态/寄存器更新，覆盖任意有限轮询。 |
| `ConsumerRegisterCorrectnessProof.lean` | 用整数编码注入性解码实际load字节，并连接到消费者全部实际线程的最终R1/R2。 |
| `AcceptedObserverValueProof.lean` | 推导实际global Observer未taint及其描述符字节读取值，保留API与tensormap例外。 |
| `ConsumerObservedCorrectnessProof.lean` | 使用实际Observer域的覆盖性、真实位置及layout，推出全部160B观察载荷。 |
| `FunctionalCorrectnessProof.lean` | 组合实际寄存器和最终M的全称功能定理，并复用既有同候选联合非空洞性。 |

公共 `Common/Proof/Values/IntegerTypedMemorySourceRules.lean` 只反演任意声明宽度的unsigned内存值，不包含此Kernel的地址、线程、map或规约。

该证书证明当前两份PTX的完整功能结果。它不认证完整论文/ISA模型、原生opaque tensor-map位编码、其他字段或所有传输模式。后续回到通用模型必要机制的对应与原生接口实际缺口，保留已验异步语义，不增加非必要边界程序或见证。记录见 [tensor-history-functional-check.json](../../../References/tensor-history-functional-check.json)。
