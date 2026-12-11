# 通信分量、RMW 身份与 Table20 的 read 分类

固定依据是 [PTX ISA9.4 / CUDA13.4.2 §8.9.7](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#communication-order)的三类通信，以及[Table20](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#operation-types)的操作分类。本页核对当前公共图的身份与来源编码。公共执行已表示弱描述符更新；22项候选约束保持。

## 先区分分量与操作

[RMW](../Common/PTX/MemoryModel/ByteGraph.lean)在公共图中具有一个操作编号，同时保留 read/write 两个数据分量。[CommunicationFacetSpecification](../Common/Proof/Correspondence/CommunicationFacetSpecification.lean)将分量顶点写成 (operation, read/write)，显式声明三种带类型的边：

~~~text
W.write → R.read    : rf(b, W, R)，W/R 确实写/读 b
W.write → W'.write  : co(b, W, W')，两端确实写 b
R.read  → W.write   : rf(b, S, R) ∧ co(b, S, W)，R/W 确实读/写 b
~~~

S 可以是显式初始化来源。这里没有假设 payload 相等；取值保证仍由原 read/value 法则及其适用条件提供。此分量层包含 red 计算 RMW 结果所需的内部读取，不能把它直接称为 Table20 的普通 READ 操作。

投影回操作编号时，WR 与 WW 边全部保留，包括自 RF、自 co。只去掉同一操作内部的 RW 边；否则一个从初始化读取并更新内存的正常 RMW，就会因内部 read→write 被误判为操作顺序自环。

communication_iff_typed_facet_projection 在原 rf/co 端点类型约束下，证明该带类型投影与当前 communication 双向等价。communication_projection_omits_only_internal_read_write 进一步使用访存合法性，证明被隐藏的边属于原子/归约 RMW 或显式 tensorMapReplace 弱更新；malformed load/store 不能借此隐藏错误边。其中 tensorMapReplace 复合记录仅用于准备形状检查。解释器实际生成具有不同编号、phase 0/1 的完整128B弱 load/store；它们的 FR 边保留，不获得 RMWAtomicity 或 Observation 的原子中转规则；满足相应 moral-strength 条件的 RMW 读取自己的写入仍由原 SC-per-location 排除。

实际访存合法性来自任意成功公共执行；CandidateConstraints.communication_facet_correspondence 直接用于同一已接受候选，无须 noMixedSizeRace、Kernel Pre 或新增协议假设。

## red 的内部读取如何处理

Table20 将 atom 列为 READ，而 red 不属于 READ。当前解释器保留 red 的内部读取以计算更新值，因此需要证明这些内部边不会给规范中使用的 morally-strong communication 增加额外顺序。

[RMWCommunicationRules](../Common/Proof/Relations/RMWCommunicationRules.lean)从既有公共法则推导：

| 内部通信 | 在 morally-strong 配对下的推导 |
| --- | --- |
| W 被 RMW A 读取 | co 必须为 W→A；反向 co 与 RF 构成 SC-per-location 禁止的两边循环 |
| RMW A 的内部读有 FR 到 W | co 必须为 A→W；反向 co 将违反现有 RMWAtomicity |
| A 读取某物理字节 | A 的写分量也覆盖该字节，由 RMW 完整区间及同一 layout 推导，无须 layout 单射 |

[CommunicationOperationSpecification](../Common/Proof/Correspondence/CommunicationOperationSpecification.lean)显式排除 read 类中的 reduction，声明 ISATable20Communication。strong_communication_iff_table20 证明：在合法图、原端点类型及现有 coherence comparability、RMWAtomicity、SC-per-location 下，对 morally-strong 的一对操作，原 communication 与该 Table20 分类关系等价。red 的内部 RF/FR 可由上述 co 边表达，内部读取本身仍保留。

CandidateConstraints.table20_communication_correspondence 从同一实际候选取得这些法则；Consistent.communication_correspondence 保留同一 witness。此项依赖原内存法则，故保留原全执行 noMixedSizeRace guard；没有加强 Kernel Pre。

## 能说明什么

分量投影定理说明只隐藏合法双分量记录内部 FR；真实描述符更新使用两个独立操作编号，其源程序内部顺序和 FR 均保留。它与原子 RMW 分开处理，并说明在原法则成立的 morally-strong 范围内，red 的内部读取不会产生 Table20 分类之外的额外通信边。

Table20 比较使用现有 SC 和 RMW 原子性，不能据此把原 SC 约束替换成更弱的 Table20-only 约束，也不是独立证明完整内存模型等价。对任意不满足这些法则的原始图，不声称可删除 red 内部通信。内存 moral-strength 中完整区间与物理位置/地址 proxy 联立条件已有[实际图比较](ALIAS_MEMORY_STRENGTH.md)；真实硬件布局、非 morally-strong 通信及跨 proxy/完整同步完成协议仍待审核。

描述符更新接入公共解释器；22项约束、Kernel PTX/Pre/Post、实际 MoE 组合和已有异步语义保持。没有新异步程序、Observer 结果或存在性见证。实际编译、全项目公理审计及相同源码闭包复用范围见 [validation.json](../validation.json)。
