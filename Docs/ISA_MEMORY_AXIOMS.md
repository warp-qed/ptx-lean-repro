# PTX 原子性与 SC-per-location 条款核对

本页固定使用 [PTX ISA9.4 / CUDA13.4.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)。这是规范条款本身与当前公共字段的比较，补充[当前整组内存表达对应](ADDRESS_INDEXED_MEMORY.md)。morally-strong、rf/co、communication 等基础原语沿用公共定义；strong qualifier/作用域及逐字节 coherence 联合条款的核对见[基础定义比较](MEMORY_STRENGTH_COHERENCE.md)；内存完整区间与物理起点/宽度及地址alias-proxy条件已有[联立比较](ALIAS_MEMORY_STRENGTH.md)；完整基础原语、协议及全部硬件语义仍需分别审核。

## 单拷贝原子性

[PTX §8.10.3](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#atomicity-axiom)对 morally-strong 的 read R/write W 禁止下列两种通信同时存在，所选字节须由双方访问：

~~~text
rf(b, W, R)
rf(c, S, R) ∧ co(c, S, W)
~~~

b 与 c 可以不同；S 可以是初始化或实际写入来源。[AtomicityAxiomSpecification](../Common/Proof/Correspondence/AtomicityAxiomSpecification.lean)直接按这两种通信定义 ISASingleCopyForbiddenCommunications，再声明这些组合不存在。定义没有调用原 SingleCopyAtomicity。

[AtomicityAxiomCorrespondence](../Common/Proof/Correspondence/AtomicityAxiomCorrespondence.lean)证明它与当前 SingleCopyAtomicity 双向等价。比较保留同一图、同一 rf/co、两个字节及原 moral-strength 条件。读取和来源类型由既有 rfEndpoints 提供；实际读写分量与 moral-strength 的完整区间条件推导 virtual overlap，无须加入 Kernel Pre。

## RMW 原子性

同一[规范条款](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#atomicity-axiom)禁止 overlapping、morally-strong 的原子操作 A 与 write W 同时具有：

~~~text
rf(c, S, A) ∧ co(c, S, W)
co(b, W, A)
~~~

ISARMWForbiddenCommunications 显式要求 b 为 A/W 的共同写入字节，c 为 A 的读取与 W 的写入共同访问的字节，并保留真实 RMW 身份。rmw_atomicity_iff_isa_specification 证明它与原 RMWAtomicity 双向等价。依然只使用原候选已有的 rfEndpoints，没有约束 Oracle 返回预期值。

PTX §8.7.2 对混合大小原子操作还有额外串行化保证；默认论文模型将所列内存保证置于全局 noMixedSizeRace 之下。这里没有静默加入该额外保证，边界仍见 [ISA_MAPPING](ISA_MAPPING.md)。

## SC-per-location

[PTX §8.10.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#sc-per-loc-axiom)要求在 overlapping、pairwise morally-strong 的内存操作切片内，重叠操作间的程序顺序与 morally-strong communication 不能组成循环。

[SCPerLocationAxiomSpecification](../Common/Proof/Correspondence/SCPerLocationAxiomSpecification.lean)直接表示：

~~~text
slice 中均为内存操作
∧ slice 中不同操作相互 overlap
∧ slice 中不同操作 pairwise morally strong
⇒ Acyclic(restrict((po ∩ virtualOverlap) ∪ (strong ∩ communication), slice))
~~~

sc_per_location_iff_isa_specification 证明该形式与原 SCPerLocation 双向等价，保留同一 communication 编码和 RMW 合并身份约定。关键差异由证明消解：实际合法内存操作的 moral strength 推导 overlap；po 的自边不可能存在；含非内存编号的原切片只能是无有效边的单点集合。没有用新的运行筛选忽略这些情况。

所需访存合法性由所有当前 Opcode 的实际运行推导。graph_sc_per_location_iff_isa 对任意实际 ObservedExecution 和任意 rf/co/sc 成立，不需要 Pre、Consistent、Complete 或某个指令子集。

## 与统一候选连接

CandidateConstraints.isa_atomicity_and_sc_guarantees 从同一个已接受候选的端点约束和原 memory 字段取得三项规范表达。Consistent.isa_atomicity_and_sc_guarantees 保留同一 witness，并将原 noMixedSizeRace 保护保留在蕴含内。

本页确认上述三个条款相对于既有基础原语的表达对应；不宣称 co/rf、moral strength、通信编码、全部同步/完成规则或整个 ISA 的独立认证已经完成。解释器、准入、22项约束、原 Kernel PTX/Pre/Post、MoE 组合与异步语义均未修改，也没有增加 NTA/Fence-SC。
