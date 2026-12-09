# 逐字节 causality：RMW 读取、通信冲突与写入可比较性

依据固定 [PTX ISA 9.4 §8.9.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#coherence-order)、[§8.10.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#coherence-axiom) 和 [§8.10.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#causality-axiom)，本页核对当前公共内存约束的联合表达。固定来源与哈希见 [参考依据](../References/ptx-causality-reference-basis.json)。

## 外部 READ 与内部读取不能混用

Table20 的 red 不属于普通 READ；原 acquire-pattern 排除继续保留。另一方面，red 的更新需要内部读取。[NVIDIA ASPLOS2019 形式化论文 §3.1、§3.5.3](https://d1qx31qr3h6wln.cloudfront.net/publications/ASPLOS_2019_PTXMemoryModel.pdf)将 red 描述为不返回结果的原子更新，并采用 RMW 的分离读写分量。固定 [mixedproxy Alloy](https://github.com/NVlabs/mixedproxy/blob/0807da29ac98d86a44179a65d430b78532e662b5/alloy/ptx.als) 的 causality 也作用于通信分量。

因此，不能仅因 red 没有普通读取返回值，就删除现有语义数据分量上的因果约束。本次核对保留它们；未发现支持这种删除的规范对应证据。旧形式化参考仍不能替代全部现代 ISA 指令形式的独立认证。

## 必须把正向写入约束一起比较

对同一个物理字节 b，[CausalityFacetSpecification](../Common/Proof/Correspondence/CausalityFacetSpecification.lean) 显式区分三种通信：

| 分量边 | 含义 |
| --- | --- |
| W(write) → R(read) | R 的该字节选择 W 为 rf 来源 |
| W(write) → W′(write) | W 在该字节的 co 中先于 W′ |
| R(read) → W(write) | R 的该字节来源先于 W，形成 from-read |

ByteFacetCommunication 检查实际字节端点。FacetCausalCompatibility 禁止通信边与反向 cause_b 同时存在。这里没有 morally-strong 前提，也不把不同字节上的因果边混在一起。

但仅禁止反向边还不够：如果两个写入在 co 中完全不相关，就根本没有反向 co 边可供禁止。CausalWriteComparability 另外要求因果相关的同字节写入必须在 co 中可比较。结合严格 co 结构及来源端点，causal_bundle_iff_facet_specification 证明：

```text
原 CoherenceAxiom
  ∧ 原 CausalityReadBeforeWrite
  ∧ 原 CausalityWriteBeforeRead

    ↔

因果相关写入必须可比较
  ∧ 逐字节读写分量通信不能反向抵触 cause
```

正向 coherence 由“必须可比较”与“不能反向”共同恢复。此对应不需要 SC-per-location、RMWAtomicity 或 moral-strength；没有据此给任意 pair 强加全序，也没有省去因果相关写入的必要边。

## RMW 内部 FR 的操作投影

操作身份表示中，RMW 的读写分量共享一个 id。它读取早于自身写入的来源时，分量图可出现内部 FR：

```text
A(read) → A(write)
```

这不应被误读成操作 A 对自身的可见性循环。当前操作级 communication 只隐藏这一内部 FR，保留 RF/co 的对角边及其他 RMW 读取通信。

causal_write_self_impossible 从原正向 coherence 与严格 co 推导：一个实际写入操作不能在该字节的 cause 中先于自身。facet_causal_compatibility_iff_operation 据此证明，隐藏内部 FR 保持因果兼容性，覆盖全部 pair，无须 moral-strength 或 SC 前提。它不删除 red 与其他操作之间的 RF/FR，也不声称这些边都等同于 Table20 的外部读取通信。

## 同一候选与原保护条件

CandidateConstraints.facet_causality_guarantees 从同一候选取得原内存法则、co/rf 来源类型和最终 cause。Consistent.facet_causality_guarantees 保留同一 witness，再得到分量与操作表达的保证。

这些因果保证仍使用原 noMixedSizeRace 全局适用条件；不会因为表示对应就给混合大小竞争执行补回被论文撤销的读值或内存公理保证。cause 仍是原集成关系，本次没有额外插入 RMW 内部 po、全局因果传递、proxy 边或控制边。

[CausalCommunication](../Tests/MemoryModel/CausalCommunication.lean) 使用4字节访存区间，检查三个关系级边界：

- 合法的严格部分 co 可以保留写入不可比较；没有反向通信，不代表正向因果 coherence 已满足。
- 即使一对 red/write morally weak，当前内部读取的 causality 条件也不因此关闭；fixture 同时保留严格 co 与正向 coherence。
- 内部 FR 可以存在，但它不是操作投影中的自边，也不会凭空产生反向自身 cause。

这些是关系级 fixture，第二项刻意违反被检查的 causality 条件；不是完整候选、实际执行或硬件行为声明。未新增异步程序、Observer 输出或存在性见证。

## 仍未认证的范围

本次证明相对于当前语义字节读取、RMW 分量和最终 cause 定义。它明确核对了因果 bundle、内部 FR 投影与 morally-weak pair 的使用方式，没有证明全部现代 ISA 操作分类、所有 RMW 访问分解或完整 proxy/完成协议与硬件的包含关系。

公共运行语义、准入、22项约束、全部原 Kernel PTX/Pre/Post 和异步语义均未改变。完整论文模型的完成标志保持 false。
