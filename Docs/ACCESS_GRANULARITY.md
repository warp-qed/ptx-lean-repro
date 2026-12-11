# 访问粒度与全局内存保证

本页说明为何必须核对每类指令的事件分解。字节写入值相同，并不足以证明两套事件表示具有相同的内存语义。当前范围包括关系级回归、规范事实及实际 relaxed.b128 元素事件的分类，不是完整 ISA 或硬件反例。

## 文件与作用

| 文件 | 内容 |
| --- | --- |
| [BulkElementSpecification](../Common/Proof/Correspondence/BulkElementSpecification.lean) | 从任意成功 bulk chunk 事件证明 relaxed.b128 的16字节自然对齐、语义/scope/async proxy和公共强读写分类。 |
| [AccessCoalescing](../Tests/MemoryModel/AccessCoalescing.lean) | 两种弱写入分解的相同字节载荷，以及不同全局保护条件的 Lean 证明。 |
| [Applicability](../Tests/MemoryModel/Applicability.lean) | 原有 mixed-size 全局保护和逐读取 taint 的区别；显式给定 cause。 |
| [VectorComponentProvenance](../Common/Proof/Execution/Memory/VectorComponentProvenance.lean) | 已支持普通向量的真实成功执行按标量分量产生事件；整体范围检查不产生额外整向量事件。 |
| [MemoryAxioms](../Common/PTX/MemoryModel/Axioms/MemoryAxioms.lean) | 全局 noMixedSizeRace 保护下的内存条款；实际路径以模块索引为准。 |
| [AsyncCopy](../Common/PTX/Semantics/AsyncCopy.lean)、[BulkCopy](../Common/PTX/Semantics/BulkCopy.lean) | 当前复制事件表示；本回归未修改它们、完成协议或查询。 |
| [测试清单](../Tests/manifest.json)、[validation](../validation.json) | 定理范围与当前源码检查状态。 |

## 同样的字节，为什么仍可能不同

细图有两次弱写入：`[0,8) := 0`、`[8,16) := 0`。粗图把它们合并成一次弱写入：`[0,16) := 0`。两图都另有一个线程弱写入 `[0,16) := 2`，以及无写入者的不相交地址32读取9；初值为0，读取没有 rf 来源。po、cause、rf、co 都在 fixture 中显式给定。

`same_first_write_bytes` 对任意物理字节和值证明，粗图第一写的覆盖和值，恰为细图前两写的并集。两种表示却有不同的 race 形状：细图的8B与16B写入部分重叠且无序，存在 mixed-size race；粗图的冲突写入完全重叠，没有 mixed-size race。不相交读取在两图都未 taint，也都缺失来源。

因此 `coalescing_changes_global_guarantees` 证明：细图满足受全局保护的 MemoryAxioms，粗图则不满足。细图中保护条件关闭，相关保证不适用；粗图中保护条件成立，缺失读取来源被拒绝。这检查的是**公理的适用范围**，不是证明细图的读取值是正确计算。

论文[§3](https://arxiv.org/html/2611.04447v1)将这些内存保证置于全执行无 mixed-size race 的条件下，并将 ISA UB-freedom 留作外部假设。该 fixture 没有构造源码、step、同步协议、Consistent 或 Complete，也没有证明它是任何当前指令在真实 PTX 上规定的两种分解，不能据此宣称原 Kernel 证明失效。

## 已核对的规范区别

固定[PTX9.4 §8.2.4–8.2.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-operations-on-vector-data-types)要求普通 vector/packed 按标量分量以未指定顺序表示。当前已支持普通 vector 的实际事件来源证明保留了这个分解；这不自动适用于全部特殊复制指令。

[§9.7.10.28.4.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-bulk)对 bulk 的 weak 与 relaxed 明确区分：weak 使用弱内存操作；relaxed 使用自然对齐的强操作，其元素原子大小由 `.type` 指定，当前该形式为 `.b128`。16B 对齐、总长度为16的倍数和16B元素原子性是不同要求。不能只因一般标量段落给出64位上限，就把指令明确规定的 relaxed.b128 元素拆成独立弱字节。

## relaxed.b128 的实际事件对应

`ISARelaxedBulkElement` 直接给出固定规范的元素字段：load 或 store、relaxed、声明 scope、async proxy、16字节范围及自然对齐；它不调用 bulkCopyChunk 或其 attributes 构造器。`relaxed_bulk_events_are_b128_elements` 从任意成功的真实 bulkCopyChunks 以及其中任一事件，反推出实际查址/访存验证并证明该分类；数据、Oracle、路由、长度和前缀状态均不固定，也不要求某个 Kernel Pre。

`strong_scope` 和 `event_strong` 将此独立分类连接到原公共 effectiveScope 与 Event.strongRead/strongWrite。单拷贝原子性仍由同一候选中的原 MemoryAxioms 提供：必须满足原全局 noMixedSizeRace 保护，并针对道德强的冲突对应用；不能仅凭元素宽度推出任意 peer 的原子性，也不把整个多元素 bulk 操作看作一个原子操作。现有完成身份、查询、不同 chunk 的未指定顺序及全部协议保持。

这项证明核对已表示 relaxed.b128 的元素表示与分类，没有证明全部 weak 复制可以按相同粒度合并。当前源码整合检查状态见 validation.json，完整源码闭包记录见 [bulk-element-check.json](../References/bulk-element-check.json)。

## 尚需完成的语义审核

当前 cp.async 全源读取/整目标写入、weak bulk 的16B chunk、TMA和矩阵读取的分解，仍需逐指令确定规范要求及其与模型的包含关系。没有证明“weak 即可任意合并”，也没有证明全部必须拆成字节。若采用分解/合并抽象，必须处理 rf/co、实际 cause、race/taint、全局 mixed-size 条件、原子性与完成身份，而不能只比较最终载荷。

这些检查不修改公共运行语义、22项约束、已验证异步行为、原 Kernel PTX/Pre/Post。完整模型完成标志保持 false；后续按照必要语义依赖推进，不为该局部分支持续增加无需求的边界测试。

[ldmatrix实际分量](MATRIX_FRAGMENTS.md#完整匹配记录与统一候选)已从任意成功执行推出当前m8n8.b16读取的2B宽度/对齐、shared归属与弱generic分类，并结合实际warp/行供应者的完整匹配比较。此项不认证整行16B原子性，也不替代当前分解与所有合法硬件行为的包含证明；其他weak复制与TMA分解仍按上述未完成项保留。


[异步基础排序](ASYNC_ORDERING.md)已从真实事件和组计数接到统一base：拆分/合并审查必须保留实际issue身份、同一复制内部读写边和full/read-only完成范围。该独立排序对照没有确定尚未核对的weak复制粒度，也没有给出任意合并的语义传递定理。
