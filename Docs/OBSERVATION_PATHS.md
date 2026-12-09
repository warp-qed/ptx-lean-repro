# Observation：分离的读写分量与原子转接

本页核对 [PTX ISA 9.4 §8.9.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#observation-order) 的读写可见链。操作分类采用 [Table20](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#operation-types)；辅助参照是固定 [NVlabs mixedproxy Alloy](https://github.com/NVlabs/mixedproxy/blob/0807da29ac98d86a44179a65d430b78532e662b5/alloy/ptx.als) 中分开的 Read、Write、rf 与 rmw 顶点。该旧模型不代表现代 ISA 的全部语义。

## 同一 RMW 的两个分量

公共运行图中，一个原子 RMW 只有一个操作身份，但同时包含读取和写入分量。为独立核对 Observation，[ObservationFacetSpecification](../Common/Proof/Correspondence/ObservationFacetSpecification.lean) 复用 MemoryFacetVertex，将两个分量表示为不同顶点：

```text
W(write) ── strong RF ──▶ A(read)
                              │
                         同一个原子 RMW
                              ▼
                          A(write) ── strong RF ──▶ R(read)
```

ObservationFacetStep 只有两种边：

1. 实际字节写入到实际字节读取的 morally-strong RF。
2. 同一个真实 RMW 的 read 分量到 write 分量。

FacetObservation 是这些边上的无界有限非空路径。没有把 po、co、普通数据依赖、fence 或不同身份的 load/store 添加为转接边。RMW 的更新值仍来自原公共解释器与一致性约束；这里的转接不假设“读入值等于写出值”。

## 与当前模型的双向对应

facet_path_from_write 证明路径的结构：从 write 分量出发，若到达 read 分量，就得到当前 Observation；若到达 write 分量，则刚刚经过一个真实 RMW，且此前已到达它的 read 分量。因此不能把任意操作当成原子中间节点。

observation_iff_facet_path 证明：

```text
当前 Observation(write,read)
    ↔
typed strong-RF / 同一 RMW 转接的分量路径
```

所需的 rf 来源端点类型检查已是 CandidateConstraints 的无条件字段 readsFromEndpoints。它要求来源是实际同字节写入或初始化，目的端是实际同字节读取。本次不新增字段，也不需要额外的 Pre、正确 Oracle、untainted、SC 或 noMixed 假设。

CandidateConstraints.observation_facet_correspondence 和 Consistent.observation_facet_correspondence 将对应接到同一实际候选；rf、co、sc 及所有协议 matching 均不变。copy_aware_sw_iff_facet_path 保留原普通/异步 release/acquire pattern 与两端 strong，只替换中间 Observation 的表达。因此本项不单独认证其余 pattern、mbarrier、异步完成或 proxy 协议。

rf 端点类型与数值保证是不同条件。上述对应不需要全局 mixed-size guard，不能据此取消原有读值、内存公理的 guard，或给 tainted 读取追加值相等要求。

## red、普通读取与作用域

Table20 将 atom 和 red 都列为原子操作，但不把 red 列为普通 READ。当前解释器为了计算 red 的更新值，保留其内部读取分量；它可以参与同一个原子 RMW 的内部转接。这不使 red 成为外部 acquire-pattern 读取。相应排除见 [ORDINARY_PATTERNS](ORDINARY_PATTERNS.md)。

[ObservationPaths](../Tests/MemoryModel/ObservationPaths.lean) 使用关系级 fixture 检查：

| 情形 | 当前已检查结果 |
| --- | --- |
| strong RF → atom 内部转接 → strong RF | 保留 Observation 和 typed 分量路径 |
| strong RF → red 内部转接 → strong RF | 保留原子内部路径，不改变 red 的 acquire 排除 |
| strong RF → 普通 load；po；普通 store → strong RF | 不形成跨越整个链的 Observation |
| 相邻两段 strong RF，但外侧操作作用域不相互覆盖 | Observation 可成立，不能推导外侧 morally strong |

最后一项解释了为什么不能把完整 Observation 简化成“端点 morally strong 再加普通传递闭包”。scope 的相互包含不在这里被假定为可沿链传递。用于跨线程同步时，原 release/acquire 首末锚点仍有自己的 strong 检查。

这些是字节图/关系级回归，不是新的源 PTX 执行、完整 Consistent/Complete 候选或硬件测量。现有真实图的区间、proxy 和字节映射保持证明继续有效。

## 验收边界

本次核对的是 typed 分量路径与当前 Observation 的结构等价，以及同一候选中的同步使用方式。它仍相对于原 memory moral-strength、字节 RF、RMW shape 和实际事件来源定义成立，不能替代这些原语、全部访问分解与跨 proxy/完成协议的独立规范认证。运行语义、准入、22项约束、原 Kernel PTX/Pre/Post 及异步实现均未改变；完整模型完成标志保持 false。
