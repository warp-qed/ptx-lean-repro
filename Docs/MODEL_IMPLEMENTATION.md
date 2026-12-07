# 公共模型实现

| 概念 | 实际实现 |
| --- | --- |
| 类型、符号字节、虚实地址 | [Value](../Common/PTX/Value.lean)、[Address](../Common/PTX/Address.lean)、[Addressing](../Common/PTX/Addressing.lean) |
| 启动 K=(P,G,I) | [Launch](../Common/PTX/Launch.lean) |
| 状态、Oracle、局部指令 | [Machine](../Common/PTX/Machine.lean)、各指令求值器 |
| 统一 step 与有限运行 | [Unified](../Common/PTX/Unified.lean)、[Execution](../Common/PTX/Execution.lean) |
| 实际事件与来源 | [Event](../Common/PTX/Event.lean)、[Observation](../Common/PTX/Observation.lean) |
| 字节关系与内存规则 | [ByteGraph](../Common/PTX/ByteGraph.lean)、[MemoryLaws](../Common/PTX/MemoryLaws.lean)、[MemoryAxioms](../Common/PTX/MemoryAxioms.lean) |
| 同步、proxy、特殊协议 | [Ordering](../Common/PTX/Ordering.lean)、[ProxyOrdering](../Common/PTX/ProxyOrdering.lean) 及具体协议模块 |
| 完整统一一致性 | [Consistency](../Common/PTX/Consistency.lean)、[ComponentConsistency](../Common/PTX/ComponentConsistency.lean) |
| Complete 与最终内存 | [Completion](../Common/PTX/Completion.lean)、[Observation](../Common/PTX/Observation.lean) |
| 多 Kernel 顺序组合 | [Sequential](../Common/PTX/Sequential.lean) |

`Consistent = KernelAdmitted ∧ ComponentConsistent`。后者存在量化同一图上的关系和匹配，检查全部 22 项 CandidateConstraints；准入检查不能替代协议。`ComponentConsistent.to_consistent` 在启动准入成立时复用原见证。完整字段与导入依赖见 [模型清单](../References/model-inventory.json)。

入口参数是本次 launch 的固定字节映像。`ld.param`、按值描述符及已检查的参数别名直接解码，缺失或编码错误产生 fault；普通 global/shared 读取和集体结果由 Oracle 提供。两者都保留实际事件。fault 不视为退出。

ValueAgreement 和内存公理保留全局 noMixedSizeRace guard 及 taint 例外。不得在 Kernel 前提中额外假设这些结论。Observer 覆盖分配的 global 字节，完成同步与公共内存规则约束其 payload；没有直接赋值正确结果的接口。

异步数据事件具有独立身份，不进入 issuer 的程序顺序。WGMMA 结果只有在寄存器和内存同步条件成立时才受矩阵规则约束。各 Kernel 从自身源码证明这些条件，不在公共模型中预设它们。

浮点沿用论文的精确实数抽象；NTA 与 Fence-SC 公理按论文省略，sc 引起的同步保留。支持形式以实际准入和 [ISA 对应](ISA_MAPPING.md) 为准。
