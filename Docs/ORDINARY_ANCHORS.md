# 普通同步锚点的作用域与道德强条件

本页核对固定 [PTX ISA9.4 §8.7](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations) 的三个条件，并连接 §8.8 的普通 release/acquire 同步与 §8.9.3 的 SC 顺序。它补足既有普通模式比较中沿用模型 `strong` 判定的部分；不增加同步规则或修改 Kernel 规约。

## 文件及阅读顺序

| 文件 | 作用 |
| --- | --- |
| [OrdinaryAnchorSpecification](../Common/Proof/Correspondence/OrdinaryAnchorSpecification.lean) | 直接由实际事件的 kind、内存限定符、作用域、参与者、proxy 和完整区间定义锚点比较；不调用 Event.scope?、Event.morallyStrong 或 ExecutionGraph.strong。 |
| [OrdinaryAnchorCorrespondence](../Common/Proof/Correspondence/OrdinaryAnchorCorrespondence.lean) | 在原 ownership 条件下双向比较实际内存/普通 fence 事件的道德强条件；分别处理 memory/memory、memory/fence、fence/memory、fence/fence。 |
| [OrdinaryAnchorContextRules](../Common/Proof/Correspondence/OrdinaryAnchorContextRules.lean) | 从真实 release/acquire 模式推导其锚点类别，替换普通同步比较中的强度判定，并把独立 SC 顺序接到同一 single/stream 候选见证。 |
| [ordinary-anchor-check.json](../References/ordinary-anchor-check.json) | 上述结论的完整传递源码闭包及检查范围。 |

## 三项条件与作用范围

`MoralStrength po x y e f` 同时要求：

1. `po x y` 或 `po y x`；或者双方均为强操作，且各自作用域包括另一方的实际参与者。内存操作的强限定符及 volatile 的系统作用域复用已经独立展开的 Table20/§8.4–8.5 比较；普通 fence 的声明作用域直接使用实际字段。
2. 双方使用相同 proxy。内存读取实际 attributes.proxy，普通 fence 使用 generic。
3. 当双方都是内存操作时，其所有实际读写分量区间完全重叠；当一方是 fence 时，不虚构地址区间或要求 fence 与内存地址重叠。内存虚拟别名仍按原完整区间条件区分。

原候选的 `ownership` 字段保证 memory.issuer 确实是所在事件的参与者。比较证明明确使用该证据；不能把任意手工图中的两个字段直接当作相等，也没有给 Kernel 的 Pre 新加所有者假设。作用域允许 gpu 包含同设备的不同启动，CTA/cluster 身份仍保留原层次。

`Strong` 保留两个真实 event? 端点及上述条件。`event_moral_strength_iff` 和 `strong_iff` 给出双向对应，不固定读值、Oracle、线程数量、执行前缀或任何 Kernel 布局。

## 接入同一统一候选

`release_pattern_anchor` 和 `acquire_pattern_anchor` 从实际三类普通模式推出首尾确为内存或普通 fence；这项范围由模式本身推出，不作为调用者新前提。`facet_synchronizes_iff` 使用已审核的逐分量 RF/RMW Observation 路径，以及这里独立表达的首尾锚点条件，与此前普通同步比较双向衔接。

`SCOrder` 直接列出真实 fence.sc 端点、严格偏序及道德强配对的比较义务。`sc_order_iff` 将其与既有 SC 规范双向比较；使用原生成关系的传递闭包表示完整 SC 顺序，保持论文省略 Fence-SC 公理的选择。

`CandidateConstraints.ordinary_anchor_correspondence` 对同一个原22项见证同时提供 SC 结论、普通同步双向对应及进入实际 base 的结果。`Consistent.ordinary_anchor_correspondence` 将这份同一见证保留下来；single 和 stream 都使用实际共同图，不为不同阶段另选合法性关系。没有把最终逐字节 cause 取传递闭包，也不从 base 单独推断跨 proxy 可见性。

## 保留的边界

此项核对普通同步模式与 SC fence 所需的内存/普通 fence 锚点。[mbarrier 同步条件](MBARRIER_SYNC.md)另已核对 release/acquire、双方作用域及进入同一候选 base 的路径；其生命周期/阶段观察的完整独立对应、其他控制事件、逐指令访问分解及完整 ISA 行为包含关系仍需分别审核。已支持的原模型、22项约束、异步协议、10个 Kernel 与 MoE 的 PTX/Pre/Post 均保持；完整模型认证仍未完成。当前 Lean、公理及来源绑定检查状态见 [validation.json](../validation.json)。
