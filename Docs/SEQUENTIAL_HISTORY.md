# 顺序启动历史与公共图

当前实现补足跨启动关系需要的数据表示和公共图对应。它不是新的 `Consistent`，尚未放开可变 global tensor-map 的顺序启动准入。已有 10 个 Kernel 和实际 MoE 组合继续使用原来的公共 22 项约束与原规约。

## 为什么需要保留跨启动读源

现有 `SequentialHistory` 已经保留各次实际启动。缺口在于每次启动的局部 `rf` 只能引用本次事件或本次初始值。后继启动若通过 tensormap proxy 读到早先版本，需要能够引用实际历史中的写入，而不能把旧值伪装成新启动的初始值，也不能免除 Value Agreement。

论文 “Multi-Kernel Pipelines” 将后继的初始 global 字节图连接到前驱输出，并明确保留 tensormap proxy 例外。固定 [PTX9.4 §8.9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-synchronization) 给出同 stream 相邻任务的完成→开始同步；它同时明确 generic→tensormap 在 Kernel 开始时不自动 acquire。来源版本与哈希见 [固定依据](../References/sequential-history-reference-basis.json)。

## 实际候选与事件身份

[SequentialTrace](../Common/PTX/SequentialTrace.lean) 保存原公共解释器产生的每个 `ObservedExecution`，并按原接口把 `head.observe` 交给下一次启动：

```lean
| cons (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final) :
    SequentialTrace (stage :: rest) initial final
```

这一类型不要求各次启动预先通过局部 Consistent，因此没有先过滤掉需要历史读源的候选。它也不表示候选已经合法或终止。

每个历史事件保存实际 Kernel、原局部 `Fin` 编号及原地址映射。所有线程、异步、边界与观察事件均保留原内容。共享编号是各块实际长度的前缀和：

```text
globalId = offset(stage) + localId
```

[SequentialTraceIndexRules](../Common/PTX/SequentialTraceIndexRules.lean) 证明：任意实际局部事件都能在该编号下查回；任意成功的全局查询也恢复同一个编号。编号只表示身份，不产生程序顺序。

[SequentialTraceRules](../Common/PTX/SequentialTraceRules.lean) 证明原局部读写的值、地址映射和历史写入均保留。原 `SequentialHistory` 可以擦除证书转换为实际 trace，并在提供同样局部证书与完成证明后无损恢复。现有 `SequentialExecution` 的启动编号互异、同设备及完成性质已连接到 trace。

## 连接现有公共 ExecutionGraph

[SequentialTraceGraph](../Common/PTX/SequentialTraceGraph.lean) 使用现有 `ExecutionGraph SymbolicByte` 与 `ByteGraph`，不增加另一套内存公理或接受谓词。

公共图当前使用一个 `Layout`。对一个给定共享 Layout，`AccessLayoutAgreement` 要求每个实际读写访问的虚拟字节与其原启动的映射一致；未访问字节和未使用私有映射不要求相等。该条件用于证明表示对应，不加入任何 Kernel Pre，也没有用它排除 raw trace。

在此条件下已证明：

| 定理 | 对应内容 |
| --- | --- |
| `graph_reads` / `graph_writes` | 公共 ByteGraph 的每个物理字节读写，当且仅当历史中相同实际事件的读写 |
| `graph_po` | 公共图 po 与原事件记录的线程程序顺序完全相同，与事件枚举位置无关 |
| `graph_source_at_stage` | 任意历史阶段的实际写入，按共享编号成为同一 ByteGraph 的事件来源；不自动选择 rf |
| `selected_history_source_value` | 若共同图满足原 MemoryAxioms，保留原 noMixedSizeRace 和 taint 条件，选定历史来源的读取值必须来自该实际写入 |
| `graph_singleton` / `accessLayoutAgreement_singleton` | 单次启动的共享图等于原公共图，地址对应条件直接成立，无须额外 Kernel 假设 |

`selected_history_source_value` 复用原 `EnabledMemoryLaws.values`。其 cause 是条件定理的参数；该定理没有声称已经从完整跨启动协议推导出 cause 或构造一致性见证。

## API 控制边与内存可见性

[SequentialTraceAPIRules](../Common/PTX/SequentialTraceAPIRules.lean) 将相邻启动的实际 kernelEnd/kernelStart 事件连接起来，要求前驱实际 Complete 且属于同设备。证明包括：

- `completed_adjacent_apiSW`：实际相邻已完成启动具有对应边界控制边；
- `singleton_no_apiSW`、`apiSW_irreflexive`：单启动没有跨启动边，边无自环；
- `apiSW_not_po`：API 边界同步不是线程 po；
- `locate_snapshot`：边使用的上下文确实来自原历史，而非另外提供的启动。

这些控制边尚未接入完整共同 cause。后续接入必须保留 alias/proxy 条件及 generic→tensormap 的显式 acquire 要求，不能把相邻 Kernel 结束→开始直接解释成所有 proxy 的刷新。

## 初始化与尚未完成的接入

首个实际启动的初始字节图已保留；其参数覆盖和非参数 global 来源分别由 `initialImage_parameter`、`initialImage_global` 证明。当前 raw graph 只保存这一个初始图，**尚不能解释后继启动全部新的私有初始化**。

仍需完成：

1. 各次参数/shared/local 初始化、物理分配生命周期以及地址映射变化的共同解释；不能把后继最新 global 图重置为整个历史的初始来源。
2. API 同步接入原公共 base/cause，保留真实 proxy、alias 与字节覆盖。
3. 同一历史 rf/co/sc 与所有实际启动的完整同步、矩阵和异步协议共同组装；不能用多份局部证书替代同一个历史见证。
4. 完成上述接入后证明现有单启动/稳定入口组合可迁移，再开放可变 global tensor-map 历史并验证其允许/禁止行为。

`SequentialPlan.protocolSupported` 保持原样。可变描述符的端到端新增 Kernel 数量为 0；完整模型及硬件行为包含关系仍未认证。

当前源码验证和复用范围见 [validation.json](../validation.json)。本阶段增加公共表示及条件对应证明，不新增异步测试程序、Observer 输出证明或存在性见证，不改原 Kernel PTX/Pre/Post。

[按启动限定的协议上下文](PROTOCOL_CONTEXT.md)保留共同图的所有内存事件与全局编号，只有其他启动的非内存控制/集体记录被隐藏。原ByteGraph、内存端点po、race/noMixedSizeRace及两类taint保持，WGMMA继续使用共同图cause和真实寄存器前缀。全部当前Opcode/step/run及完整ObservedExecution的启动归属已建立来源桥，原五类集体证据无需新增Pre假设即可复用，历史po两端属于同一实际启动。完整跨启动初始化、API/proxy cause与共同22项组装仍未完成；原准入限制保持。
