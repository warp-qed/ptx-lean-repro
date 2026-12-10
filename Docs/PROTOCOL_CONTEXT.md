# 跨启动公共图的协议上下文

当前实现把每次启动的集体检查限定到该启动的控制事件，同时完整保留共同图中的全部内存事件、rf/co/sc 和事件编号。它复用原 barrier、shuffle、MMA、ldmatrix、WGMMA 检查器，没有引入另一套指令语义或完整一致性谓词。

## 共同内存与各启动集体操作

若把多次启动的事件直接交给某个 Kernel 的几何配置，矩阵和 shuffle 的完整参与者检查会错误地遇到其他启动。若只截取当前启动，又会丢掉可被 rf 引用的历史写入。

[ProtocolView](../Common/PTX/Composition/ProtocolView.lean) 对共同图 G 和启动 L 构造协议视图 G_L：

- 所有内存事件原样保留，包括其他启动的读写和观察事件；
- L 的控制、集体和边界事件原样保留；
- 其他启动的非内存事件用没有内存访问、没有 program point、也不是 kernelStart/kernelEnd 的占位事件替代。

替代保留每个全局编号及列表长度；列表位置仍不产生 po。

## 字节图和 WGMMA 保护不变

`forLaunchProtocols_byteGraph` 证明：

```text
ByteGraph(G_L) = ByteGraph(G)
```

因此原访问足迹、字节值、Layout、初始图和 rf/co 不是截取后的副本。内存事件两端的程序顺序也完全相同：

```text
memory?(G,x) = some m ∧ memory?(G,y) = some n
  ⇒ (po(G_L,x,y) ↔ po(G,x,y))
```

[ProtocolViewMemoryRules](../Common/Proof/Composition/ProtocolViewMemoryRules.lean) 由此证明内存 morally-strong、逐字节 race、data race、noMixedSizeRace 和两类 taint 的双向对应。这里使用同一个给定 cause；视图没有重新计算一份只考虑当前启动的 cause。

这些性质是 WGMMA 检查实际需要的条件：不能因为隐藏其他启动的控制记录，就顺便丢掉其竞争写入或减弱数值结果规则的保护。

## 复用原五类检查器

[LaunchProtocolChecks](../Common/Proof/Composition/ProtocolViewCollectives.lean) 将原来的五个检查器放在相同的协议视图上：

| 字段 | 原公共检查器 | 使用的上下文 |
| --- | --- | --- |
| barriers | FullCTABarrierRules | 实际启动 geometry 与同一 barrier matching |
| shuffles | ShuffleRules | 实际启动 geometry 与同一 shuffle matching |
| mma | Mma16816Protocol | 实际启动 geometry 与同一 MMA matching |
| ldMatrix | LdMatrixProtocol | 实际启动 geometry 与同一 ldmatrix matching |
| wgmma | WgmmaProtocol | 实际 ExecutionCandidate 的寄存器前缀、同一 matching/controls、共同图计算的 cause |

该组件只有这些已有协议义务，不是替代原 22 项的完整 Consistent。其 WGMMA cause 来自 G，不能替换为 G_L 重新计算的 cause。统一流上下文现把实际 API 边接入共同 base，并由原公式计算 cause；五项证据须与其余17项由同一见证一起满足，见 [顺序历史](SEQUENTIAL_HISTORY.md)。

## 从任意实际执行推出归属

单启动复用不要求 Kernel Pre 额外承诺事件归属。[任意实际执行桥](../Common/Proof/Composition/ProtocolViewExecutionRules.lean) 的来源链为：

```text
每种当前 Opcode 的真实成功求值
  → step 的 guard/错误/运行状态各分支
  → tick
  → 任意有限 run
  → 所有实际线程事件
  → 加入原边界与观察事件的 ObservedExecution
```

对应实现为 [标量与基础](../Common/Proof/Execution/State/EventLaunchOriginRules.lean)、[普通/向量/寄存器访存和 RMW](../Common/Proof/Execution/Memory/MemoryEventLaunchOriginRules.lean)、[控制操作](../Common/Proof/Execution/State/ControlEventLaunchOriginRules.lean)、[矩阵与异步来源](../Common/Proof/Execution/Collectives/CollectiveEventLaunchOriginRules.lean)及[统一 step/run](../Common/Proof/Execution/State/UnifiedEventLaunchOriginRules.lean)。

`ObservedExecution.events_in_launch` 对任意当前程序、Oracle 和有限步数成立，覆盖 false guard 和故障前缀；不使用 Pre、Consistent 或 Complete。它只证明启动归属，不替代程序点/异步槽位唯一性、内存值或协议正确性。

因此：

- `ObservedExecution.graph_for_launch_protocols`：每个实际单启动图的协议视图等于原图；
- `CandidateConstraints.launch_protocol_checks_from_actual_execution`：原候选的五项协议证据直接复用，无额外归属假设；
- `SequentialTrace.po_same_launch`：历史 po 的两端属于同一个实际启动，不是仅由列表编号推断出的结论。

## 剩余闭环

当前未改变解释器、原 CandidateConstraints 的 22 项、Kernel PTX/Pre/Post 或异步协议。本阶段没有增加异步测试程序、Observer 输出证明或存在性见证。

统一 [历史上下文](SEQUENTIAL_HISTORY.md) 已定义源准入、共同初始化/分配图、API base/cause 和同一22项接口；仍需从真实资源证明准入，并为具体多启动历史构造满足全部字段的同一见证。这些接口接入不等于实际见证存在。可变 global tensor-map 顺序启动的准入限制保持，新增端到端历史 Kernel 为 0。

当前验证范围见 [validation.json](../validation.json)。本阶段认证的是公共表示与真实执行来源桥，不声称建立完整 PTX/硬件行为包含关系。
