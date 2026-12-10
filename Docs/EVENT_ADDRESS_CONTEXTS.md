# 事件所属启动的地址上下文

公共 `ExecutionGraph` 与 `ByteGraph` 现在保存每个事件的地址上下文。它用于解释真实历史事件，既不改变 PTX 指令求值，也不选择 Oracle、rf/co 或预期输出。

## 一个事件使用哪份映射

[ByteGraph](../Common/PTX/MemoryModel/ByteGraph.lean) 和 [ExecutionGraph](../Common/PTX/Events/Event.lean) 使用相同接口：

```lean
eventLayouts : Option (Nat → Layout) := none

def layoutAt (g : ByteGraph Byte) (id : Nat) : Layout :=
  match g.eventLayouts with
  | none => g.layout
  | some contexts => contexts id
```

`none` 表示固定映射的单启动图；`some contexts` 表示按全局事件编号选择映射。普通 `ObservedExecution.toGraph` 仍产生固定映射，因此当前单启动 Kernel 的读取、写入和来源解释保持其原含义。

公共 `reads/writes`、`accessesAddress`、mbarrier 对象解析以及 copy 完成证明的写入端点都使用 `layoutAt id`。跨端点物理 alias 使用 `AliasesBetween (layoutAt x) (layoutAt y)`，不把一端的映射代入另一端。rf/co 仍按同一个 `PhysicalByte` 索引。

## 真实历史图不要求全体启动共享 Layout

[SequentialTraceGraph](../Common/PTX/Composition/SequentialTraceGraph.lean) 从每个实际历史事件保留的原 Kernel 环境产生 `eventContexts`，然后构造原公共 `ExecutionGraph`。

`graph_layoutAt` 证明：

```text
trace.locate id = some located
  ⇒ (trace.graph rf co sc).layoutAt id = located.layout
```

因此 `graph_reads`、`graph_writes` 和 `graph_source_at_stage` 对任意实际历史映射成立，无须额外的映射一致性条件。原按阶段共享编号、局部事件及来源值对应保持。

空图和单启动图采用固定映射表示；`graph_singleton` 证明单启动历史图等于该原启动的公共图。不同阶段的初始字节和物理分配生命周期仍需另行解释，不能仅凭地址上下文实现就声称整个历史已经 Consistent。

## 虚拟重叠与物理字节不能混用

固定 [PTX9.4 §8.2–8.2.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-operations) 区分虚拟地址范围、物理 memory location 与 alias。一个任意关系图若给两个事件不同的映射，同一虚拟区间可以指向不同物理字节。

现有单映射的虚拟/物理冲突及 uniform-race 表示比较保留明确的 `eventLayouts = none` 证明前提。此条件只限制这些比较定理的适用范围，**没有加入 CandidateConstraints、MemoryAxioms 或 Kernel Pre**。当前实际单启动图直接满足它。

Observation 的完整虚拟区间对应仍成立；把某个地址的物理映射沿 Observation 转移，则明确需要该地址两端的 `sameContext`。由此推导完整 cause 的真实字节端点时，使用 `ObservationAddressAgreement`。它是需证明的地址局部性性质，未作为新的内存公理或关系见证加入模型。实际单启动图直接消解该性质；异构历史需要从其分配/状态空间约束推导。

本次没有修改原内存公理或异步完成规则来掩盖这项区别，也没有把未知的历史上下文一致性默认为真。

## 独立语义边界

[EventAddressContexts](../Tests/MemoryModel/EventAddressContexts.lean) 只依赖公共图与冲突定义，不依赖历史图构造或协议视图证明。它检查：

- 后继虚拟 alias 使用自己的映射读取，并能引用前驱写入的原物理来源；
- 相同虚拟地址在另一上下文可指向另一物理分配；
- 虚拟范围重叠不在任意异构关系图中自动推出共同物理字节冲突。

这些是关系级 Regression/Boundary，不是完整 PTX 执行或硬件 Allowed 见证。当前检查状态见 [validation.json](../validation.json)。

## 剩余接入

原指令解释器、Kernel PTX/Pre/Post 及 22 项约束保持。公共图的地址解释已推广，所有受影响证书必须按当前来源闭包复验后才能认定通过。

统一 [历史上下文](SEQUENTIAL_HISTORY.md) 已接入分配/初始化、源准入和 API base/cause；尚需从真实资源推出准入及实际历史的 Observation 地址局部性，并为具体多启动程序构造同一见证的完整协议证明。首个初始图不能替代后继所有私有输入，也不能用后继最新 global 图覆盖历史来源。可变 global tensor-map 的顺序准入限制保持，完整论文模型与硬件行为包含关系仍未认证。
