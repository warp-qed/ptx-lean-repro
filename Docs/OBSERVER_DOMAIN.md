# Observer 的字节覆盖与地址别名

论文 [§3.4](https://arxiv.org/html/2611.04447v1#S3.SS4) 要求逻辑 Observer 覆盖已分配的 global 字节，再由这些读取的载荷定义最终内存。当前实现为每个 global **物理字节**选择一个实际 global 虚拟地址，避免为同一物理字节的多个虚拟别名生成重复读取。本页核对这一表示与字节覆盖要求的对应。

## 文件与阅读顺序

| 文件 | 作用 |
| --- | --- |
| [Observation](../Common/PTX/Observation/Observation.lean) | `GlobalObservationDomain`、实际 `observerEvent`、`observerEvents` 和 `observe` 定义。 |
| [ObserverDomainSpecification](../Common/Proof/Correspondence/ObserverDomainSpecification.lean) | 分别证明物理像、唯一代表、真实事件读取范围、事件无重复和最终输出分段定义。 |
| [Completion](../Common/PTX/Observation/Completion.lean) | 既有 API 完成顺序及 tensormap 例外；覆盖证明本身不新增这些边。 |
| [Observer](../Common/Proof/Execution/State/Observer.lean) | 既有内存法则下的来源和读值推导，包括最新写入及没有写入时的初始化来源。 |

## 覆盖的对象

对任意地址映射 `layout`，独立定义：

```text
AllocatedGlobalByte(layout, b)
  ↔ ∃ device, offset, layout(global(device, offset)) = some b
```

`physical_mem_iff_allocated` 证明：`b` 在 Observer 域的物理字节列表中，当且仅当上述条件成立。正向同时使用域内地址为 global 和实际解析到该物理字节的条件，排除额外字节；反向使用完整覆盖义务，排除漏读。定理不要求 `layout` 单射，因此同一物理字节可以具有多个 global 虚拟地址。

`unique_site` 进一步证明每个已分配 global 物理字节恰有一个实际域内代表点。这里同时使用物理列表无重复；只证明“至少能找到一个地址”不足以得到该结论。

## 连接实际事件与输出

`observer_reads_iff` 直接分析既有 `observerEvent` 的内存操作：其读取的物理字节必须等于该点的物理字节，读值必须等于给定载荷，反向也成立。读取足迹仍为实际单字节足迹；证明保留原 global 虚拟地址及其 `layout` 解析。

`observerEvents_reads_iff` 将这一结论接到实际附加的整个 `observerEvents` 列表：列表中某事件读取 `(b, value)`，当且仅当 `b` 是已分配 global 物理字节且 `value = execution.observed b`。`observerEvents_nodup` 排除实际事件重复，涵盖了列表表示中的重复问题。

`observe_global_specification` 最后将原 `observe` 化为明确的分段表达：已分配 global 物理字节取真实 Observer 载荷，域外字节保留原初始图。它没有把预期 Post 或某个最终写入值写入输出定义。

## 证据范围

上述结论适用于任意现有 `ObservedExecution`、地址别名及载荷，不需要 Kernel Pre、Consistent 或 Complete。它们核对 Observer 的表示、覆盖和输出定义。读值为何满足 Post，仍由原同一候选内存法则、完成及 proxy 路径证明；更换虚拟代表地址时，这些关系须按实际事件重新核对，本页不提供候选一致性迁移。

当前源码的 Lean 检查、公理审计及整合状态见 [validation.json](../validation.json)。完整内存/proxy 模型与硬件行为包含关系仍属于独立验收义务。
