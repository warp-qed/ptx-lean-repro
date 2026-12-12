# mbarrier 同步条件与统一候选

本页核对当前已表示的 mbarrier release/acquire、双方作用域及同步进入 base 的路径。规范依据为固定 [PTX ISA9.4 §8.7–8.8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations) 和 [mbarrier 指令](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-mbarrier)。保留原生命周期与阶段观察规则；这些规则的完整独立对应仍待审核。

## 文件与阅读顺序

| 文件 | 内容 |
| --- | --- |
| [MBarrierSyncSpecification](../Common/Proof/Correspondence/MBarrierSyncSpecification.lean) | 直接按实际更新类型、semantics、等待结果和双方参与者表达 release/acquire 与 scope 条件；不调用原 hasRelease/hasAcquire 或 strong 判定。 |
| [MBarrierSyncCorrespondence](../Common/Proof/Correspondence/MBarrierSyncCorrespondence.lean) | 逐项比较原同步关系；由实际协议条目推导两端属于同一物理对象且限定符合法；比较实际 complete-tx 到等待端的范围条件。 |
| [MBarrierSyncContextRules](../Common/Proof/Correspondence/MBarrierSyncContextRules.lean) | 在同一个 single/stream 的原22项候选见证上连接上述对应及实际 base。 |
| [mbarrier-sync-check.json](../References/mbarrier-sync-check.json) | 结论、检查边界及完整传递源码闭包。 |

## 从实际控制事件到同步

原模型已有 mbarrier 对象历史、阶段状态及同步关系。这里先展开两个判定：release 必须是表示范围内的 arrive 或 complete-tx 更新并带 release 限定符；acquire 必须是成功的 acquire wait。失败或 relaxed wait 不因此产生 acquire。

双方都是实际 mbarrier 控制事件。它们使用 generic proxy，不虚构普通数据读取或写入区间。作用域条件直接比较双方实际参与者，并保留程序顺序条件，与原 morallyStrong 判定双向对应。对象身份和阶段关系是另外的必要条件，不能用作用域代替。

`PhaseSynchronization` 保留原对象历史位置、到达先于等待、相同 epoch、活跃阶段，以及原 `waitObservesPrimary` 的全部条件；仅独立展开 release/acquire 和双方作用域。`phase_synchronization_iff` 证明它与原 `mbarrierPhaseSW` 等价。

`synchronized_object_and_qualifiers` 从原 `MBarrierProtocol.entries` 推导两端地址经各自真实 `layoutAt` 映射到同一物理对象，并推导限定符合法性。这不是额外的 Kernel Pre，也不假设两个虚拟地址或两个启动的布局相同。

## 接入原 Consistent

`CandidateConstraints.mbarrier_sync_correspondence` 保留同一个原22项见证。同步边经原 copy-aware 和 WGMMA-aware 基础关系进入实际 base；顺序启动历史保留共同图上的 API/cut 边。`Consistent.mbarrier_sync_correspondence` 从实际 Consistent 取出该同一见证，不为不同阶段另选匹配或合法性关系。

`completion_scope_iff` 另外比较原 `bulkReleaseCompletionInScope` 的范围判定：仍须存在真实 `bulkCompleteTxOf` 完成身份和实际等待控制事件。它只核对范围条件，不单独推出复制数据可见、不新增普通 issue→complete 顺序边，也不绕过已有异步完成或 proxy 规则。

## 尚未证明的范围

本项不改变公共运行语义、原 Kernel PTX/Pre/Post、22项约束及任何已有异步协议。对象计数、token/parity/report、阶段复用和生命周期继续使用原协议，其完整独立规范对应尚未认证；逐指令访问分解及完整 ISA 行为包含也仍未完成。当前检查结果见 [validation.json](../validation.json)。
