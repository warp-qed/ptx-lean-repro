# Hopper实际完成端点与phase对应的边界

## 已连接的实际路径

TmaTransferCompletionProof从实际成功evalTma2D的数据来源，恢复同一调用发出的data issue及implicit complete-tx，在调用方固定的w.graph e中找到两个实际event ID，并证明原bulkCompleteTxOf。完成事件保留实际issuer、动态instruction、agent0及slot=2*map.elements+1。实际descriptor读使用agent1，与data完成域分开。

TmaCompletionAddressProof根据原initial/refill指令和真实屏障寄存器，将地址绑定到source stage对象。原A/B tensor map分别带2048/256完成字节，合计2304；这与源码expect-tx计数相合，但计数相合本身不证明phase对应。SourceCopyCompletion是上述事实的证明后条件，不参与Oracle、Pre、准入或Consistent。

SourceTmaCompletionProof覆盖四次实际prefill及任意启用refill。AllSourceTmaCompletionProof在同一CTA/WGMMA/refill日志中保留真实IterationSnapshot、两个TmaTransfer及矩阵字节。两份证明选取的中间状态通过同一evalTma2D确定性核对，避免把矩阵写入与另一轮copy的完成拼接。原三个源码投影和既有矩阵数据结论均可保留。

TmaCompletionHistoryProof调用原mbarrier覆盖/转换与bulk唯一性约束，将自身完成定位到stageObject的实际控制历史。返回历史位置、active状态、epoch=0、实际completeTx更新和唯一性；primary仍是从实际状态取得的数，没有预设期望值。

## 尚不能推出的结论

这些结果没有证明complete-tx的primary=floor(slice/2)，也没有证明消费者wait观察了这一copy。它们不提供shared RF/value/untaint、stage安全复用、全T累加、矩阵Post或逐Pre共同非空洞性。真实map与矩阵值恢复仍依赖明确的同图EnabledMemoryLaws；全局noMixed bootstrap未消除。

当前BulkCompletionProtocol检查自身完成事件存在、唯一与归属。MBarrierProtocol检查对象生命周期、计数、wait和历史顺序。两个检查不能仅凭名字等同为“issue时即登记到期望phase”。在未证明完整同图约束排除错误phase之前，不采用这一推断。

## 必要语义核对

为核对实际Hopper phase证明的依赖，在隔离区做过有界组件诊断：init、arrive.expect、成功wait、然后才issue copy；控制历史选择init、arrive、该copy完成、wait。Lean检查了MBarrierProtocol、BulkCompletionProtocol和AsyncIdentityRules的合取，以及wait在issue前而观察该完成的结论。

这只是事件图组件诊断；没有证明它由实际解释器生成，也没有验证全部CandidateConstraints，因此**不能称为完整Consistent反例、Hopper反例、论文反例或硬件行为**。诊断未接入公共测试集，也未据此修改公共语义。控制历史与memory/collective完整组装是否已排除它，仍是待核对问题。

[固定PTX ISA 9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#program-order-async-operations) §8.9.1.1明确区分implicit complete-tx的特殊非传递排序；因此不能为完成phase证明添加issue→implicit complete-tx的BC捷径。[complete-tx定义](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-mbarrier-complete-tx-operation)描述当前phase跟踪事务的完成，但其文字不能直接替代本模型的请求/完成phase关联证明。[论文v1](https://arxiv.org/html/2611.04447v1) §3.2和§5.4要求保守处理歧义且有意省略NTA。当前不添加期望phase假设、额外NTA或正确Oracle前提。

## 验证

五份kernel专用正向证明源码、更新后的Proof入口及当前全项目传递公理审计通过，仅使用Lean标准三项公理。既有150个Common模块、Frontend、Tests、kernel.ptx、Kernel、Pre/Post及22项一致性约束保持相同哈希。完整模型回归为stage576，先前公开证明前缀为stage750；22项源码fixtures通过131个可达编译输入的哈希复核保留，没有重新运行。本次为增量证明检查，不是新空缓存全量构建或语义可靠性认证。
