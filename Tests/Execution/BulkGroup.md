# bulk copy 的 .read 与 full 完成边界

PTX 文件包含两个实际入口：都从 shared[0..15] 向 global[0..15] 复制 16 字节，再提交 bulk group；一个执行 wait_group.read 0，另一个执行 wait_group 0。

证明先从实际 bulkCopyChunk 和 evalBulkCopy 得到同一组任意符号字节的源读/目标写事件，再检查实际 step/run 及退出。数据事件使用 async proxy 并位于线程 po 之外；没有伪造 mbarrier complete-tx。firstCommit 和提交组序号均从实际事件计算，requiredGroup 不依赖完成回调。

- .read 版本的实际源读事件 2 在等待 5 处完成。
- .read 版本的实际纯目标写事件 3 不在等待 5 处完成。
- full 版本的源读与目标写都在等待 5 处完成。

Common/Proof/Execution/Collectives/BulkByteTransport.lean 进一步从同一次实际 chunk 求值提取源/目标访问、事件身份、16 字节大小和逐字节相等性，并将真实 outgoing eval 产生的数据事件连接到同一图中的 issue 和 required bulk-group wait。只读等待仍逐事件检查是否包含读取。

这些是原始实际执行图上的数据来源/组完成回归。图中的 rf/co 占位，因此不声称联合 ComponentConsistent、完整 Observer 输出、硬件准入或论文应用迁移。shared 初始值、前置 generic→async proxy 同步及完整 source/ABI/target 准入仍应在真实 kernel 证明中另行建立。
