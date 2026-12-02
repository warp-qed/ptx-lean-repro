# cp.async.mbarrier.arrive 数据完成路径

本例使用有限模型内存坐标：global[16..23] 是 8 字节输入，shared[0..7] 是复制目标，shared[8..15] 是单独的 mbarrier 对象。两块 shared 区域不重叠。PTX 文件含 acquire 与 relaxed 两个入口。

## 执行及证明顺序

1. 初始化 v0 屏障，预期到达数为 1。
2. 发起 8 字节 cp.async；其 source read 和 destination write 拥有异步身份，不属于发起线程的 po。
3. cp.async.mbarrier.arrive.noinc 追踪该线程先前发起的实际复制，生成独立的异步 arrive-on。本例已在初始化的计数 1 中计入这个 arrival。
4. 构造真实历史 [init, async arrival, successful wait]：初始化后 pending=1，arrival 后 phase 从 0 变成 1，parity=0 的成功等待观察已完成的旧 phase。逐项证明 MBarrierProtocol，另外证明 CopyMBarrierProtocol 的来源、唯一性和无预留条件。
5. 实际 run 到读取并退出。acquire 版本按每个 shared 字节得到 copy write → post-wait load 的完整计算因果关系。
6. relaxed 版本也有有效的对象历史和成功等待，但不能提供 copyMBarrierAcquiringCompletion。这里只排除了这条 instruction-specific acquire 发布路径，未声称排除所有其他可能因果路径。

通用模块另证明默认形式的同步 pending-count 预留和异步 arrival 的实际事件来源，以及 .noinc 无预留；fixture 中默认形式仅检查实际 eval 的事件生成，完整生命周期/发布对照使用 .noinc。

## 覆盖范围

这里的 graph 来自实际 run 的原始线程事件；rf/co 是占位关系，因此本例不声称满足联合 ComponentConsistent。完整带 Observer 的同步执行存在性、任意轮询次数的控制结论、source/ABI/target 准入和硬件语义对应尚未完成。源码 parser/export 为外部信任边界，Lean 对生成 body 解码与实际 program 的相等性进行检查。该条目不计入论文应用 kernel 迁移。
