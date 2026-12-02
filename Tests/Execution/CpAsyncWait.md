# cp.async 完成后排除旧值的对照验证

本例与 CpAsyncWeak 使用相同的 8 字节输入和 shared 初始化：输入为 0，shared 初值为 99。复制之后增加 cp.async.commit_group 和 cp.async.wait_group 0，再读取 shared。

证明按以下顺序推进：

1. PTX 源码经外部 parser/export 和 Lean decoder 得到同一个 program；parser/export 仍是外部信任边界。
2. 实际 step/run 证明复制、提交、等待、读取和退出产生所列事件。故意让读取 oracle 返回 99，局部执行依然可以退出。
3. 从实际唯一 commit 和计算得到的组序号证明 requiredGroup，再推出实际 copy 写事件在完整等待处完成。
4. 对每个 shared 字节，使用既有 copy/proxy 因果规则推出写事件 3 到读取事件 6 的完整 wgmmaAwareCause。
5. 全部访问都是对齐的 8 字节访问，独立证明 noMixedSizeRace。唯一写事件已因果先于读取，因此读取未被 race 污染。
6. 对任意 rf/co，当前 MemoryAxioms 中的 source、coherence、causality 和 value agreement 强迫读取等于实际复制值 0；与 oracle 的 99 冲突。因此 stale_execution_rejected 排除这条旧值轨迹。

graph 使用实际 run 的原始线程事件；本例不声称已构造完整带 Observer 的同步执行存在性见证，也不替代论文最终 Consistent、完整 source/ABI/target 准入或硬件语义对应。它是与未等待弱例成对的、非空实际执行上的内存约束否定测试。不是论文应用 kernel 的迁移成果。
