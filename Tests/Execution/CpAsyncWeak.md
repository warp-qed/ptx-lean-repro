# 未同步 cp.async 的旧值执行

这是公共模型的回归用例，不计作论文应用迁移。相关代码集中在同目录的
[CpAsyncWeak.ptx](CpAsyncWeak.ptx) 和 [CpAsyncWeak.lean](CpAsyncWeak.lean)。

程序发出一次 8 字节 global→shared 异步复制，随即读取 shared，再将读取值写到另一个 global 单元。它没有 commit 或 wait。三个区域分配独立：

| 分配 | 模型中的地址 | 初值 |
| --- | --- | --- |
| 输入 allocation0 | global[16..23] | u64(0) |
| 共享 allocation1 | shared[0..7] | u64(99) |
| 输出 allocation2 | global[0..7] | u64(11) |

这里的字面地址是有限布局测试环境中的逻辑地址，不是已验证可提交给驱动的真实分配或完整 launch ABI。

证明构造一份实际完整执行及其同图关系见证。复制的源读取得初始化的 0，复制写入 shared 的数据也是 0。后面的 shared load 从 shared 初始化取得 99，普通寄存器数据流使 global store 写入 99。最终 Observer 读到这次普通 store。

主要依赖如下：

1. PTX 导出后的函数体由现有 Lean decoder 解码为同一份 program。run/step 逐条生成真实复制读写、load/store、退出事件；所有线程已退出。
2. 逐字节 rf 为输入读、shared load 和 global Observer 选择实际初始化/写入来源；co 将初始化排在同字节的实际写入前。它们是这一个构造性见证的选择。
3. 从完整计算出的 wgmmaAwareCause 证明复制写入4不能因果先于 shared load5。API 完成可以通向最终 Observer，但不能追溯同步较早的 load。
4. 复制写入与 load 的访问范围相同，确实构成 uniform race。所有其他内存操作也经过范围检查；全局 Observer 的潜在冲突由实际 exit/API 路径排除。因此显式证明 noMixedSizeRace，再启用共同内存公理，未使用 mixed-size 情况的空洞适用性。
5. 在同一执行及同一 rf/co/匹配见证上验证全部 CandidateConstraints，包括身份、端点、协议和内存公理。没有执行的构造通过实际 getter 的空缺证明排除。
6. complete_joint_uniform_race_stale_output_exists 组合 Complete、全部约束、无 mixed-size race、实际 uniform race，以及输出99与输入0的区别。

预期输出没有被加入公共一致性定义。源程序、oracle 和观察值是一个存在性证明所选择的具体候选，随后接受所有公共规则的检验。

这是异步复制的弱行为回归；它本身没有展示一种排除所有 SC 异步事件交错的结果，不能替代独立的经典非 SC 内存 litmus。完整论文 Consistent、模块/ABI/target admission、UB-freedom、硬件对应和论文应用迁移仍未完成。外部 parser/exporter 仍是信任边界。
