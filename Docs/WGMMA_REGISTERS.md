# WGMMA 寄存器前缀与完成组

本页核对当前 dense half/BF16→f32 m64nNk16 范围的寄存器安全条件，依据固定 [PTX9.4 §9.7.17.7.1–7.3](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-wgmma-proxy-operations)。这项对应保留现有运行语义；没有发现需要通过修改 Kernel Pre 解决的问题。

## 文件和阅读顺序

| 文件 | 作用 |
| --- | --- |
| [WgmmaRegisterSpecification](../Common/Proof/Correspondence/WgmmaRegisterSpecification.lean) | 直接表达真实 run/tick 的寄存器前缀、保护寄存器、同形状累加链、首个后继提交及完成组计数。 |
| [WgmmaRegisterCorrespondence](../Common/Proof/Correspondence/WgmmaRegisterCorrespondence.lean) | 将这些条件与原寄存器 guard 双向比较，连接真实 fetch、普通寄存器足迹和动态指令编号。 |
| [WgmmaRegisterContextRules](../Common/Proof/Correspondence/WgmmaRegisterContextRules.lean) | 将展开后的寄存器 guard 与已核对的矩阵结果表达连接到同一个 single/stream 的原22项见证。 |
| [RegisterUseProvenance](../Common/Proof/Execution/State/RegisterUseProvenance.lean) / [RunClockRules](../Common/Proof/Execution/Trace/RunClockRules.lean) | 复用的实际源码/足迹来源及动态时钟证明，不另写寄存器解释器。 |
| [wgmma-register-check.json](../References/wgmma-register-check.json) | 检查结论和完整传递源码闭包。 |

## 保护哪些寄存器

`Protected` 直接枚举所有目的累加器寄存器，以及寄存器形式 A 的四个片段寄存器。scale-d=false 仍有异步结果写入，所以不会取消目的寄存器保护。描述符和 scale-d 属于普通参数读取；原实际指令足迹保留这些访问，不把它们当成异步片段。

`AccumulatorChain` 只允许当前相同 M/N/K 形状、f32 累加器角色的默认顺序例外：两端都实际把该寄存器用于累加器，而且两端都不将它用于 A 片段。同名 A 寄存器不会因此获得累加链例外；half 与 BF16 的输入格式不同也不会自动改变当前共同的累加器形状。

## fence 与实际执行前缀

`Untouched` 量化真实 `registerUseAt` 返回的全部前缀记录；在开区间内既不能普通读取，也不能普通写入保护寄存器。`untouched_iff` 比较原读取/写入存在关系与这一直接表达，不使用外部提供的访问轨迹或“安全”标志。

`untouched_prefix_source` 在原程序准入下进一步恢复真实 fetch 的指令、该状态的普通寄存器足迹，并证明动态指令编号就是实际 run 前缀索引+1。前缀来自统一解释器，保留谓词执行和故障处理；没有用事件列表位置代替程序执行顺序。

`Fenced` 保留真实同线程 wgmma.fence、严格的指令先后、fence 到当前操作间的普通访问排除，以及期间其他 WGMMA 对同一寄存器的默认累加链条件。fence 不替代异步完成，也不直接提供 shared 数据跨 proxy 可见性。

## 完成组与 wait_group N

`GroupCompleted` 使用真实 issue、实际 wait 及 issue 后的首个同 family commit。若该 commit 的先行提交数为 c、wait 的先行提交数为 w，则完成条件为：

```text
c + N < w
```

计数包含真实空组。它不按事件编号推导顺序；po 决定哪些 commit 在前。没有 commit 的操作不会因 wait_group 自动被当作完成。此项复用既有独立原始事件和有限集合计数比较。

`WaitProtected` 还保留当前 WGMMA 操作与真实异步 issue 的身份联系、full WGMMA wait，以及等待前的普通访问排除和其他 WGMMA 累加链条件。该身份联系沿用原公共协议，本页不声称已独立认证其全部生成/匹配规则。

## 同一个候选中的结果

`guarded_result_iff` 替换原结果规则中的寄存器条件，并保留真实 group 匹配、整体 noMixed 和输入未 taint。它与[坐标下的矩阵结果](MATRIX_FRAGMENTS.md#wgmma片段坐标与有条件的矩阵结果)双向对应。

`CandidateConstraints.wgmma_register_result` 和 `Consistent.wgmma_register_result` 对单启动及真实顺序历史使用同一组 rf/co/cause 和原22项见证；未另外挑选局部合法性关系，也不无条件指定 Oracle D。

此项完成当前寄存器 guard 表达的对应，不代表完整集体会合、shared/proxy 可见性、访问分解、所有形状/dtype 或硬件包含关系已认证。原 Kernel PTX/Pre/Post、公共运行语义和全部已有异步协议保持。当前检查状态见 [validation.json](../validation.json)。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。
