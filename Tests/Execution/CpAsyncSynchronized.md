# cp.async 同步消费者的联合存在性见证

本例与未等待的 CpAsyncWeak 使用相同的有限布局：global[16..23] 初值为 0，shared[0..7] 初值为 99，global[0..7] 是输出。PTX 加入 commit_group 和 wait_group 0 后再读取 shared 并写出。

证明按原论文的执行流程串联：

1. 外部 parser/export 产生源码 AST；Lean decoder 检查 body 与实际 program 相等。
2. 实际 step/run 完成 copy、commit、wait、load、store、exit；同一执行接入覆盖全部已分配 global 字节的 Observer。
3. 构造同一份 rf/co：copy source 从 global 初始化读取；shared load 从 copy write 读取；输出 Observer 从实际 store 读取。co 将初始化置于该字节的实际写之前。
4. 验证内存来源、值一致性、部分 coherence、single-copy/RMW atomicity、SC-per-location、因果公理，以及全部当前 CandidateConstraints 的控制协议与身份条件。
5. 独立证明 noMixedSizeRace，未利用 mixed-size race 关闭内存公理。
6. 唯一 commit 及组序号从实际动态事件计算，推出 copy write 在实际 full wait 完成，并得到每个字节的完整 cause。
7. 最终一个存在性定理同时给出同一个 e 和 w 的 Complete、全部当前组件约束、noMixedSizeRace、shared load 的实际 rf 来源、等待后的字节因果关系和输出 0；输出首字节区别于 shared 初始化的 99。

Common/PTX/CopyWaitCausalityRules.lean 的公共引理只在实际没有 mbarrier 且所有实际 group wait 都属于普通 copy family 时，排除不可能的 bulk/WGMMA/mbarrier 发布分支。普通 copy wait 及其 computed completion 边完整保留在基础因果关系中。

本例构造一个具体初始化/输入上的联合一致性见证，并非任意输入/任意 oracle 的 kernel 正确性定理。这里的 ComponentConsistent/CandidateConstraints 仍不是已完成语义复核的论文最终 Consistent。完整 source/ABI/target 准入、UB/硬件对应、通用同步见证、顺序组合及应用迁移尚未完成；本例不计入论文应用迁移。
