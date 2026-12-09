# cp.async 同步消费者：联合存在性与任意完成执行的正确性

本例与未等待的 CpAsyncWeak 使用相同的有限布局：global[16..23] 初值为 0，shared[0..7] 初值为 99，global[0..7] 是输出。PTX 加入 commit_group 和 wait_group 0 后再读取 shared 并写出。

证明按原论文的执行流程串联：

1. 外部 parser/export 产生源码 AST；Lean decoder 检查 body 与实际 program 相等。
2. 实际 step/run 完成 copy、commit、wait、load、store、exit；同一执行接入覆盖全部已分配 global 字节的 Observer。
3. 构造同一份 rf/co：copy source 从 global 初始化读取；shared load 从 copy write 读取；输出 Observer 从实际 store 读取。co 将初始化置于该字节的实际写之前。
4. 验证内存来源、值一致性、部分 coherence、single-copy/RMW atomicity、SC-per-location、因果公理，以及全部当前 CandidateConstraints 的控制协议与身份条件。
5. 独立证明 noMixedSizeRace，未利用 mixed-size race 关闭内存公理。
6. 唯一 commit 及组序号从实际动态事件计算，推出 copy write 在实际 full wait 完成，并得到每个字节的完整 cause。
7. 最终一个存在性定理同时给出同一个 e 和 w 的 Complete、全部当前组件约束、noMixedSizeRace、shared load 的实际 rf 来源、等待后的字节因果关系和输出 0；输出首字节区别于 shared 初始化的 99。

Common/Proof/Relations/CopyWaitCausalityRules.lean 的公共引理只在实际没有 mbarrier 且所有实际 group wait 都属于普通 copy family 时，排除不可能的 bulk/WGMMA/mbarrier 发布分支。普通 copy wait 及其 computed completion 边完整保留在基础因果关系中。

本例的输入/初始化仍固定；新增 CpAsyncSynchronizedCorrectness.lean 对任意 oracle、任意有限运行步数、任意合法 Observer 域及任意共同约束见证，证明所有完成执行的输出为输入0，并证明输入区域不变。任意输入参数化尚未完成。这里的 ComponentConsistent/CandidateConstraints 仍不是已完成语义复核的论文最终 Consistent。完整 source/ABI/target 准入、UB/硬件对应、通用同步见证、顺序组合及应用迁移尚未完成；本例不计入论文应用迁移。

## 任意完成执行的证明过程

在上面的构造见证之外，新增独立的全称证明，避免仅选择正确的 oracle 来构造一个成功执行：

1. 从实际退出及故障吸收性反推 copy 与 load 必须成功求值，得到未知的8字节 payload 和未知的 u64 读取值；至少运行6步，退出后状态吸收。无期望值或正确 oracle 前提。
2. 从实际 run 推出事件正规形。任意合法 Observer 域接在11个程序/边界事件之后，不要求使用本例构造见证选取的 canonical 域或次序。
3. 从实际事件分类与有限物理布局，证明输入字节无写入；所有程序内存操作均为对齐8字节，任意 Observer 的潜在竞争写都由实际退出/API完成路径排序，独立得到 noMixedSizeRace。
4. 通用 ReadSourceLaw/ValueAgreement 将未知复制 payload 恢复为输入初值；没有把输入 payload 作为全称定理假设。
5. 唯一 commit 及实际事件计数推导 requiredGroup；计数证明允许任意 Observer 数量。copy write → full wait → load 的完整 cause 逐字节成立。
6. 排除 load 与写/写竞争造成的 taint。通用来源、值一致性、初值在 co 中先于实际写、因果规则，共同强制 load 来自实际 copy write；由字节编码单射性得到 load 的 u64 值为0。
7. 对任意合法域，利用覆盖性质找出相应输出 Observer；由实际 store、API完成、唯一写和共同内存规则推出最终输出0，同时输入区域保持初值。
8. component_correct_and_nonvacuous 将上述全称结论与原有同图联合见证组合，既证明“每个完成且组件一致的执行都正确”，也构造“这样的执行确实存在”。

主要入口为 UnknownOracle.complete_component_observed_output_zero、
complete_component_input_frame、component_correct_and_nonvacuous。
这些结论不证明终止、不涵盖任意输入，也不将当前 ComponentConsistent 改称论文最终 Consistent。
