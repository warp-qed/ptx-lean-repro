# HopperMatmulParam

独立复现的按值描述符接口版本：MapA/MapB各为128字节固定入口参数，C/T为标量入口参数。实际PTX保留双缓冲TMA/mbarrier/WGMMA流水线，仅把两个描述符指针加载替换为cvta.param；共68条指令，不是作者未公开的98条源码。

Kernel.lean定义实际公共模型启动、参数窗口、global/param物理别名、实际初始参数映像、原矩阵计算的Pre/Post。参数映像从初始字节读取；parameterByte只描述合法host输入，不用于执行时生成描述符。参数窗口可含任意padding，最低覆盖268字节。SharedLayoutProof.lean复用既有Hopper布局数学，仅调整变体命名空间。

源码/准入、启动构造与Pre可满足性已通过Lean检查。证明链目前为：SourceProof将实际PTX接到公共program；PreProof构造合法host参数与矩阵输入；ParameterInputProof从实际初始参数映像的全部128个片段还原每个描述符；SourcePrefixProof核对实际前两条cvta.param指令，并从成功执行推出后续描述符读取对任意Oracle都只能得到host传入的MapA/MapB，且不消耗Oracle查询。后两个步骤不假设最终矩阵乘结果。

矩阵输入的数值范围与原全局描述符重建版相同；参数窗口、对齐、不回绕和分配互不重叠属于实际更改后的入口ABI。普通global/shared矩阵数据读取仍采用公共Oracle/内存模型。参数缺失或描述符片段不完整会失败，不回退到Oracle。

全称正确性、逐Pre联合非空洞性仍未完成，不计入已迁移Kernel。原全局描述符版本的反例保留为回归诊断，不能据此声称该旧PTX已经满足原Post；本目录也不代表取得了作者98条PTX源码。全部专用布局与证明在本目录；公共读取规则及全部一致性约束来自同一公共模型。

## Kernel 做什么

计算 `C = A × B`，其中 `A` 为 `64 × (16T)` 的行主序矩阵，`B` 为 `(16T) × 8` 的列主序矩阵，`T ≥ 2`。128个线程构成一个warpgroup，每个线程最后写出4个结果元素。数值规约使用论文的实数抽象。

线程0负责TMA搬运；所有线程参与WGMMA。先把前两个K方向分块放入两组shared缓冲，随后第 `t` 轮消费 `t mod 2` 号缓冲，等待该缓冲的mbarrier，再执行一次 `m64n8k16` WGMMA。计算完成并经过CTA屏障后，线程0把第 `t+2` 个分块填回已消费的缓冲。每轮累加16项，最后把各线程的4个累加器写回C。屏障phase由 `⌊t/2⌋ mod 2` 决定。

## 证明如何连接

1. **入口值从哪里来。** `ParameterWindowProof`、`ScalarInputProof`、`EntryProof`把实际前4条指令连接到host的MapA、MapB、C、T。描述符地址来自真实ABI转换；描述符内容来自实际初始参数字节。普通矩阵数据的Oracle保持任意。
2. **实际程序如何运行。** `ThreadHeaderProof`、`ProducerInitProof`、`FirstBarrierProof`沿真实线程分支到达初始化后的第一道屏障。入口和第一道屏障无需先假设Complete；`RawExecutionProof.complete_raw_execution`进一步从原Pre和任意实际Complete运行分解出预取、所有轮询、每轮WGMMA/回填、输出与ret。完整控制流及其事件证据已通过检查，仍未推出矩阵Post。
3. **每次TMA究竟搬了什么。** `InitialTmaProof`保留实际描述符输入分类、数据查询起点、读写事件与complete-tx事件；`FixedTransferInputProof`、`DescriptorRegisterProof`把这些事件绑定到host描述符及沿控制流保持的地址。输入区未被写入、预取的实际矩阵写入以及满足源程序寄存器/计数器不变量的回填矩阵写入已通过检查；OriginalPreMapControlProof 和 AllSourceMatrixDataProof 已沿同一实际循环日志恢复描述符寄存器、tripCount 与 counter 不变量，因此每次启用的真实回填都已连接到矩阵写入证据，不再要求调用者另供每次循环的不变量。
4. **怎样推出矩阵结果。** `NoMixedProof.complete_pre_no_mixed`已从原Pre和实际Complete运行推出全局混合宽度约束；`candidate_memory_laws_of_pre`因此启用同一候选的内存公理。接下来还需用原有同步/proxy/异步协议证明每轮WGMMA读到对应分块，并归纳累加器的部分和，最后连接输出和Observer。不能把正确输入值、noMixed或结果正确性作为额外假设。
5. **怎样排除空洞证明。** 还需在同一候选上证明实际指令执行、Complete及全部Consistent约束。只有操作轨迹，不能算完成联合非空洞性。

## 当前已完成的关键闭环

`PrefixMemoryBaseProof`到`MemoryRegimeProof`沿实际入口、预取、任意有限轮询、WGMMA、回填和ret分类全部内存访问。固定入口和描述符读只命中输入分配；shared数据访问为对齐的2字节f16；输出为对齐的4字节存储。`GlobalStoreObserverOrderingProof`仅为混合宽度检查补齐真实输出存储到API单字节观察的顺序，不证明数值Post。

`NoMixedProof`据此对同一实际候选推出全局`noMixedSizeRace`，随后直接使用公共`CandidateConstraints.enabled_memory_laws`。这里没有增加Pre字段、Oracle值限制、SC执行计划或一致性约束。`PrefillMatrixDataProof`在现有候选约束下推出四次真实预取写入的矩阵值；`RefillMatrixDataProof`在已列出的源程序描述符寄存器、tripCount及counter不变量下推出对应回填值。

WgmmaGraphRegisterSafetyProof 已从实际入口 fence、每轮 commit/wait_group 0 和寄存器访问分类推出所有真实匹配组的寄存器安全。group_synchronized_iff_memory_obligations 因而只剩 shared 输入的未污染性；这个条件仍是待证明结论，没有加进 Pre 或 Consistent。

SourceGenerationBindingProof 到 SourceWaitPhaseUniquenessProof 连接同一次执行中的 CTA、WGMMA、回填日志及 producer arrival 序号，推出任意真实成功等待的 phase。AllSourceTmaCompletionProof 将每次真实矩阵搬运与其自身 complete-tx 绑定到同一候选图；TmaCompletionHistoryProof 恢复该 complete-tx 的实际历史位置、active 状态与 epoch。TmaAcquiringCompletionProof 进一步证明：**若已证明该完成事件属于等待实际观察的 phase**，则原有公共规则可推出 acquiring completion。这里的“若”没有被隐藏；该连接定理本身不证明每次 copy 的阶段归属，也不证明矩阵 Post。

## 剩余证明依赖

1. 已完成每次实际回填与源程序不变量的连接；后续数值证明可直接调用 graph_all_source_refill_matrix_data_of_candidate。
2. 从真实producer arrive、consumer wait与copy complete-tx的phase匹配推出共享读取的来源与未污染性，证明缓冲复用安全。成功等待已在原有生命周期/同步约束下绑定到 floor(counter/2)；每次copy自身complete-tx的对应阶段仍是待证明的关键依赖，不能仅凭相同对象地址或字节数认定匹配。
3. 将实际WGMMA读取值、同步后的矩阵规则和累加器部分和归纳连接起来，推出矩阵Post和Observer字节。
4. 对每个合法Pre构造同一个实际候选的Complete及全部Consistent见证。操作分解和guard证明都不等于联合非空洞性。

所有本轮证明模块及其传递依赖已由hina上的Lean串行检查，完整项目公理审计通过。全模型完整性、作者源码一致性、原生CUDA描述符位编码对应关系仍未认证；Hopper矩阵Post与联合非空洞性仍未完成。
