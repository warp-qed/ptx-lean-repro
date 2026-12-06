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
3. **每次TMA究竟搬了什么。** `InitialTmaProof`保留实际描述符输入分类、数据查询起点、读写事件与complete-tx事件；`FixedTransferInputProof`、`DescriptorRegisterProof`把这些事件绑定到host描述符及沿控制流保持的地址。这些接口与预取后的地址保持已通过检查；各轮读写到正确矩阵分块的全局一致性论证仍需完成。
4. **怎样推出矩阵结果。** 还需由真实事件的字节位置证明内存公理启用条件，再用原有同步/proxy/异步协议证明每轮WGMMA读到对应分块，并归纳累加器的部分和，最后连接输出和Observer。不能把正确输入值、noMixed或结果正确性作为额外假设。
5. **怎样排除空洞证明。** 还需在同一候选上证明实际指令执行、Complete及全部Consistent约束。只有操作轨迹，不能算完成联合非空洞性。

## 剩余证明依赖

1. 从原Pre正向构造两条实际cvta和C/T的ld.param，随后沿实际控制流保持描述符地址，覆盖每次prefill/refill的固定map读取。仅证明“若转换成功则读对map”不足以完成这一步。
2. 从实际全路径事件恢复每次访问的大小和物理位置：描述符128字节、矩阵元素2字节、屏障8字节、输出4字节，以及C/T入口参数。用原Pre的不交叠和布局推导公共内存公理的启用条件，不能将noMixed加进Pre。
3. 连接真实producer arrive、consumer wait和每个copy的complete-tx所在phase，再证明WGMMA共享读取来自对应slice且阶段复用安全。只能使用原22项约束已有的顺序关系，不能增添issue到控制完成的自动因果边。随后用实际累加循环推出矩阵Post和Observer字节。
4. 在同一个候选上构造真实指令执行、Observer与全部一致性见证，证明逐Pre的ConsistentComplete。Complete/FaultFree的操作轨迹本身不足以证明非空洞性。

ParameterWindowProof现已从原Pre证明两条实际cvta必然成功，并核对两份描述符的完整128字节跨度。它适用于任意合法参数窗口及线程，不限于demo启动；公共整段访问检查和相关入口引理的专项检查已通过，本轮完整模块回归及公理审计已通过。这些结论尚不是矩阵Post或联合非空洞性。
