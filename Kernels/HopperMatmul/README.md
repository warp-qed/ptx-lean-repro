# HopperMatmul：双缓冲 TMA / WGMMA 矩阵乘

本目录是论文 Hopper 应用的独立源码重建。当前已证明：任何给定的实际 Complete 执行，都能分解为完整入口、初始预取、任意有限次轮询与迭代、条件填充、输出写回和 ret 的真实执行轨迹；并已开始连接统一一致性见证。尚未完成整个 GEMM 的全称 Post、逐 Pre 同图非空洞性和最终 Observer。

## 计算与线程映射

一个 CTA 含 128 个线程，即一个 warpgroup，计算 C[64,8]=A[64,K]B[K,8]。K=16T，T≥2；A 为行主序，B 为列主序，输入为 f16，输出为 f32；数值使用论文的精确实数抽象。T 是运行时参数，不展开为固定两轮。

每个线程的四个累加寄存器依次对应 (row,col)、(row,col+1)、(row+8,col)、(row+8,col+1)，其中 row=16*warp+lane/4，col=2*(lane%4)。公共 wgmma64C 给出该分布及唯一拥有者；GeometryProof 连接实际 thread/warp/lane 与全部 128 个参与者。

## PTX 实现

kernel.ptx 保存完整 68 指令，Ptx.lean 保存固定 parser 的完整 AST。MapA、MapB、C 是三个 u64 参数，T 是一个 u32 参数，ABI 共 28 字节。

线程 0 初始化两个 mbarrier 并发布 async proxy fence；全部线程经过 CTA barrier。生产者先预取切片 0/1，随后每轮使用 t%2 对应的共享阶段，在 parity=(t/2)%2 的 acquiring wait 成功后使用 WGMMA。每个线程都执行实际 m64n8k16、commit_group 和 wait_group 0。CTA barrier 确认上一用途结束后，生产者才把 t+2 的切片填入刚使用的阶段。第二阶段的预取可以与当前阶段等待和计算重叠。循环保留任意 T，不通过同步矩阵乘替代异步指令。

A 的两个共享缓冲区为 [0,2048)、[2048,4096)，B 为 [4096,4352)、[4352,4608)，mbarrier 位于 4608/4616。TMA 和 WGMMA 均采用 K 连续的 32 字节 swizzle，每个阶段的事务字节数为 2048+256=2304。

## 规约与适用范围

Kernel.lean 的 Pre 约束 T≥2、TMA 有符号坐标范围、五个全局对象的对齐/不回绕/不交叠、实际参数字节、A/B 的初始化以及两个不透明 tensor-map 对象的符号字节。Pre 没有正确 Oracle、noMixed、给定输出或某个一致性见证的假设。初始 C 和其他未指定字节保持任意但固定。

PreSatisfiabilityProof 接受任意输入和权重，构造 T=3 的 Pre 实例；这只是前置条件非空，并非实际完成执行的存在性。

## 证明过程

1. Proof：完整 PTX 的 Lean 译码、68 条指令、28 字节 ABI 和统一准入。
2. SharedLayoutProof/TensorMapProof/SharedBoundsProof：实际 TMA 源矩阵坐标、事务字节数、共享目标边界/对齐，以及与 WGMMA descriptor 逐元素地址相同。descriptor 字段仍以 16 字节为单位，计算全部使用字节。
3. ParameterProof：实际四条参数加载和任意 Complete 执行的原始读值前缀；没有把返回值预设为 Pre 中的值。
4. ThreadHeaderProof/GeometryProof：真实线程编号、生产者条件、全部 warpgroup 参与者和分支。
5. BarrierAddressProof/BarrierInitProof/ProducerInitProof：真实对象字节访问、初始化事件、proxy fence 和生产者路径。
6. FirstBarrierProof/PrefillDispatchProof：各线程以自己的真实步数和时钟到达首个 CTA barrier，再分发到生产者预取或消费者循环初始化。
7. ExpectProof：两阶段实际 arrive.expect_tx 的求值和 2304 字节事务记录。

8. InitialTmaProof/InitialPairProof/PrefillProof：完整四次初始 TMA 的真实求值、数据事件与 complete-tx 记录；任意 Complete 执行按实际生产者或消费者路径到达循环初始化。没有预设正确 map 或传输载荷。
9. LoopInitializationProof/LoopReadyProof：实际计数器和四个 fp32 累加器初始化，以及源码 WGMMA fence。
10. StageControlProof/StageAddressProof：八条实际标量指令，阶段等于 t%2，parity 等于 (t/2)%2，所有共享地址对应选中阶段；保留计数器及累加器。
11. WaitInstructionProof/WaitProvenanceProof/PollStepProof/PollLoopProof：实际 try_wait 与回跳；对每次真实 Oracle 的 true/false 回答建立 WaitTrace。Complete 假设推出有限次失败后到达成功路径；这不是一般终止性证明。
12. DescriptorProof：五条实际指令生成的 64 位原始 descriptor 严格等于 SharedLayoutProof 中的编码，保留其他寄存器。
13. MultiplyIssueProof：实际阶段选择、任意有限轮询、descriptor 构造连接到 PC 39；保留公共解释器完整的操作数读取、Oracle 结果和事件来源。结果尚未绑定为矩阵乘值。
14. MultiplyControlProof：实际 commit_group、wait_group 0 与 CTA barrier；证明事件由真实指令发出，尚未据此声称完整同步协议成立。

15. RefillControlProof/RefillDispatchProof：实际 t+2、无符号范围比较、生产者条件与坐标移位；三个分支按真实 3/4/5 步到达 PC 51 或 PC 48，保留 32 位运算。

16. RefillTransferProof/RefillIterationProof/LoopBackedgeProof：条件填充真实 arrive.expect_tx 与两次 TMA，全路径到达计数器更新；实际加一、比较和循环回边。
17. ComputeSnapshotProof/IterationFramesProof/IterationProof/LoopTraceProof：实际计算、可选填充和回边组成完整迭代；Complete 前提下拼接任意有限长度的整轮轨迹，保留每次轮询和完整异步记录，不通过固定 T 展开替代循环。这不是一般终止性证明。
18. OutputAddressProof/OutputLayoutProof/OutputStoreProof/LoopResultRegistersProof/OutputExitProof：九条真实地址指令、全部 128×4 输出位置与 WGMMA 分布的严格对应、四次真实字节写回、最后 WGMMA 结果寄存器保持、ret 及给定完成步数上的最终状态相同。写出的数值尚未识别为矩阵乘。
19. ParameterShapesProof/EntryFramesProof/EntrySnapshotProof/RawExecutionProof：从实际参数读取到完整入口、全循环和退出，生成 RawExecutionSnapshot。它只在已经给定 Complete 时抽取实际记录，不能当作存在 Complete 执行的证明；也没有把 Oracle 参数字默认等同于 Pre 参数。
20. ConsistentGroupProof/SnapshotControlProof：真实发射记录与统一 Consistent 的同一执行图接入，取得实际 warpgroup 匹配；数值结论仍保留既有的计算同步条件。新的通用 WGMMA 记录唯一性和寄存器访问上界引理只包含可供所有 Kernel 使用的公共事实，未改变模型语义。

21. WgmmaSignatureBaseProof/EntryProof/LoopProof/OutputProof 与 WgmmaGraphSignatureProof：对完整实际执行中的全部 WGMMA 记录证明源程序签名，推导任意两次实际发射间适用的默认累加顺序，没有把此顺序添加为输入假设。
22. ComputeWaitRegisterUseProof、SourceRegionProof、InitializationFenceEventsProof、ComputeFenceNoTouchProof、ComputeRegisterSafeProof 与 WgmmaGraphRegisterSafetyProof：真实 commit/wait0 完成关系、动态寄存器访问位置、初始 fence 及完整源 CFG 共同推出实际观察图中所有已启动线程的 WGMMA 寄存器安全。包含任意有限轮询和循环轨迹；仍使用原有统一约束及同一见证。
23. WgmmaMemoryObligationsProof/WgmmaDotUpdateProof：寄存器安全前提已经消除；数值规则剩余的“无混合尺寸数据竞争、组输入字节未污染”保持显式。满足这两个尚未全称证明的条件时，一次真实发射的输出等于实际组记录的 A/B 点积加上其真实入口累加值；这不是原始输入矩阵的最终 Post。
24. WgmmaRecordOperandsProof/WgmmaGraphOperandLayoutProof：真实原始 descriptor 与两个 TMA 缓冲区严格对应，所有实际发射开启累加且不取负。实际 A/B 操作数逐元素地址连接已验证的 TMA swizzle 布局；地址等同不代表已证明读值来源。
25. ComputeSuccessfulAcquireProof/ComputeAcquirePhaseProof：实际成功 acquire parity wait 出现在同一图中的对应发射之前，并根据原有 mbarrier 生命周期选择了已完成主阶段。所选阶段与实际 tile 代数及其 TMA 完成、阶段复用之间的对应仍待证明，不能仅凭 parity 相同认定。


26. [ProgramMBarrierShapeBaseProof](ProgramMBarrierShapeBaseProof.lean) 及 Entry/Loop/Output/Graph 文件：从真实完整轨迹推出程序侧 mbarrier 形式。初始化精确位于生产者的动态指令8/9、slot0/phase0（对应静态PC7/8）；所有 arrive 均来自真实线程0，每次到达数1、expect-tx2304，不丢弃到达者。
27. [NonprogramBarrierBaseProof](NonprogramBarrierBaseProof.lean) 及 Entry/Loop/Output 文件：TMA 新 barrier 记录只能是该次真实 issue 的 release.cluster complete-tx，计数和对象来自实际求值；WGMMA 的共享输入读取不会生成额外 barrier 控制记录。该性质穿过初始预取、任意有限轮询、计算、条件填充和输出，覆盖整个实际运行。
28. [AllBarrierGraphProof](AllBarrierGraphProof.lean)、[BarrierProducerProof](BarrierProducerProof.lean)：把两种来源合到同一实际观察图；模型的 mbarrier 控制记录中没有 invalidate，初始化仅有上述两个源码点，所有 arrive 的 program point 属于同一个真实生产线程。
29. [BarrierLifetimeProof](BarrierLifetimeProof.lean)：由原有生命周期转移规则和上述无 invalidate 结论，证明同一对象的每个有效历史前缀中 epoch 为0。结论明确限制在 history 长度内；不约束见证在历史之后任意指定的状态。
30. [BarrierCountProof](BarrierCountProof.lean)、[BarrierHistoryCountProof](BarrierHistoryCountProof.lean)：在同一图和匹配见证的真实 opaque-object history 上得到以下计数不变量。公共辅助引理只提取已有求值器和转移的实际结果；没有增加 Consistent 条件。

令 A 为该对象历史前缀中实际 arrive 记录的数量；只要此时对象处于 active 状态，就有

$$
\mathrm{expected}=1,\qquad 0\le\mathrm{pending}\le1,\qquad
\mathrm{primary}+1=A+\mathrm{pending}.
$$

这里遍历的是该不透明 barrier 对象已有的控制历史，没有给普通GPU内存增加SC顺序。A 尚未证明等于某一循环轮次对应的到达数；因此，不能据此把 parity 相同的等待与某个 tile 代次直接等同。

[Proof.lean](Proof.lean) 现在导入上述控制历史证明、既有条件点积/成功wait证明与Pre实例，作为当前部分证明的统一入口。它仍没有原矩阵Post或逐Pre非空洞性定理。

下一步连接各轮 TMA 完成、共享数据来源和阶段复用的全局约束；参数绑定与 noMixed bootstrap 仍须独立解决。随后才能证明矩阵 Post、Observer 和共同 22 项约束的完整执行见证。不能用完整轨迹证明代替这些最终定理。

## 存在性与附加结论

已有独立 Pre 可满足实例。完整执行及 22 项约束的共同见证尚未构造；当前不计入已迁移 Kernel 数。

## 验证记录与边界

本目录基于统一公共模型接受冻结源码全量检查，随后按相同代码哈希发布。原公共解释器、Consistent结构、全部22项约束及旧Kernel规约均保留；本批另外连接已有bulk准入，没有改变其数据或完成语义。

论文报告 98 条指令；本源码为 68 条独立重建指令，没有作者源码身份或逐条一致声明。完整 PTX/ISA 语义对应、CUDA tensor-map 实际二进制编码、IEEE 舍入、UB-freedom、一般终止性和 GPU 硬件对应均未认证。

当前冻结证据：stage493 完整入口到退出轨迹的源模块及传递公理审计通过。stage545 对完整轨迹及单次发射寄存器协议的全量编译和传递公理审计已通过；stage558/562 因增量运行器冲突作废，不能使用其结果。独立缓存 stage563 基于冻结 stage545 重新检查全部新增模块及完整传递公理依赖，确认全部实际图寄存器安全、显式内存前提下点积更新和实际成功 wait/已完成主阶段连接通过；源码/公共模型哈希复核保持不变。PTX、原公共解释器、Pre 与一致性约束未修改。未计入公开已迁移 Kernel 数。

最新检查：2026-12-04T00:35:15.562002+00:00 的全新缓存回归检查全部项目Lean源及传递公理；2026-12-04T00:46:32.452508+00:00 的Python→Lean源码边界检查通过。此结果验证上述部分证明，并未建立原矩阵Post或逐Pre非空洞性。

控制历史证明扩展于2026-12-04T03:24:10.033215+00:00通过当前Proof入口及全项目传递公理审计，仅使用Lean标准三项公理。底层执行、前端、测试与原Kernel规约按精确哈希复用2026-12-04T02:22:03.519337+00:00的全新缓存模型回归；22项源码边界检查完成于2026-12-04T02:33:33.488302+00:00，其131个可达编译输入保持原哈希。这里记录的是增量证明检查，并未重新执行源码fixtures或建立原矩阵Post/逐Pre非空洞性。
