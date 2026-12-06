# HopperMatmul：双缓冲 TMA / WGMMA 矩阵乘

本目录是论文 Hopper 应用的独立源码重建。当前已证明：任何给定的实际 Complete 执行，都能分解为完整入口、初始预取、任意有限次轮询与迭代、条件填充、输出写回和 ret 的真实执行轨迹；已有 T=2 诊断执行的全部22项约束和统一 Consistent/Complete 现已接合。尚未完成整个 GEMM 的全称 Post、逐 Pre 同图非空洞性和最终 Observer。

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
3. ParameterProof/DirectParameterProof：四条实际入口参数指令从固定启动镜像直接读取 MapA、MapB、C、T；任意普通数据 Oracle 下均不消费查询，不存在旧版 Oracle 参数读取或回退。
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
19. ParameterShapesProof/EntryFramesProof/EntrySnapshotProof/RawExecutionProof：从实际参数读取到完整入口、全循环和退出，生成 RawExecutionSnapshot。它只在已经给定 Complete 时抽取实际记录，不能当作存在 Complete 执行的证明；入口参数字由固定启动镜像直接读取，普通数据读取仍由 Oracle 提供。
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

这里遍历的是该不透明 barrier 对象已有的控制历史，没有给普通GPU内存增加SC顺序。下述扩展已将A连接到真实producer源码的到达序号，并在加载到的T满足原范围界时推出producer arrive的tile代数。consumer wait与它自己所需tile的匹配仍未证明；parity相同仍不足以认定该匹配。

31. [BarrierArrivalPhaseProof](BarrierArrivalPhaseProof.lean)、[BarrierArrivalOrderProof](BarrierArrivalOrderProof.lean)、[SourceHistoryOrderProof](SourceHistoryOrderProof.lean)：实际arrive消耗唯一pending到达，因此其主阶段等于此前实际arrive数；同一对象中arrive的历史顺序与真实producer指令顺序相同，每个主阶段最多一个arrive。成功wait时可能已有下一阶段的arrive，故精确公式是selected+2=A+pending，不能直接使用A−1。
32. [SourceArrivalBaseProof](SourceArrivalBaseProof.lean)、[SourceArrivalEntryProof](SourceArrivalEntryProof.lean)、[SourceArrivalLoopProof](SourceArrivalLoopProof.lean)、[SourceArrivalOutputProof](SourceArrivalOutputProof.lean)：对实际完整执行的事件列表做保序投影。初始两个arrive精确位于动态指令13/16，随后只在真实refill分支发出；TMA、WGMMA、任意有限次轮询及输出不增加program-agent arrive。非producer没有arrive。它们没有产生新的异步测试程序。
33. [SourceArrivalClockProof](SourceArrivalClockProof.lean)、[SourceArrivalProjectionOrderProof](SourceArrivalProjectionOrderProof.lean)：每个refill的指令编号来自实际runState且严格位于该次迭代内；完整源码投影严格递增。日志没有另行选择一组期望时钟。
34. [SourceArrivalLookupProof](SourceArrivalLookupProof.lean)、[SourceArrivalGraphProof](SourceArrivalGraphProof.lean)、[SourceArrivalHistoryProjectionProof](SourceArrivalHistoryProjectionProof.lean)、[SourceArrivalHistoryBijectionProof](SourceArrivalHistoryBijectionProof.lean)、[SourceArrivalHistoryRankProof](SourceArrivalHistoryRankProof.lean)：同一物理对象的控制历史arrive投影与实际producer源码投影逐项相等，排除遗漏、重复和重排；因此实际primary正是该arrive在源码对象序列中的序号。
35. [SourceGenerationProof](SourceGenerationProof.lean)、[SourceGenerationStageRankProof](SourceGenerationStageRankProof.lean)、[SourceGenerationBindingProof](SourceGenerationBindingProof.lean)：当实际加载字T满足2≤T≤2^27时，源码产生的tile标签严格为0,…,T−1。真实对象位于物理分配6的4608/4616，标签g选择g%2阶段，过滤到该对象后g的序号为⌊g/2⌋。t+2的32位不回绕条件由加载字范围明确推出，没有忽略回绕。
36. [ProducerGenerationPhaseProof](ProducerGenerationPhaseProof.lean)：将上述结果合到同一实际图及原22项约束，得到每个实际producer arrive的

$$
\mathrm{stage}(g)=g\bmod2,\qquad
\mathrm{primary}(\mathrm{arrive}_g)=\lfloor g/2\rfloor.
$$

这里的局部定理以实际加载字 T 的范围为前提；DirectParameterProof / ParameterPrefixValueProof 将它等同于固定启动 T，OriginalPreWaitPhaseProof 再用原 Pre 消除范围义务。没有增加 Pre 或 Consistent 条件。该结论也没有把consumer wait、TMA完成或共享读值自动绑定到g。

37. SourceWgmmaBaseProof/EntryProof/LoopProof/OutputProof/ClockProof/LookupProof：完整实际源码中每轮恰有一个WGMMA发射，所有真实program point按实际runState指令编号递增；入口、TMA、任意有限轮询、refill、输出及ret不伪造额外发射。对加载到的T，实际发射数是max(1,T)，保留源码T=0仍执行首轮的行为。
38. 公共[WgmmaGenerationRules](../../Common/PTX/WgmmaGenerationRules.lean)只从原有WgmmaGroupRules提取完整warpgroup参与关系，不含本例的线程配置、源码、矩阵或期望计数。CollectiveGenerationProof连接本例全部128线程，证明它们具有相同的实际generation集合；CTA barrier对已退出线程的豁免不能代替这一步。
39. [CollectiveSourceOrderProof](CollectiveSourceOrderProof.lean)将完整源码投影、同一实际图的唯一program point、完整参与及generationOrder合并，得到各线程实际generation序列逐项相同：

$$
L_t=L_{t'},\qquad
\max(1,T_t)=\max(1,T_{t'}).
$$

其中generation编号可以有间隔，不预设从0连续编号。若某个实际加载字满足T≥2，则所有线程的实际加载T均与它相等。T=0/1仍被原源码视为一次迭代；该局部源码计数结论不将0/1判等；实际入口的固定参数等式由单独的直接读取定理给出。证明中的pointGeneration只是读取既有见证generation的辅助函数，实际发射域上的查找值已由真实事件和唯一program point证明；它不参与Oracle、解释器、Pre或Consistent。入口参数的直接读取证明另行给出了各线程加载 T 与固定启动参数的等式。

40. [CollectiveSourceOrdinalProof](CollectiveSourceOrdinalProof.lean)与[CollectiveSourceCounterProof](CollectiveSourceCounterProof.lean)：相同实际WGMMA generation对应相同实际源码序号，再由真实循环清单确定其32位counter相同。这里使用的是完整源码实际运行的清单，不是假定描述符相同就表示同一块数据。
41. SourceCtaBaseProof/EntryProof/LoopProof/OutputProof/ClockProof/LookupProof与[SourceCtaPairingProof](SourceCtaPairingProof.lean)：实际源码中有一次入口CTA屏障，每轮再有一次。计数为1+max(1,T_t)，包括T=0/1的源码路径、任意有限轮询及生产者/消费者不同长度的入口。到达与返回的清单来自同一实际路径，逐项对应。返回投影仅将其真实slot1/phase1位置规范到调用基点，原始事件及原pairedReturn约束均保留。
42. [CtaCollectiveSourceOrderProof](CtaCollectiveSourceOrderProof.lean)：先由WGMMA实际参与得到相同循环次数，再使用原FullCTABarrierRules.ready及严格源码代次顺序，证明各线程CTA代次序列逐项相同。对“已退出线程”没有无条件豁免：保留其在该资源上所有到达代次更早的必要条件。通用有限列表推理位于公共[BarrierGenerationRules](../../Common/PTX/BarrierGenerationRules.lean)，不包含本例参数或源码。
43. [CtaSourceSynchronizationProof](CtaSourceSynchronizationProof.lean)：同一实际源码屏障序号的消费者arrival与生产者return之间存在原模型的barrierSW同步边。循环counter为g的屏障在整个源码屏障清单中为g+1，序号0为入口屏障。代次编号允许有间隔；没有把WGMMA集体参与误作内存同步。
44. 公共[MBarrierPhaseOrderRules](../../Common/PTX/MBarrierPhaseOrderRules.lean)与本例[BarrierWaitOrderProof](BarrierWaitOrderProof.lean)：在实际受协议约束且没有invalidate的对象历史中，primary不随更新倒退；同对象上按源码先后发生的成功wait，选择的phase不倒退。请求不同parity时至少前进一次。该结论仍未单独证明wait选择floor(g/2)，不能代替消费者等待与实际tile的完整对应。

45. [IterationControlClockProof](IterationControlClockProof.lean)与[SourceControlLogProof](SourceControlLogProof.lean)：把同一轮真实counter、CTA屏障、WGMMA发射与启用的refill放进一份共同清单。相对CTA调用位置，WGMMA在前3条、成功wait在前10条、启用的生产者refill arrive在后6条动态指令；这些位置由真实快照和解释器运行证明，保留所有失败轮询。
46. [WaitRefillControlOrderProof](WaitRefillControlOrderProof.lean)：对实际启用refill的轮次g，消费者成功wait经“本线程po → CTA arrival → 原barrierSW → 生产者return → po”到达tile g+2的生产者arrive。这是原w.base中的控制链，原mbarrierSerialization据此排列同一对象的历史；没有加入TMA数据到控制的虚构边。
47. [SourceWaitPhaseLowerBoundProof](SourceWaitPhaseLowerBoundProof.lean)：按真实源码序号归纳，g与g−2使用同一物理屏障且请求相反parity。原成功wait历史单调性迫使phase至少前进一次，因此该轮选择phase≥floor(g/2)。这一下界不要求加载T等于预期参数。
48. [JointSourceGenerationPhaseProof](JointSourceGenerationPhaseProof.lean)与[SourceWaitPhaseUpperBoundProof](SourceWaitPhaseUpperBoundProof.lean)：在生产者实际加载T满足2≤T≤2^27时，已有生产者phase证明接到共同清单的具体refill arrive，控制链给出消费者phase≤floor(g/2)。[SourceArrivalTotalCountProof](SourceArrivalTotalCountProof.lean)处理没有后续refill的最后两块：每个物理屏障的真实arrival总数为floor((T+1-stage)/2)，原成功wait计数平衡限制其phase，不能等待不存在的未来phase。
49. [CompleteSourceWaitPhaseProof](CompleteSourceWaitPhaseProof.lean)与[SourceWaitPhaseUniquenessProof](SourceWaitPhaseUniquenessProof.lean)将上下界合并：对同一实际Complete图、同一原22项约束、任意线程及任意有限轮询，在生产者实际加载T的上述局部范围下，每个实际counter g对应的成功wait选择phase=floor(g/2)。相同源码成功位置的任意实际事件ID也满足该结论，由原uniqueProgramPoints排除查找选择的影响。实际加载 T 与固定启动参数的绑定由 DirectParameterProof / ParameterPrefixValueProof 提供；该定理没有增加Pre或Consistent条件，也不是TMA数据值、矩阵Post或非空洞性证明。

50. [ArrivalWaitPhaseOrderProof](ArrivalWaitPhaseOrderProof.lean)与[SourceBarrierSynchronizationProof](SourceBarrierSynchronizationProof.lean)：匹配到同一真实primary phase的生产者release arrive，必须先于消费者成功acquire wait出现在同一对象历史中；反向顺序会要求primary从q+1倒退至q。两条源指令的真实cta scope覆盖全部128线程，据此重建原mbarrierPhaseSW。
51. [TmaCompletionScopeProof](TmaCompletionScopeProof.lean)从原AsyncIdentityRules.issueOwner和实际copy/complete-tx归属推出complete-tx的真实issuer；其release.cluster与本例acquire.cta互相在scope内。该引理保留实际issue emitter前提，不把issue或其前驱放到隐式complete-tx之前的BC中。每个具体copy的完成phase与tile的对应仍需继续证明。
52. 公共[WgmmaReadOnlyRules](../../Common/PTX/WgmmaReadOnlyRules.lean)证明任意实际WGMMA不会新增内存写入，只改变既有寄存器结果；与kernel专用WriteSpaceBase/Entry/Loop/OutputProof结合，得到所有实际Complete源码路径只写global/shared空间。这一步允许任意加载参数、TMA map、有限轮询和Oracle结果，不依赖Pre或noMixed。
53. [ParameterReadonlyProof](ParameterReadonlyProof.lean)再用本例物理layout证明ABI allocation3没有写入、参数读取不被taint；[ParameterReadGraphProof](ParameterReadGraphProof.lean)定位四条真实ld.param事件，包含逐byte地址映射。[ParameterFoundationProof](ParameterFoundationProof.lean)构造固定28字节入口镜像和唯一 ParameterArgument；[DirectParameterProof](DirectParameterProof.lean)证明四条实际 ld.param 对任意数据 Oracle 返回启动的 MapA、MapB、C、T 且查询编号保持0。[ParameterValueProof](ParameterValueProof.lean)仅保留原Pre字节条件，[ParameterPrefixValueProof](ParameterPrefixValueProof.lean)直接给出入口寄存器等式，不需要 EnabledMemoryLaws。
54. [OriginalPreWaitPhaseProof](OriginalPreWaitPhaseProof.lean)把参数恢复接到完整wait phase证明：原Pre的T≥2与16T≤2^31现在能推出实际加载T的范围，随后每轮成功wait选择floor(g/2)。这条参数到 wait-phase 的连接已不依赖 EnabledMemoryLaws；共享数据值等后续结论仍保留必要的内存条件。没有增加Pre字段、改变Consistent、预设Oracle值，或宣称完成Hopper矩阵Post/逐Pre非空洞性。详见[参数与完成scope复核](../../References/reviews/hopper-parameter-and-completion-scope.md)。

55. SharedWriteBase/Entry/LoopProof把已有写空间证明加强为“输出前缀只写shared”；[GlobalWriteSourceProof](GlobalWriteSourceProof.lean)据实际StoreTrace定位每一个global写，保留真实访问构造器、payload和源指令时钟。这些来源结论不依赖Pre或预设Oracle值。
56. [GlobalBufferLayoutProof](GlobalBufferLayoutProof.lean)只用原Pre的noWrap/disjoint证明每个缓冲区的逐byte物理layout；[OutputStoreLayoutProof](OutputStoreLayoutProof.lean)把128线程×4条实际输出store的每个byte定位至C。[InputReadonlyProof](InputReadonlyProof.lean)由固定参数得到真实 C 指针，无需启用内存公理，推出全部实际写入仅在C allocation2或shared allocation6，A/B及MapA/MapB均无写入且不被taint。
57. [TensorMapValueProof](TensorMapValueProof.lean)对实际descriptor-read事件恢复原始tensor map；[TmaMapSourceProof](TmaMapSourceProof.lean)将真实TmaTransfer的descriptor事件放回同一Complete图。[PrefillMapValueProof](PrefillMapValueProof.lean)连接原EntrySnapshot中四次预填充调用，推出它们实际查询的map依次为A、B、A、B。没有将正确descriptor或正确Oracle答案加入Pre。
58. [MapRegisterFrameProof](MapRegisterFrameProof.lean)证明两份map指针寄存器经过任意有限轮询、实际WGMMA计算、refill调度及回边保持不变；[RefillMapValueProof](RefillMapValueProof.lean)对实际迭代快照中的补充调用，在入口map寄存器已知时恢复A/B map。把入口不变式统一接到所有源循环迭代仍是后续义务，不能把局部refill引理写成全循环数值正确性。

59. [MapControlLogProof](MapControlLogProof.lean)在同一个实际CTA/WGMMA/refill联合日志中传播两份map寄存器不变式；[OriginalPreMapControlProof](OriginalPreMapControlProof.lean)用原Pre参数恢复提供初始不变式，得到全部实际源循环项的入口map寄存器。[AllSourceMapValueProof](AllSourceMapValueProof.lean)再连接每个实际循环项中启用的两次refill，恢复A/B map。这补上第58项在阶段723保留的全循环入口义务；map寄存器控制日志已不依赖 EnabledMemoryLaws；真实 descriptor 内容恢复仍显式依赖同图 EnabledMemoryLaws。这不意味着全局 noMixed 或矩阵 Post 已证明。

60. InputByteLayoutProof/InputReadValueProof/InputMatrixByteProof/InputElementValueProof把原Pre的物理矩阵布局、只读初始字节与真实global access连接起来。A按row-major、B按column-major定位元素；两byte payload恢复为论文精确实数模型中的f16 realBytes。所有数值恢复仍明确依赖同图EnabledMemoryLaws。
61. 公共[TmaElementReachabilityRules](../../Common/PTX/TmaElementReachabilityRules.lean)补上实际foldlM的正向元素可达性：每个合法元素都有真实element-step，它发出的事件保留在完整传输中。该需求来自当前kernel数据证明，没有加入异步协议、测试或排序边，也不把列表枚举解释成事件间因果顺序。
62. TmaElementValueBaseProof/TmaElementWriteValueProof/TmaTransferWriteValueProof重用原TmaDataRules的实际求值来源，先定位同一图中的真实global read，再将同一payload的矩阵字节传给真实shared write。结果包含实际access构造器、异步事件身份与每个byte的值，不预设正确Oracle答案。
63. TmaSourceCoordinateProof/TmaInitialDataProof/PrefillMatrixDataProof把坐标符号和目标地址接回原源码及完整EntrySnapshot：四次初始调用在stage0/1的真实swizzle地址写入A/B前两个tile。ATileWrites/BTileWrites只是实际事件的证明后条件，不是Pre、准入或Consistent约束。
64. RefillPointerDataProof/RefillMatrixDataProof/[AllSourceMatrixDataProof](AllSourceMatrixDataProof.lean)进一步连接实际计算后仍保存的两份buffer指针、refill寄存器10的坐标与原T界限。同一个CTA/WGMMA/refill联合日志中的每个启用项都写入slice=counter+2的原始矩阵字节，目标为源码指定的当前stage。该传输侧数据连接在显式同图内存公理下成立；消费者RF/读值、逐copy完成phase、安全reuse、全T累加、矩阵Post及逐Pre非空洞性仍未闭合。详见[TMA矩阵数据证明边界](../../References/reviews/hopper-tma-matrix-data.md)。

65. [TmaTransferCompletionProof](TmaTransferCompletionProof.lean)把真实TmaTransfer生成的data issue和implicit complete-tx同时定位到原候选图，证明同一identity、barrier地址、实际map字节数及原bulkCompleteTxOf；原BulkCompletionProtocol排除另一完成事件替代它。这里没有加入issue到控制事件的BC边。
66. [TmaCompletionAddressProof](TmaCompletionAddressProof.lean)验证initial/refill指令实际访问的物理屏障来自源码stage，A/B原map的完成字节数为2048/256。[SourceTmaCompletionProof](SourceTmaCompletionProof.lean)接到四次实际prefill和任意启用refill；寄存器13的屏障指针由真实stage/poll/WGMMA/dispatch过程保持，不由期望phase反推。
67. [AllSourceTmaCompletionProof](AllSourceTmaCompletionProof.lean)把矩阵写入和完成事件放在同一联合日志、同一实际IterationSnapshot和同一对refill调用中；解释器确定性用于核对两份证明选择的中间状态。保留原CTA/WGMMA/arrival三个投影，并可投影回既有SourceRefillMatrixData。
68. [TmaCompletionHistoryProof](TmaCompletionHistoryProof.lean)从原22项约束取得实际complete-tx在stageObject历史中的位置、活动计数状态、epoch=0、真实计数更新和唯一性。其primary保留为实际状态字段，**没有证明它等于floor(slice/2)**。SourceCopyCompletion/SourceRefillMatrixCompletion均只是证明后条件，不是新Pre或接受条件。详见[完成事件与phase的边界](../../References/reviews/hopper-completion-endpoint-and-phase.md)。

[Proof.lean](Proof.lean) 现在导入上述控制历史证明、既有条件点积/成功wait证明与Pre实例，作为当前部分证明的统一入口。它仍没有原矩阵Post或逐Pre非空洞性定理。

下一步连接consumer wait与实际tile、各轮TMA完成、共享数据来源和阶段复用的全局约束；固定参数绑定已完成，noMixed bootstrap 仍须独立解决。随后才能证明矩阵 Post、Observer 和共同 22 项约束的完整执行见证。不能用完整轨迹证明代替这些最终定理。

## 存在性与附加结论

已有独立 Pre 可满足实例；现已为每个原始 Pre 构造实际 Complete 且 FaultFree 的候选。尚未为同一个候选证明全部22项约束，因此联合非空洞性仍未完成，当前不计入已迁移 Kernel 数。

## 验证记录与边界

当前入口参数采用固定28字节镜像。四条实际 ld.param 的任意数据 Oracle 前缀/寄存器证明已通过；原 Pre 到 wait phase 的连接也已通过。9份既有 witness helpers 已移植到直接参数接口，并与全部当前模块、既有测试及穷尽公理审计一起通过。22项 Python→Lean 源码边界检查结果均已通过（21项相同输入复用、1项修复后重检）。通过范围与源码哈希以当前 validation.json 及检查记录为准；这不是原矩阵 Post 或逐 Pre 联合见证。

论文报告98条指令，本源码为68条独立重建，没有作者源码身份或逐条一致声明。完整 PTX/ISA 对应、CUDA tensor-map 二进制编码、IEEE舍入、UB-freedom、一般终止性和GPU硬件对应均未认证。

## 从原始 Pre 正向构造执行

WitnessInitialTmaProof、WitnessPrefillOracleProof、WitnessPrefillRunProof、WitnessPrefillConstructionProof 和 WitnessLoopEntryProof 构造原程序四次初始 TMA 及生产者/消费者各自的真实入口路径。载荷取自固定初始 global 字节；所有入口 ld.param 仍直接读取固定参数。构造在不假设 Complete 或 Consistent 的情况下到达 PC24，四个累加器为0。

WitnessWgmmaReadProof/WitnessWgmmaIssueProof 通过公共 descriptor、swizzle、共享访问和 WGMMA 求值器，构造每线程8个 A 输入、1个 B 输入和4个结果回答及其真实数据事件。WitnessComputeRunProof 正向执行8条阶段指令、2条成功轮询指令、5条 descriptor 指令、WGMMA、commit、wait-group 和 CTA barrier，共19条真实指令。WitnessFirstComputeProof 将它与原始 Pre 下的初始化连接；WitnessComputeFrameProof 证明累加器结果、后续 refill 所需寄存器和循环参数的保持。

WitnessRefillTransferProof 复用同一原始布局和公共求值器，构造合法原输入 slice 的 refill 调用，并连接 expect-tx、A、B 三条原指令。WitnessRefillIterationProof 已连接真实范围判断、生产者分支和原始 t+2 坐标；WitnessIterationProof 将其与计算和回边组合为完整实际迭代。

以上普通 Oracle 回答是存在性构造的选择，不是新增 Pre 或通用执行的限制。成功等待的阶段合法性、WGMMA 回答的矩阵方程，以及数据可见性均仍须由同一执行图上的完整22项约束证明。首次计算前缀本身不等于矩阵 Post。本轮没有修改原 PTX、Pre、Post、公共语义或既有测试。后续完整操作执行及其证明边界见下文。

## 任意 T 的完整实际执行

WitnessComputeTraceProof 从任意有限 WaitTrace 及真实操作数记录正向得到中间 runState，不依赖 Complete。WitnessLoopOracleProof/WitnessLoopProof 以实际剩余切片数递归，将每轮计算、可选 refill 与回边连接为原程序的完整 LoopTrace；该数严格等于 T-counter，T 没有固定或枚举。

WitnessLoopInitializationProof/WitnessSourceLoopProof 用原始 Pre 连接真实入口、固定参数、两个初始切片、零累加器与全部迭代，到达输出 PC54。WitnessOutputProof 验证真实输出地址、四次字节写入及 ret。WitnessExecutionProof 为每个原始 Pre 构造一个公共 ExecutionCandidate，并证明其 Complete 和 FaultFree。

这只是操作执行存在性。所选普通 Oracle 的矩阵结果仍需满足原 WGMMA 协议，读取仍需满足内存公理；同一个候选的 Consistent 尚未证明，故不能据此声称联合非空洞性或矩阵 Post。全局 noMixed 也不能通过预设正确描述符来循环证明。记录见 [完整操作执行检查](../../References/hopper-operational-execution-check.json)。

## 描述符与全局 noMixed 的循环依赖诊断

DescriptorBootstrap 系列在原 PTX、原 Pre/Post 和公共求值器均不变的情况下，构造 T=2 的诊断候选。初始内存中的描述符仍为原 f16 map；普通 descriptor Oracle 选择替代的合法 f32 map。这不是新的 Kernel 变体，也不是已满足 Consistent 的执行。

已通过检查的结论包括：四次真实 TMA、初始化、两轮计算、输出与 ret 均实际执行；生产者88步、其余线程79步退出。同一候选中真实存在 A1 的4字节异步写 `[4096,4100)` 和第一次 WGMMA 的2字节异步 B 读取 `[4098,4100)`，且二者在原 layout 下共享物理 allocation6 的 byte4098。两者覆盖范围不一致，也不构成 morally strong 访问对。

DescriptorBootstrapCauseProof / CauseReductionProof / BaseCauseProof 逐项保留并排查原因果规则：这对访问没有 observation-order 前缀；正向因果关系只可能来自真实 base 路径或 TMA 获取式完成等待到 WGMMA 的发布，反向只可能来自真实 base 路径。这里列出后续排查的必要路径；其中正向路径的进一步排除见下文。事件列表的索引只用于定位，未当作因果顺序。

**边界：** 尚未构造同时满足全部22项约束的匹配，也未证明实际数据竞争、Consistent 或 Observer 结果违反 Post。因此不能把这个诊断称为模型、Kernel、论文或硬件反例；Hopper 仍未完成迁移。此项工作用于排查阻碍全称证明的核心语义依赖，没有更改异步语义、添加测试或 Observer 证明。详细证据见 [描述符诊断检查记录](../../References/hopper-descriptor-bootstrap-check.json)。

### 将冲突连接到真实同步路径

DescriptorBootstrapSourceTransferProof / CompletionProof / OwnedWriteProof 保留同一 A1 求值快照、自己的 mbarrier issue、2240字节 implicit complete-tx 及真实4字节写事件。现有公共身份规则据此排除 descriptor 的 bulk-group wait 完成数据写入；没有新增或替换完成协议。

ReadLoopProof / ReadClockProof / ReadCompletionProof 保留消费者两轮真实计算。第一轮 WGMMA 指令时钟31、对应 group wait 时钟33、第二轮 stage1 acquiring wait 时钟49 均由实际 runState 得到。这些时钟用于同线程程序顺序，不是事件枚举索引。原 group-completion 规则将实际 B 读取连接到自己的 wait，再连接到后续真实 mbarrier wait。

EndOrderProof / ForwardBaseProof 进一步证明：若同一图满足原 CandidateConstraints，这条实际 TMA 写到第一轮 B 读取之间不存在正向 base 路径。具体原因是该写的 base 路径必须先经过同一 launch 的 kernelEnd；若 kernelEnd 再返回该读取，就会经过后续真实 mbarrier wait 构成 base 环，违反原 mbarrier 历史约束。这里没有增加全局无环公理，也没有删除边界后的路径。

**当前边界：** 正向字节因果关系已由下文 NoForwardCauseProof 排除；反向 base 路径现已由后续 NoReverseCauseProof 排除（条件为原协议字段）。上述证明以原22项约束为前提，没有构造满足全部约束的共同见证。因此仍不能宣称数据竞争、Consistent 反例或矩阵 Post 失败；Hopper 的迁移状态保持未完成。

### 排除完整正向字节因果关系

IncomingRules / ReverseIssueProof 从实际事件和原身份约束反推反向路径入口：任何进入 A1 数据写入的 primitive edge 都必须来自自己的 issue，完整反向 base 路径也必须先到达这个真实 issue。SourceTransferProof / CompletionProof 现保留 A1 的真实发出时钟17；旧存在性接口继续可用。ExecutionProof 保留原构造中每个线程的两轮计算和输出快照，没有新建 Oracle 或更换退出步数。

PrefixWaitProof / WaitListRules / ThreadWaitProof / GraphWaitProof 覆盖整个实际候选的 mbarrier waits：每个 wait 都是所属线程两轮计算中的一个真实成功轮询，时钟分别为 `prefillSteps+15` 和 `prefillSteps+40`。这不是只选出两个 wait 的存在性论证；参数、初始化、预填充、refill 和输出均不产生额外 wait，异步 complete-tx 另由原来源规则分类。AcquiringWaitProof 使用原身份唯一性、自己完成事件的唯一性及物理屏障历史，将 A1 的获取式完成等待绑定到真实 stage1 后续 wait。

CtaTraceProof / CtaOrderProof 复用实际 CTA 投影和原同源码序号的 barrierSW，证明第一轮读取及任何拥有该读取的 WGMMA 操作先于每个 stage1 wait。NoForwardCauseProof 据此排除原 bulkToWgmmaCause 的两条路径：直接等待到操作的路径，以及通过 proxy fence 到读取的路径，都会在同一个真实 wait 上形成 base 环，违反原 mbarrier 历史约束。结合已完成的正向 base 排除，实际访问对的**完整正向字节因果关系**现已排除。

**边界仍然明确：** 反向路径必须返回 A1 的真实 issue，其不可能性现已由后续 NoReverseCauseProof 证明（原协议字段下）。也尚未构造同时满足全部22项约束的共同见证，没有 Observer Post 失败或模型反例定理。以上结果均为原约束下的条件推导；Hopper 全称矩阵 Post 和联合非空洞性仍未完成。


### 反向路径：实际写语义与早期前缀

WeakWriteBase/Entry/Loop/OutputProof 从实际源程序执行推出：每个完整线程运行的所有写入都是 weak，包括 TMA 目的写和最终输出；WGMMA 输入不新增写。NoStrongWriteProof 将该性质提升到同一 Observer 图：Observer 只读、边界不访存，所以没有 strong write，普通和异步 release pattern 以及相应 acquire/release SW 均不成立。该性质不要求 Consistent、正确的描述符值或无竞争，也没有改写 mbarrier 自身的 release/acquire 语义。

Common 的 AsyncIssueIncomingRules 只提供与具体 Kernel 无关的入边反演。ReverseProgramProof 使用上述已证明的写语义：原约束下，反向路径若能到达 A1 写入，必须先到达同一复制的实际 issue，再经过生产者更早的真实程序指令和最后一条 PO 边进入 issue。复制的实际发出时钟17来自既有执行证据，不是新的 Pre。

InitialCtaIncomingProof 与 EarlyCtaProof 处理 CTA 分支：当前真实 T=2 执行的每个线程只有初始化、第一轮和第二轮三次完整 CTA 调用；进入早期返回的同步边必须来自初始化轮的到达。证明使用原 generation 匹配、pairedReturn 和 uniqueArrival，允许 generation 标签有空隙，没有从事件列表顺序推导同步。

EarlyControlBase/Entry/Loop/GraphProof 核对同一执行的早期边界19：初始 TMA issue 的时钟不超过18，首次冲突读取为31；所有 group wait 和实际 mbarrier phase SW 的目的事件均不在该早期部分。19只是证明中的分类界线，不限制执行调度，不新增模型约束。这些证明保留每个实际线程的两轮计算、所有既有 TMA 效果和输出。

**当前边界：** 完整反向排除已有原协议字段下的条件证明；仍需构造全部22项约束的共同见证，才能判断可接受执行上的竞争。Consistent 反例和 Hopper 矩阵 Post 定理仍未完成。九个已迁移 Kernel 的证明与依赖保持不变。


### 两方向排除与无循环的内存约束推导

EarlyOrderProof 保留 PO、API kernelStart、复制身份、复制读写及 WGMMA proxy fence 的全部原分支，证明每条边反向保持实际时钟19分类。NoOrdinaryFenceBase/Entry/Loop/Output/GraphProof 对任意完整源运行的所有事件来源证明普通内存 fence 缺席；由原 SCStructure 排除 SC 边，未假设 sc 为空，proxy fence 和 WGMMA fence 控制保留。EarlyClosureProof 将所有 primitive 分支合成为原嵌套 BC 的分类保持性。读取31不能经完整 BC 返回实际 issue17，NoReverseCauseProof 因而在原协议字段下将同一实际访问对的两个字节因果方向均排除。

为避免先假设内存公理、再用其构造自身字段，相关引理现只消费 [CausalityProtocolEvidence](../../Common/PTX/CausalityProtocolEvidence.lean) 中8项原协议：programPoints、asyncIdentities、scStructure、barriers、mbarriers、mbarrierSerialization、bulkCompletion 和 wgmma。该记录是证明中间证据，不含 memory 字段，不替代 Consistent 的22项检查；完整22项约束定义未改。原完整约束可以投影为它，因此既有组件证明继续复用。

`investigation_noMixed_failure_without_memory` 从实际候选和这8项协议推出全局 noMixed 不成立；所需读取及 group-wait 证据由实际执行快照构造，不作为额外假设。`investigation_memory_axioms_from_protocols` 据此构造原条件内存公理字段。这是无循环的条件推导，尚未构造该候选的共同8项协议见证或完整22项见证，因此没有 Consistent、Observer Post 失败、作者实现/论文/硬件反例或 Hopper 完整矩阵证明的声明。

## 同一见证的程序点、异步标识与 CTA 规则

本阶段先构造共同一致性见证的必要字段，再判断描述符诊断是否为可接受执行。所有 PTX、原 Pre/Post、执行语义和原 22 项接受约束均保持不变。

证明先沿真实执行轨迹维护两项源码不变量：程序点没有重复且属于发射线程；异步效果能找到实际 issue，同一异步标识不能对应不同 issue。[SourceProgramIdentityEntryProof](SourceProgramIdentityEntryProof.lean)、[SourceProgramIdentityLoopProof](SourceProgramIdentityLoopProof.lean) 和 [SourceProgramIdentityOutputProof](SourceProgramIdentityOutputProof.lean) 建立程序点不变量；[SourceIdentityEntryProof](SourceIdentityEntryProof.lean)、[SourceIdentityLoopProof](SourceIdentityLoopProof.lean) 和 [SourceIdentityOutputProof](SourceIdentityOutputProof.lean) 将它与异步来源不变量一起沿实际执行保持。这些结论适用于任意已完成的本 Kernel 执行，包括普通 Oracle 的任意合法回答、任意有限等待重试和实际 refill，无需假设 Pre 或 Consistent。全线程聚合利用逻辑线程标识的单射性，不把事件列表顺序加入内存因果关系。

[DescriptorBootstrapWitness](DescriptorBootstrapWitness.lean) 为已有 T=2 诊断候选显式选择同一组 rf/co/sc 与匹配；定义本身不宣称满足协议。TMA 数据和 complete-tx 保留 agent0，描述符读取保留独立 agent1；WGMMA 输入仍不自动获得 issue 到输入的因果边。

[DescriptorBootstrapWitnessCtaBaseProof](DescriptorBootstrapWitnessCtaBaseProof.lean) 将三次真实 CTA 调用映射到所选代次。[DescriptorBootstrapWitnessCtaProof](DescriptorBootstrapWitnessCtaProof.lean) 验证全部六项原规则：资源范围、自身 arrival、唯一 arrival、代次顺序、全 CTA 就绪，以及同次 arrival/return 配对。返回点的 slot=1、phase=1 来自真实解释器，不由归一化投影假定。

[DescriptorBootstrapWitnessIdentityProof](DescriptorBootstrapWitnessIdentityProof.lean) 的 diagnosticWitness_four_protocol_fields 在**同一个见证**上组合程序点唯一性、AsyncIdentityRules、SCStructure 和 FullCTABarrierRules；还证明所有实际 CTA arrival/return 都使用完整 CTA 形式。

**该阶段的边界：** 上述四项本身不能替代完整八项协议或 Consistent。随后已按下节构造实际 mbarrier 历史并验证完整对象协议；其中完整 base causality 兼容随后已验证；bulk completion、WGMMA 和原 22 项中的其他剩余字段仍未完成。Hopper 全称矩阵 Post、逐原 Pre 的联合非空洞性和模型/论文/硬件反例均未得到证明。检查范围与源码哈希见 [共同见证检查记录](../../References/hopper-core-witness-check.json)。

## 实际 mbarrier 历史与完整对象协议

[DescriptorBootstrapMBarrierProtocolProof](DescriptorBootstrapMBarrierProtocolProof.lean) 的 investigation_mbarrier_protocol 已在已有原 Pre 的 T=2 诊断候选上验证完整 MBarrierProtocol。diagnosticHistoryWitness 将该具体历史放入此前同一组关系与 CTA 匹配；investigation_five_protocol_fields 联合验证程序点、异步标识、SC、CTA 和 mbarrier 五项原协议。

这里先证明整个执行实际发出了什么，再构造对象历史：

1. [PrefillTraceProof](DescriptorBootstrapPrefillTraceProof.lean) 和 [OwnedCompletionsProof](DescriptorBootstrapOwnedCompletionsProof.lean) 保留同一源程序的四次真实传输及各自 issue/complete-tx；实际 issue 时钟为 14、15、17、18，描述符查询为 0、561、578、579。
2. [MBarrierTraceProof](DescriptorBootstrapMBarrierTraceProof.lean) 与 [MBarrierGraphProof](DescriptorBootstrapMBarrierGraphProof.lean) 给出全部线程到最终 observed graph 的完整记录清单，并证明无重复。初始化、arrive、全部异步 complete-tx、两轮真实等待、输出与 ret 均被覆盖，没有挑选部分完成事件。
3. [MBarrierSiteProof](DescriptorBootstrapMBarrierSiteProof.lean) 把全部记录双向对应到两个对象各自的 132 个源程序位置。[Matching](DescriptorBootstrapMBarrierMatching.lean) 选择实际事件编号及生命周期状态；这个定义本身不宣称协议成立。
4. [HistoryProof](DescriptorBootstrapMBarrierHistoryProof.lean) 证明历史覆盖、合法记录和真实状态转移；[ProgramOrderProof](DescriptorBootstrapMBarrierProgramOrderProof.lean) 证明原程序顺序得到保留；最后组装八项原对象协议字段，包括 token 来源与复用条件。

每个对象的历史如下。两个物理对象仍为 allocation6 的 offset4608 和 offset4616。

| 历史位置 | 原始操作 | 操作后状态 |
| --- | --- | --- |
| 0 | initialize.v0，count=1 | primary=0，pending=1，tx=0 |
| 1 | arrive1 与 expect-tx2304 的同一次更新 | primary=0，pending=0，tx=2304 |
| 2 | 该对象 A 传输的真实 complete-tx2240 | primary=0，pending=0，tx=64 |
| 3 | 该对象 B 传输的真实 complete-tx64 | primary=1，pending=1，tx=0 |
| 4–131 | 全部 128 个线程的成功 primary parity0 等待 | 状态不变，实际观察已完成的 phase0 |

这只是两个不透明原子 mbarrier 对象的序列化。普通内存没有改为顺序执行；等待线程的编号枚举没有加入内存因果边。完整 base causality 与历史的兼容性是独立字段，现已按下述流程证明。

**仍未闭环：** bulk completion、完整 WGMMA 协议以及其他原接受字段，故仍没有共同八项协议、全部 22 项约束或 Consistent 的结论。Hopper 全称矩阵 Post、逐原 Pre 联合非空洞性和模型/论文/硬件反例均未证明；已迁移的九个 Kernel 及实际三阶段 MoE 组合保持不变。详见 [mbarrier 见证检查记录](../../References/hopper-mbarrier-witness-check.json)。

## 同一历史与完整原始因果闭包兼容

[DescriptorBootstrapMBarrierSerializationProof](DescriptorBootstrapMBarrierSerializationProof.lean) 的 investigation_mbarrier_serialization 证明同一具体历史满足原 mbarrierCausalityCompatible，传入的关系是完整 wgmmaAwareBaseCausality。investigation_six_protocol_fields 将其与此前五项组合；仍不是 Consistent。

证明分三步：

1. [CausalityRank](DescriptorBootstrapCausalityRank.lean) 定义仅用于这个执行证明的三元组度量：归一化源码计数、事件来源类别、程序阶段。归一化把同次 CTA 的生产者和消费者调用对齐；异步效果仍取其真实 issue 来源。该度量没有进入解释器、接受条件或因果关系定义。
2. [RankProgramProof](DescriptorBootstrapRankProgramProof.lean)、[RankMBarrierProof](DescriptorBootstrapRankMBarrierProof.lean)、[RankCtaProof](DescriptorBootstrapRankCtaProof.lean)、[RankGroupProof](DescriptorBootstrapRankGroupProof.lean) 与 [RankCompletionProof](DescriptorBootstrapRankCompletionProof.lean) 检查每类原始边。普通 release/acquire 的不可能性来自真实弱写源码性质，普通 copy-family 的不可能性来自 [SourceAsyncMetadataGraphProof](SourceAsyncMetadataGraphProof.lean)。API 边的计数边界来自这个实际执行的步数与通用有限前缀计数引理，不是对模型增设总步数限制，也没有新增 Observer 值或存在性证明。
3. [RankCausalityProof](DescriptorBootstrapRankCausalityProof.lean) 将每条原始边的严格增大传递到完整闭包。两个事件在同一对象历史中时，严格度量必然意味着历史位置严格递增，因此满足原兼容性字段。

bulk completion、完整 WGMMA、其他接受字段和 Hopper 端到端证明仍待完成。详见 [完整因果兼容检查记录](../../References/hopper-mbarrier-serialization-check.json)。

## 同一见证的完整 bulk completion 协议

[DescriptorBootstrapBulkCompletionProtocolProof](DescriptorBootstrapBulkCompletionProtocolProof.lean) 已验证原 BulkCompletionProtocol 的全部三项字段，并由 investigation_seven_protocol_fields 与此前六项共同组合。这里没有新建异步测试程序、结果 Oracle 或执行见证。

1. present：[BulkIssueTraceProof](DescriptorBootstrapBulkIssueTraceProof.lean) 与 [BulkIssueGraphProof](DescriptorBootstrapBulkIssueGraphProof.lean) 覆盖整个实际执行的所有 mbarrier-owned issue。生产者恰好发出已有四次传输，消费者没有此类 issue；WGMMA 使用自己的 group completion 域，两轮实际 refill 均未启用。此前每次传输的实际完成事件据此覆盖每一个 issue。
2. unique：[BulkCompletionSiteProof](DescriptorBootstrapBulkCompletionSiteProof.lean) 将整个图的异步 mbarrier 记录对应到四次真实完成。相同 issue 的实际标识确定同一传输，再由完整记录清单的事件唯一性确定同一事件编号。
3. provenance：任何实际异步 complete-tx 都是这四个真实事件之一，能够追溯到其自己的实际 issue；未加入 issue 到隐式控制的因果边。

八项原始因果证据仍缺完整 WGMMA 协议；其他原接受字段也未全部构造。因此七项本身不推出 Consistent、有效反例或矩阵 Post。详见 [共同七项证据检查记录](../../References/hopper-bulk-completion-witness-check.json)。

## 同一见证的实际 WGMMA 参与者与输入绑定

[DescriptorBootstrapWgmmaGroupRulesProof](DescriptorBootstrapWgmmaGroupRulesProof.lean) 的 investigation_same_witness_wgmma_groups 验证原 WgmmaGroupRules 的全部字段。该结论使用此前同一 diagnosticHistoryWitness 的图和 WGMMA 匹配，没有重新选择执行、关系或数值结果。

1. [WgmmaTraceProof](DescriptorBootstrapWgmmaTraceProof.lean) 给出每个实际线程的两次完整调用清单；[PointProof](DescriptorBootstrapWgmmaPointProof.lean) 将实际程序点与原代次函数连接，并证明代次唯一性和顺序。生产者计数为40/65，消费者为31/56，原匹配的50分界不变。
2. [LayoutProof](DescriptorBootstrapWgmmaLayoutProof.lean) 从真实执行记录推导源码要求的PC、格式、描述符和控制标志；[GroupProof](DescriptorBootstrapWgmmaGroupProof.lean) 为每次操作选取全部128个真实参与者。这里不要求不同线程的输入值、累加器或结果相等。
3. [SourceDataProof](DescriptorBootstrapWgmmaSourceDataProof.lean) 把任一图中操作追溯到成功解释器步骤及其真实完整事件前缀；[IssueBindingProof](DescriptorBootstrapWgmmaIssueBindingProof.lean) 连接实际 async issue；[InputBindingProof](DescriptorBootstrapWgmmaInputBindingProof.lean) 连接每个A/B输入的真实地址、字节大小和载荷。
4. 通用实际读取引理放在 Common/PTX；源码布局和计数留在本Kernel内。[WgmmaActualReadAddressProof](WgmmaActualReadAddressProof.lean) 保留源码的32位shared地址规则，仅用实际布局边界证明其操作数地址不被截断。没有假定读取正确矩阵、也没有改成直接读取描述符。

WGMMA 完整协议还要求 collectiveControls 和受实际同步条件保护的 result 两项。本阶段没有证明这两项，因此仍只有此前七项完整因果证据，不能据此宣称八项齐备、Consistent、有效反例或 Hopper 矩阵 Post。详见 [WGMMA组与输入检查记录](../../References/hopper-wgmma-group-witness-check.json)。

## 原始八项协议与当前 guard 问题

[DescriptorBootstrapOriginalProtocolsProof](DescriptorBootstrapOriginalProtocolsProof.lean) 的 investigation_original_causality_protocols 已构造**原始 CausalityProtocolEvidence 的八项字段**，使用此前同一 diagnosticHistoryWitness。程序、参数读取、Pre/Post、原内存公理与最终22项 CandidateConstraints 的定义均未修改。

[WgmmaControlTraceProof](DescriptorBootstrapWgmmaControlTraceProof.lean) 覆盖每个线程的五次实际 collective control：初始化 fence、第一轮 commit/wait、第二轮 commit/wait。[ControlPointProof](DescriptorBootstrapWgmmaControlPointProof.lean) 连接原代次函数并证明唯一性与程序顺序；[ControlProtocolProof](DescriptorBootstrapWgmmaControlProtocolProof.lean) 为每次调用构造128个实际参与者，验证完整原控制协议。这些 phase0/slot0 控制记录与 phase1/slot1 的 asyncCommit/asyncWait 通知区分清楚。

结果规则的证明必须避免循环：旧因果路径辅助引理要求整个 WgmmaProtocol，实际只使用 GroupRules。新增 [CausalityOrderingEvidence](../../Common/PTX/CausalityOrderingEvidence.lean) 只包含七项原始因果协议与原 WgmmaGroupRules，不包含内存公理、数值结果规则或新的执行接受条件。17处排序证明接口相应推广，原协议与完整约束可通过已验证投影继续复用；原八项记录及最终22项接受条件保持不变。相关依赖和整库公理检查已重新通过。

现在可以先独立建立排序证据，再证明实际 noMixed guard 不成立，最后验证原本受该 guard 保护的 WGMMA 结果命题及 MemoryAxioms。**这不是矩阵正确性：** guard 为 false 时，条件命题不能提供所需结果等式或启用内存规律。静态 launch admission 由 [AdmissionProof](AdmissionProof.lean) 从实际源码、固定几何与地址窗口推导，不向 Pre 增加条件。

仍需同一图上的 hardwarePlacement、ownership、asyncSlots、proxyFenceForms、copyMBarrierCompletion、shuffles、mma、ldMatrix 八项接受字段。因此当前没有完整 Consistent 或有效模型反例，更没有证明该重构等同作者原实现、PTX硬件行为，或完成 Hopper 矩阵 Post。下一步先完成这些实际源码义务，再据完整接受结果审查建模与论文的对应关系。详见 [原始协议与 guard 检查记录](../../References/hopper-original-protocol-witness-check.json)。

## 当前结论：同一诊断执行的完整接受已验证

上述阶段说明记录了证明逐步接入的范围；本节给出当前结论。此前同一原 Pre 的 T=2 执行、同一 `diagnosticHistoryWitness` 现已通过**原始22项 CandidateConstraints、静态准入及统一 Consistent ∧ Complete**。原解释器、PTX、Pre/Post 和所有接受条件定义均未修改；没有新增预期读值、正确 Oracle、noMixed 或 UBFree 假设。

1. [SourceEventFrameBaseProof](SourceEventFrameBaseProof.lean) 及 Entry/Loop/Output/Graph 证明覆盖完整实际事件图的内存 issuer、proxy fence 形式及实际未使用指令。原硬件位置读取、shuffle、MMA、ldmatrix 协议在证明事件缺席后解除；WGMMA 并未排除。此处只检查已有观察事件的元数据，没有新增观察值或存在性证明。
2. [DescriptorBootstrapCopyMBarrierProtocolProof](DescriptorBootstrapCopyMBarrierProtocolProof.lean) 验证原七项 copy-mbarrier 协议。实际 source issue 不属于 copyMBarrier；整个 mbarrier 事件清单排除异步 arrive 和内部 expectArrival，没有遗漏 provenance 字段。
3. [SourceSlotIdentityEntryProof](SourceSlotIdentityEntryProof.lean) 及 Loop/Output/Graph 维护所有真实异步事件标识唯一。通用 TMA 证明保留数据读 slot=2i+1、写 slot=2i+2、完成 slot=2N+1；描述符读取为独立 agent1/slot0。WGMMA 共享 A 读取使用0–7，B使用8+i；不同实际动态指令和不同逻辑线程分离其标识。投影列表仅用于证明没有重复，不生成内存因果边。
4. [DescriptorBootstrapAcceptanceProof](DescriptorBootstrapAcceptanceProof.lean) 的 `investigation_original_candidate_constraints` 组装同一见证的原22项；`investigation_actual_consistent_complete` 给出统一接受及完成结论。此前独立证明的实际全局 noMixed guard 失败仍成立，因此原条件内存公理和结果命题虽然满足，却不能启用内存规律或推出矩阵等式。

这解决了“是否只是漏查了其他协议”这一义务，尚未解决 Hopper 数值证明。当前不能宣称作者实现、论文或硬件有错，也未构造矩阵 Post 失败的完整结论。接下来优先审查重建源码（68条）与论文应用（98条）的差异、普通描述符读取和全局混合尺寸 guard，以及论文 UB 条件的适用位置；不通过加强 Pre、固定描述符读值或增加模型约束绕过问题。九个已迁移 Kernel 和实际三阶段 MoE 组合保持不变。详见 [完整接受检查记录](../../References/hopper-full-acceptance-witness-check.json)。

## 当前阻碍：原 Pre 下已构造当前模型的 Post 反例

[DescriptorBootstrapPostObstructionProof](DescriptorBootstrapPostObstructionProof.lean) 的 `original_pre_current_model_counterexample` 现在同时给出原 Pre、同一候选的完整 Consistent、Complete 和原 Post 失败。输入 A/B 全为1，T=2、K=32，故原矩阵积 C[0,0]=32；`diagnosticZeroObserved` 使用此前同一真实操作执行和全零观察载荷，其第一个 C 字节已经违反原 Post。没有更改执行 Oracle、源码或规约。

[ObservationDomainProof](ObservationDomainProof.lean) 为这次核心语义核查补足完整合法观察域：覆盖 A/B/C 与两个 map 对象的所有已分配 global 字节，逐项验证 global、resolved、unique、covers。该域的构造不假设观察值正确，也不留下观察域存在性前提；这是为了使已保留诊断成为完整模型反例，没有新增异步执行类型或无关 Observer 测试。

`original_pre_universal_post_is_false` 进一步否定当前模型与当前原规约对应的全称定理。因此后续不能继续将其当成单纯缺少辅助引理的目标。需要有原始资料依据的语义或源码对应修正；不能通过正确 Oracle、noMixed/UBFree Pre、直接读取普通描述符或虚构 WGMMA issue→数据边排除它。

范围仍明确限于**本仓库当前重建模型**。作者原始 Lean/完整 Hopper PTX 尚未取得；论文98条与本例68条的对应未确认，论文§3.3模型定理与§5.3外部ISA-UB假设也须区分。该证明不能直接称为论文、作者实现或硬件错误。详见 [原 Post 障碍检查记录](../../References/hopper-current-model-post-obstruction-check.json)。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
