# PTX ISA 范围与实现对应

规范基准固定为 [PTX ISA 9.4 / CUDA 13.4.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)，来源哈希见 [sources.lock.json](../References/sources.lock.json)。本页列出当前明确表示或拒绝的形式；不是“整个 ISA 已完成”的清单。通过 Lean 检查与证明模型包含真实 PTX 行为分别记录。

普通向量的未指定分量顺序与线程内 po 的对应见 [VECTOR_ORDERING](VECTOR_ORDERING.md)：任意时间先后枚举可由 rank 表示，实际 load/store 的分量 po 恰为所选 rank 次序。顺序回答可独立替换，普通数据答案及固定参数输入保持；不声称任意换序保留 Consistent。

普通 ld/st 同时接入规范示例的状态空间在前拼写及已有语义限定符在前拼写；任意环境/操作数下的完整解码结果相同，全部属性和非法形式检查保持，见 [MEMORY_SOURCE_FORMS](MEMORY_SOURCE_FORMS.md)。这只补源码形式，不提高指令执行或完整 ISA 认证等级。

Bit-sized mov 对宽度匹配的符号浮点值保留格式和值；浮点类型的 mov 及普通 scalar/vector store 原样传递匹配宽度的位模式。实际寄存器复制、32位 shuffle 对应、源码运行和向量对齐/顺序边界见 [MACHINE_MOVES](MACHINE_MOVES.md)。RegisterMemory 的等宽浮点辅助分支保持相同传值检查，浮点 wrapper 仍未开放准入；非零位模式的数值解释和一般 raw/float 内存视图尚未完整接入。

论文§5.1的目标是81个固定限定符形式，作者未公开逐项清单；本页不以构造器数量冒充一一覆盖。tcgen05与cluster级分布式共享内存等属于论文列出的未来扩展。

所有指令最终使用 [Unified](../Common/PTX/Execution/Unified.lean) 的同一解释器；[Admission](../Common/PTX/Syntax/Admission.lean) 检查完整程序，包括不可达指令。组件存在、通过统一准入、满足全部协议、完成 Kernel 证书是四个不同阶段。实际检查日期见 validation.json。

## 数据与执行

| 固定规范位置 | 当前形式与实现 | 代表检查 | 已知差异或未完成项 |
| --- | --- | --- | --- |
| §8.2、§8.3，字节与状态空间 | [Address](../Common/PTX/Base/Address.lean)、[Addressing](../Common/PTX/Semantics/Addressing.lean)、[Memory](../Common/PTX/Semantics/Memory.lean)：虚实地址、generic 窗口、空间所有者、对齐/范围/分配检查 | [OrdinarySpaces](../Tests/MemoryModel/OrdinarySpaces.lean) | 普通访存/atom/cvta地址声明类型已检查；全架构地址转换/窗口及完整module/ABI验证未完成；通用cvta的global/const/local/sharedCTA/generic双向形式及参数逆转换已连接；cluster转换仍拒绝；固定shared/local/global/const声明及已支持的模块初始化现有独立接口，完整模块/ABI对应未完成。 |
| §9.7.10.8、§9.7.10.11，普通 ld/st | 标量整数/raw 1/2/4/8B 与 f32/f64；[Memory](../Common/PTX/Semantics/Memory.lean)、[Frontend/Memory](../Frontend/Memory.lean) | [Memory frontend](../Tests/Frontend/Memory.lean)、[MemoryDataRules](../Common/Proof/Execution/Memory/MemoryDataRules.lean) | 普通 v2/v4 与受限 v8 已接入；整数/raw 较宽声明寄存器已连接；sink、b128 及其他 packed 分解仍未完成；volatile、acquire/release、只读空间等由实际形式检查限制。 |
| §9.7 标量、谓词与控制流 | [Arithmetic](../Common/PTX/Semantics/Arithmetic.lean)、[Instruction](../Common/PTX/Syntax/Instruction.lean)、[Machine](../Common/PTX/Execution/Machine.lean)、[Frontend/Scalar](../Frontend/Scalar.lean)、[Frontend/Predicate](../Frontend/Predicate.lean) | [Scalar](../Tests/Frontend/Scalar.lean)、[RealPredicate](../Tests/Execution/RealPredicate.lean) | 当前准入主要为16/32/64位整数及列明的精确实数形式；声明类型按Table26检查，整数neg/abs/not入口已连接；未知格式/FTZ/饱和等不会静默剥离。不是全部算术指令支持声明。 |
| §9.7.10.24，cvt | [IntegerConversion](../Common/PTX/Semantics/IntegerConversion.lean)、[Frontend/IntegerConversion](../Frontend/IntegerConversion.lean)：16/32/64位整型扩展/截断 | [IntegerConversion](../Tests/Execution/IntegerConversion.lean) | f16/f32/f64标量浮点格式转换已接入RealConversion；整数/浮点互转、积分舍入、饱和与其余未表示形式仍拒绝；真实数值舍入未建立。 |
| §9.7.15.5，atom | [Atomic](../Common/PTX/Semantics/Atomic.lean)、[AtomicDataRules](../Common/Proof/Execution/State/AtomicDataRules.lean)：标量整型操作、实际 RMW 读写 | [RMWCommunication](../Tests/MemoryModel/RMWCommunication.lean)、[SimpleMegakernel](../Kernels/SimpleMegakernel/README.md) | 浮点/packed/vector 原子与完整 red 不在当前准入范围；合法类型/操作组合仍须通过形式检查。 |
| §8.2.4–§8.2.5，vector/packed 访问 | [VectorMemory](../Common/PTX/Semantics/VectorMemory.lean)、[VectorMemoryRules](../Common/Proof/Execution/Memory/VectorMemoryRules.lean)：整条向量对齐/范围检查、逐标量事件、显式分量排列；统一源码/准入/step/寄存器足迹/clock 接入 | [Vector frontend](../Tests/Frontend/VectorMemory.lean)、[Vector execution](../Tests/Execution/VectorMemory.lean) | 当前接入非sink、互异目的寄存器的v2/v4、32位v8；整数/raw分量支持16/32/64位较宽声明寄存器；32B 形式限定 global 和 PTX8.8/sm100。整数/raw较宽声明寄存器接入RegisterMemory；sink、b128及其他packed操作仍缺失。 |

| §9.7.3，实数一元运算 | [RealFunctions](../Common/PTX/Base/RealFunctions.lean)、[Frontend/Real](../Frontend/Real.lean)、[Admission](../Common/PTX/Syntax/Admission.lean)：neg/abs、合法 rcp/sqrt/rsqrt/ex2/lg2 形式 | [RealUnary](../Tests/Frontend/RealUnary.lean) | 复用既有精确实数求值并保留舍入/approx；FTZ、饱和和其他组合拒绝。IEEE 特殊值与数值误差不在本证据范围。 |


## 机器相关 16 位整数

§9.6.1 的窄计算/保留 32 位精度策略已接入公共 MachineProfile、寄存器 backing、标量求值及类型化访存写回。显式 cvt 是截断边界；声明乘积截取位置和移位计数保留。实际 run 回归及精确边界见 [INTEGER16](INTEGER16.md)。这不认证所有逐指令机器策略、编译器映射或完整 16 位 ISA 覆盖。

## 同步、异步与矩阵

| 固定规范位置 | 当前形式与实现 | 代表检查 | 已知差异或未完成项 |
| --- | --- | --- | --- |
| §9.7.15.1，bar/barrier | 无计数及显式计数 CTA sync；[Barrier](../Common/PTX/MemoryModel/Protocols/Barrier.lean)、[BarrierDataRules](../Common/Proof/Execution/Collectives/BarrierDataRules.lean)、[Frontend/Barrier](../Frontend/CTABarrier.lean) | [BarrierInvocation](../Tests/MemoryModel/BarrierInvocation.lean)、[CTABarrier](../Tests/Execution/CTABarrier.lean) | 显式计数的参与列表就绪已接入；arrive/reduction 与 cluster barrier 仍拒绝。源码拼写/计数/资源版本和目标门限见 [CTA barrier](CTA_BARRIERS.md)，完整 warp/退出计数和收敛对应待核对。 |
| §9.7.10.6，shfl.sync | up/down/bfly/idx；[Shuffle](../Common/PTX/Semantics/Shuffle.lean)、[Frontend/Shuffle](../Frontend/Shuffle.lean) | [Shuffle frontend](../Tests/Frontend/Shuffle.lean) | 保留成员掩码、clamp、可选谓词输出；旧 shfl 及未知修饰符拒绝。shuffle 不提供内存 sw。 |
| §9.7.15.4，fence / proxy / alias | acquire/release/acq_rel/sc 与双向 async/alias；[ProxyFenceMachine](../Common/PTX/Semantics/ProxyFenceMachine.lean)、[ProxyOrdering](../Common/PTX/MemoryModel/Relations/ProxyOrdering.lean)、[Frontend/Fence](../Frontend/Fence.lean) | [Fence execution](../Tests/Execution/Fence.lean)、[ProxyCTA](../Tests/MemoryModel/ProxyCTA.lean)、[DirectionalProxy](../Tests/MemoryModel/DirectionalProxy.lean) | 已表示的 generic→tensormap release/acquire 接到源码与统一准入；acquire 保留实际 generic-global128B范围，实际记录经 ProxyFenceUnifiedFrameRules 绑定。普通 acquire/release 要求PTX8.6/sm_90，其余条件见[普通 fence](ORDINARY_FENCES.md)；sync/op_restrict、fabric 等仍拒绝；设备端 descriptor 编辑及跨launch更新仍未完整接入。 |
| §9.7.10.28.3.1，cp.async | ca 4/8/16B、cg 16B、full/partial/ignore 源；[AsyncCopy](../Common/PTX/Semantics/AsyncCopy.lean)、[CpAsyncDataRules](../Common/Proof/Execution/Collectives/CpAsyncDataRules.lean) | [CpAsyncData](../Tests/Execution/CpAsyncData.lean)、[CpAsyncWeak](../Tests/Execution/CpAsyncWeak.lean)、[OrdinaryCopyIntegration](../Tests/Admission/OrdinaryCopyIntegration.lean) | 保留弱数据访问、padding 和 issuer 外异步身份；访问粒度对应未认证。copy 的 .read wait 不能冒充 full wait。 |
| §9.7.10.28.4.1，线性 cp.async.bulk | 四条线性路线与合法 weak/relaxed 组合；[BulkCopy](../Common/PTX/Semantics/BulkCopy.lean)、[BulkCompletion](../Common/PTX/MemoryModel/Protocols/BulkCompletion.lean)、[BulkUnifiedFrameRules](../Common/Proof/Execution/Collectives/BulkUnifiedFrameRules.lean) | [BulkGroup](../Tests/Execution/BulkGroup.lean)、[BulkReadReuse](../Tests/Execution/BulkReadReuse.lean)、[BulkIntegration](../Tests/Admission/BulkIntegration.lean) | tensor/multicast/OOB/mask/report 变体不通过此构造降级；16B chunk 与弱访问细分仍待规范复核。组件 fixture 的占位 RF/CO 不算全约束见证。 |
| §9.7.10.28.1、异步 group/wait 子节 | [AsyncGroups](../Common/PTX/MemoryModel/Protocols/AsyncGroups.lean)、[CopyOrdering](../Common/PTX/MemoryModel/Protocols/CopyOrdering.lean)、[BulkCompletion](../Common/PTX/MemoryModel/Protocols/BulkCompletion.lean)：动态 commit/rank、pending、full/read 区别 | [AsyncCopy](../Tests/MemoryModel/AsyncCopy.lean)、[TensorMapCompletion](../Tests/MemoryModel/TensorMapCompletion.lean) | 完成必须由实际 issue/group/机制得出；read wait 不完成纯 destination write。全范围架构/语义对应未认证。 |
| §9.7.15.16，mbarrier；cp.async.mbarrier.arrive | [MBarrierMachine](../Common/PTX/Semantics/MBarrierMachine.lean)、[MBarrierLife](../Common/PTX/MemoryModel/Protocols/MBarrierLife.lean)、[MBarrierProtocol](../Common/PTX/MemoryModel/Protocols/MBarrierProtocol.lean)、[CopyMBarrierProtocol](../Common/PTX/MemoryModel/Protocols/CopyMBarrierProtocol.lean) | [MBarrierForms](../Tests/MemoryModel/MBarrierForms.lean)、[CpAsyncMBarrier](../Tests/Execution/CpAsyncMBarrier.lean) | 已表示生命周期、token/parity、计数及完成身份；[ModuleFeatures](../Frontend/ModuleFeatures.lean) 分项检查已接入形式的版本/目标，包括 try_wait、transaction、parity 和显式 semantics/scope。完整 v1/report-on 等其余形式仍未接入。已有计数代数和形式检查不代表全部协议或 ISA 语义已认证。 |
| §9.7.10.28.5.3，cp.async.bulk.tensor | incoming 非交错 tiled 2D、cta_group1、零填充；[TensorMap](../Common/PTX/Base/Layouts/TensorMap.lean)、[Tma2D](../Common/PTX/Semantics/Tma2D.lean)、[TmaCompletion](../Common/PTX/MemoryModel/Protocols/TmaCompletion.lean) | [Tma2D](../Tests/MemoryModel/Tma2D.lean)、[TmaIntegration](../Tests/Admission/TmaIntegration.lean) | 抽象 tensor-map 物理编码未证明；其他维数/交错、multicast、设备端 replace、转换模式未完整接入。 |
| §9.7.16.5.8、§9.7.16.5.14，mma | dense m16n8k16 half/BF16→f32；[MmaMachine](../Common/PTX/Semantics/MmaMachine.lean)、[MmaFragments](../Common/PTX/Base/Layouts/MmaFragments.lean)、[MmaProtocol](../Common/PTX/MemoryModel/Protocols/MmaProtocol.lean) | [Matrix admission](../Tests/Admission/Matrix.lean)、[Ampere](../Kernels/AmpereTiledMatmul/README.md) 的完整原规约证明 | 只覆盖所表示的 shape/dtype；Ampere 原矩阵 Post、逐 Pre 联合见证与 Pre 实例已闭环，完整 ISA 对应仍未认证。 |
| §9.7.16.5.15，ldmatrix | m8n8.b16 x1/x2/x4 与转置；[LdMatrixMachine](../Common/PTX/Semantics/LdMatrixMachine.lean)、[LdMatrixProtocol](../Common/PTX/MemoryModel/Protocols/LdMatrixProtocol.lean) | [LdMatrixUnusedRow](../Tests/Execution/LdMatrixUnusedRow.lean)、[Matrix frontend](../Tests/Frontend/Matrix.lean) | 区分供地址线程，实际分量顺序与参与者匹配保留；其他新 shape/type 没有静默转换。 |
| §9.7.17.5–§9.7.17.7，WGMMA 与控制 | dense m64nNk16 half/BF16→f32、寄存器/共享A、共享B；[WgmmaMachine](../Common/PTX/Semantics/WgmmaMachine.lean)、[WgmmaRegisters](../Common/PTX/MemoryModel/Protocols/WgmmaRegisters.lean)、[WgmmaProtocol](../Common/PTX/MemoryModel/Protocols/WgmmaProtocol.lean) | [Wgmma admission](../Tests/Admission/Wgmma.lean)、[WgmmaRegisters](../Tests/MemoryModel/WgmmaRegisters.lean)、[HopperMatmulParam](../Kernels/HopperMatmulParam/README.md) 的全称正确性和逐Pre联合见证 | 描述符字段单位、swizzle/fragment 与计算有定义及局部证明；非零 base、全部 ISA 形式的对应仍待复核。HopperMatmulParam原矩阵Post、逐Pre联合见证和Pre实例已检查；完整ISA对应仍待复核。 |

## 内存关系与边界

§8.5–§8.10 对应 Scope、Ordering、ByteGraph、Communication、MemoryAxioms、ProxyOrdering、CopyAwareCausality 与 WgmmaOrdering。relation 合法性、实际事件源、所有协议在同一 CandidateConstraints 中组装；混合尺寸竞争仍全局禁用相应内存公理。存在真实 race 才触发限制，单纯重叠不是 race。

§8.9.4 的 API 同步对应 Completion、Observation 与 Sequential；实际 MoE 三阶段以 observe 交接 global 字节。tensormap 的跨 launch 例外不能当作普通 API acquire 消除。

论文明确省略 NTA / Fence-SC 公理，不因此省略 sc 同步关系。ISA 中而当前未实现的指令/协议、完整 target/module/ABI 校验及参数解释缺口另外记录；编译通过不认证这些差异。作者源码身份、UB-freedom 与硬件/编译器假设见 [TRUSTED_COMPUTING_BASE.md](TRUSTED_COMPUTING_BASE.md)。

源码启动入口调用 [ConstantPointers](../Frontend/ConstantPointers.lean)，依据固定 PTX9.4 §5.1.6.1：显式 .ptr.const 参数与创建 generic 常量指针的 cvta.const 组合被拒绝。检查整条程序，包括带谓词的指令；常量参数本身、其他指针空间和反向 cvta.to.const 不因此一概拒绝。该检查只覆盖显式源码组合，未认证任意 generic 输入指针、constant bank 编码或原生 ABI。

[实际 PTX fixture](../Tests/Frontend/fixtures/ConstantPointers.ptx)与[启动拒绝证明](../Tests/Frontend/ConstantPointers.lean)连接真实源码及任意启动输入；检查结果见 validation.json。

SC 顺序的严格偏序规范与生成见证闭包有[双向对应证明](../Common/Proof/Correspondence/FenceSCSpecification.lean)，其端点约束仅要求真实 SC fence；morally strong 条件用于必须比较的配对。不同 CTA 的非 morally strong 配对可以另有 SC 顺序，见 [SCWitnessRange](../Tests/MemoryModel/SCWitnessRange.lean)。这不增加论文明确省略的 Fence-SC 公理。


ldmatrix 的 sm_75 地址要求（固定 PTX9.4 §9.7.16.5.15）已通过 Module.sourceTargetProgram 绑定到真实解释器，而不是从 half 格式、结果或启动 Pre 猜测。sm_75 的非供应 lane 也须持有本 CTA 已分配 shared 地址；sm_80+ 的非供应 lane 不因此被额外限制。完整数据读取、供应者映射与 16-byte 行对齐仍保留；这不认证尚未支持的矩阵形状或全部目标机器细节。


[双向 proxy 路径表示](../Common/Proof/Correspondence/BidirectionalProxySpecification.lean)与固定 NVlabs/mixedproxy 的九类路径组合建立结构对应，并接到当前集成 base。该数学等价性使用当前 fence/CTA/字节 guard，不能替代这些 guard 与 PTX9.4 的逐项核对，也不覆盖方向性及隐式完成分支。


模块 .target 名称按固定 ISA9.4 §11.1.2 的 sm_* 列表检查；compute_* 编译选项名称不自动作为 PTX 指令别名接受。[ModuleAdmission](../Tests/Frontend/ModuleAdmission.lean)检查这类名称在目标解码及模块 header 中被明确拒绝。


[AsyncFenceGuardSpecification](../Common/Proof/Correspondence/AsyncFenceGuardSpecification.lean)从实际 asyncProxyFence 构造推导源端/目的端 bridge 的双向对应：端点 proxy 必须为 async，真实 GPU participant 与 fence 同 CTA，端点实际虚拟地址须覆盖该物理字节并属于限定状态空间，同时保留相应 base 前后顺序。状态空间条件直接按 all/global/shared::cta/shared::cluster 给出，不把 coversAddress 本身当作规范。eval_async_fence_context_guards 将这些对应绑定到任意成功 evalProxyFence 在任意事件上下文中实际追加的 fence；异步事件保留 issuer，不被改成程序顺序事件。状态空间与双向方向对应固定 PTX9.4 §9.7.15.4，CTA guard 的结构参考固定 mixedproxy；该结论不认证方向性 tensormap fence、隐式完成、完整硬件行为包含关系。没有修改运行语义或增加同步。

[VectorComponentProvenance](../Common/Proof/Execution/Memory/VectorComponentProvenance.lean)从任意成功 evalVectorLoad/evalVectorStore 推导实际追加事件：每个分量恰有一个 scalar 事件，phase 来自实际读取的 EventOrder 排列，每个地址由 raw + bytes × i 单独解析，足迹宽度等于声明分量字节数且至多 8 字节。该证明不以 Consistent、Kernel Pre 或预期输出为假设；整条向量对齐/范围验证不生成额外的整向量内存事件。它核对固定 PTX9.4 §8.2.4 的已支持普通向量分解，不宣称补齐 b128、其他 packed、bulk/TMA 或全部访存形式。


[ReadValueSpecification](../Common/Proof/Correspondence/ReadValueSpecification.lean)把论文 §3 的“未 taint 读取逐字节具有唯一 rf 来源且得到其值”写成联立规范。read_source_value_iff_specification 证明它与当前 ReadSourceLaw ∧ ValueAgreement 对同一图、同一 rf 的双向等价；CandidateConstraints.paper_read_value 和 Consistent.paper_read_value 保留同一候选见证和实际计算的集成 cause，并保留全执行 noMixedSizeRace 前提。该结论核对读值条款的表达及接入，不单独认证 taint、cause 或整套内存模型与硬件的对应。

[Applicability](../Tests/MemoryModel/Applicability.lean)使用两个部分重叠写入和一个不相交读取，检查同一关系级图的两个边界：无因果顺序时存在混合大小竞争，整组 MemoryAxioms 的保护条件关闭，即使不相交读取未 taint 也不再保证有 rf；给部分重叠操作因果顺序后，部分重叠本身不构成竞争，缺失读取来源仍被拒绝。测试显式提供 cause，只认证 ByteGraph/MemoryAxioms 适用条件，不是完整 Consistent/Complete 或硬件见证。

固定 PTX9.4 §8.7.2 还单独规定：对作用域相互覆盖的重叠原子 RMW，即使存在混合大小竞争，也保证两次 RMW 整体先后执行。当前默认内存层按论文 §3 将所列内存保证统一置于 noMixedSizeRace 之下，没有单独建立这一无条件混合大小原子串行化约束。因此此处只声称复现论文的全局保护策略，不声称覆盖 PTX9.4 在混合大小原子竞争下的全部额外保证；不能通过把该更强约束静默加入默认模型来宣称模型与论文完全相同。

[冲突表示对应](CONFLICT_CORRESPONDENCE.md)证明实际物理字节 conflict 与虚拟重叠加写入条件的双向等价，一般关系图的证明显式要求被比较操作合法且字节已映射；[GraphMemoryEventInvariantRules](../Common/Proof/Execution/Memory/GraphMemoryEventInvariantRules.lean)已从全部当前 Opcode 的真实执行检查推导这些前提，并贯穿任意 run、线程拼接和既有观察事件，因此实际完整图的冲突等价无须外加这些假设。无映射关系级边界仍说明一般图不能省略该条件。该结论不认证字节 cause、race、taint 或完整语义，不修改公共运行定义及原 Kernel 规约。

[Proxy fence 局部对应](PROXY_FENCE_CORRESPONDENCE.md)区分双向路径、实际 async guard 和实际方向性 tensormap fence guard。TensormapFenceGuardSpecification 从两条成功公共 evalProxyFence 推出真实范围及事件位置，并证明双方作用域、generic→tensormap 方向与128字节 global 范围的双向对应。通信链、alias 路径、隐式完成及完整 ISA 对应仍未认证，运行语义保持不变。

[RaceSpecification](../Common/Proof/Correspondence/RaceSpecification.lean)仅比较实际字节 race/taint 与显式 ByteUnionCause 操作投影，证明形状/映射前提下的单向包含及需要额外 transfer 条件的 race 等价；[RaceProjection](../Tests/MemoryModel/RaceProjection.lean)说明无条件等价失败。该关系级边界显式提供 cause，不是硬件或完整候选反例，单向包含也不认证整组 coherence/memory 约束。[ProxyFenceSeparationRules](../Common/Proof/Relations/ProxyFenceSeparationRules.lean)另从真实成功 fence step 排除普通 release/acquire SW 锚点，保留代理专属通信及其他同步。

[Native 参数入口](NATIVE_PARAMETERS.md)将实际 host 字节 buffer 经过既有源码 ABI 检查，转换为原不可变参数映像，并复用同一个 decodeSourceLaunch/step。TwoThreadAdd 的新 native 入口与原启动相同，保留原 Pre 下三项证书；其 kernel.ptx 在已有 CUDA13.2 ptxas/sm_80 下的独立 ELF 参数记录与0/8/16、每项8字节布局一致。该证据不认证所有驱动/编译器、完整原生内存映像或任意浮点/tensor-map 位编码；浮点运行算术仍遵循论文实数抽象。

[实际 atomic/bulk 事件对应](CONFLICT_CORRESPONDENCE.md)从真实成功解释器调用推出操作合法与所有访问字节已映射；atomic 读写完整区间一致，bulk 分量还保留自然对齐16字节及真实 issue/completion 控制分离。固定 PTX9.4 对 relaxed.b128 明确规定16字节元素原子宽度，不能盲目按普通64位标量拆分。weak bulk 的当前分组不因此获得原子性或完整分解认证；全部当前事件来源的合法性/映射已由公共运行不变量连接完整实际图；race/coherence 联合对应仍未完成。没有更改解释器、22项约束、原 Kernel 规约或异步协议，也没有新增异步测试程序、观察语义或存在性见证。


[Observation 与实际 cause 端点](CONFLICT_CORRESPONDENCE.md)的公共证明保留 Observation 链的完整访问区间、proxy 和实际地址映射；最终 ConsistencyWitness.cause 的每条字节边两端均有实际访问与 payload，覆盖所有当前 proxy/完成分支及 Observation 前缀。不要求新增输入/Oracle/Consistent/Complete 假设，不改变解释器、22项约束或异步完成语义。该结论不把 causality 或 morally strong 当成传递关系，也不认证全局 uniform-cause、ranged proxy 的完整对应或整组 coherence/memory 行为包含。


[Native raw 结构体浮点入口](NATIVE_PARAMETERS.md)扩展同一个 native 参数接口：源 .b8 数组内可按调用方显式 ABI 字段类型/偏移，从实际 buffer 解码有限浮点，保留其余原始字节；范围、标量/指针覆盖和补丁重叠均检查。规范化后复用既有固定参数读取器和源启动 sound 证明，不增加 Oracle 或一致性谓词。设备输入字节现可经原 layout 初始化所给物理区域，其余初值保持 base；TwoThreadAdd 已从实际 host 参数与任意32位设备输入推导原 Pre 并复用原正确性/非空洞性。字段说明与真实 host ABI 的外部对应、generic 指针/驱动分配映射、其他 Kernel 的完整原生入口、任意混合位视图和 tensor-map 编码/跨启动历史仍未认证。

[普通访存 race/taint 对应](CONFLICT_CORRESPONDENCE.md)已从实际集成 cause 推导无 proxyFence/mbarrier/asyncWait 图中 generic 端点的统一大小 race 与两类 taint 双向等价，并在任意完成的 TwoThreadAdd 图中消解上述事件范围条件。全局 mixed-size guard、范围受限 proxy 及整组 coherence 对应仍未认证；没有新增 Pre 或一致性约束。

[完整 generic→tensormap cause 分类](PROXY_FENCE_CORRESPONDENCE.md)已从全部当前 Opcode/任意有限 run 的真实 fence 元数据来源，证明最终因果边必须使用原方向性发布路径及实际覆盖目的字节的128字节 acquire；API/普通同步或其他完成分支不能绕过该范围。独立发布通信/别名对应、其他 proxy 形式及整组 memory/coherence 对应仍未认证。

[统一大小因果与联合约束比较](CONFLICT_CORRESPONDENCE.md)现保留全部当前 proxy/异步完成协议，证明非 tensormap 完全重叠端点的逐字节转移，全部真实 Opcode/run 的写入宽度与只读128B tensor-map 分类已推导通用 UniformConflictsAvoidTensorMap；任意实际图的统一大小 race、两类 taint 与三项联合比较不再需要外部形状条件，仍保留原 noMixedSizeRace guard，并连接同一 CandidateConstraints/Consistent 见证。非统一大小 guard、独立完整 ISA 因果及整组内存对应仍未认证；没有新增 Pre 或运行约束。

[操作因果表达](OPERATION_CAUSALITY.md)以实际虚拟地址、别名及全部现有显式/隐式协议路线定义不调用字节 cause 的操作关系，并与当前完整因果投影双向对应。任意实际图的统一大小 race、两类 taint 及原 mixed-size 保护下的三项联合约束比较已连接同一 Consistent 见证。基本协议的独立 ISA 对应及 mixed-size 保护的逆向仍未认证，没有替换运行模型或添加 Pre。

[保留字节覆盖的整组内存表达](ADDRESS_INDEXED_MEMORY.md)已将当前 cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段与虚拟地址/协议路径双向对应，并连接同一 CandidateConstraints/Consistent 见证。这里保留指定字节的范围信息；任意字节操作投影的保护逆向仍未认证。五个不依赖 cause 的字段原样复用，基本协议/字段与完整ISA的独立对应仍需审核；没有修改运行约束或 Pre。

[ISA 内存条款核对](ISA_MEMORY_AXIOMS.md)已把PTX9.4 §8.10.3的单拷贝/RMW禁止通信形式及§8.10.5的显式重叠切片循环形式，与原三项字段双向对应，并连接同一 CandidateConstraints/Consistent 见证及原 noMixedSizeRace 保护。端点类型与合法性来自既有约束/实际执行；基础 moral-strength、rf/co 和 communication 编码沿用原语，仍须分别完成其独立审核。

[SimpleMegakernel 原生输入桥](NATIVE_PARAMETERS.md#simplemegakernel-接入) 同时连接实际24字节 host 参数和四字节设备 counter 初值，推导原 Pre，并复用同一源启动、全称正确性、同候选逐 Pre 联合非空洞性及独立 Pre 可满足性。其余设备初值保留任意 base；此项不提供该 Kernel 的独立 ELF 布局或驱动来源认证。


显式计数 CTA sync 的 [namedCountReady](../Common/PTX/MemoryModel/Protocols/Barrier.lean) 现将同代有效计数一致、全部实际 arrival 归属同一参与集合，以及返回者所在 warp 的启动线程到达/退出义务一起检查；省略计数按 CTA 线程数解释。[BarrierNamedCohort](../Tests/MemoryModel/BarrierNamedCohort.lean) 检查三个固定代际的协议图拒绝条件，[BarrierExitCount](../Tests/MemoryModel/BarrierExitCount.lean) 继续接受退出豁免正例。当前原 Kernel 和 MoE 证书已在该公共协议下重验；这不认证部分末尾 warp 的计数、完整代际复用、aligned 收敛或全部 ISA 行为。论文全 CTA 的原 ready、22项字段、原 Pre/Post 和全部异步语义保持。

条件选择 selp 使用与 mov 相同的 requireMoveType 复制检查，原机器写回策略与普通数据 Oracle 保持。实际源码同时覆盖谓词及其否定；源码、量化范围和边界见 [TypedSelection](../Tests/Execution/TypedSelection/README.md) 与 [MACHINE_MOVES](MACHINE_MOVES.md)。当前 Kernel 整合状态以 validation.json 为准，完整模型及数值位解释仍未认证。

同宽符号浮点 raw 访存现接入公共编码、普通加载/存储、声明宽度适配及固定参数解码，见 [RawFloatMemory](../Tests/Execution/RawFloatMemory/README.md)。规范对应固定 ISA §9.4 表26的 bit-size 同宽类型规则；原始字保持符号格式及完整字节。仅 raw 普通读取扩展为复制兼容性；数值/原子读取、22项约束和异步协议不变。任意非零位模式的数值解释、较宽符号值截断及完整硬件对应仍未完成，当前 Kernel 整合状态见 validation.json。

[Shuffle源lane及谓词](SHUFFLE_SELECTION.md)已对四种模式、任意32位控制字和所有lane证明与固定PTX伪代码的对应，包括显式范围检查不排除规范允许选择；实际evalShuffle谓词写入/query及同一CandidateConstraints见证中的值规则均已连接。保留成员/warp/generation条件，不增加内存SW、不固定任意Oracle答案；匹配协议和架构收敛的完整对应仍未认证，当前源码检查范围见validation.json。

[矩阵片段与实际来源](MATRIX_FRAGMENTS.md)已核对当前ldmatrix x1/x2/x4及两种transpose的每元素唯一接收lane/half、真实行地址供应者和成功evalLdMatrix读地址；MMA的A/B/C分段坐标已同原代数坐标比较并连接原乘加表达及真实匹配协议。复用既有覆盖/逆映射和执行证明，未改运行语义、访问分解、22项约束或原Kernel规约；完整dtype/粒度/收敛及硬件对应仍未认证，当前源码检查范围见validation.json。

[访问粒度](ACCESS_GRANULARITY.md)登记了已验证的关系级边界：相同字节载荷的弱访问合并，仍可能改变全局mixed-size保护与MemoryAxioms接受性。该例不构造完整PTX执行或否定原Kernel证书。规范明确区分weak bulk与relaxed.b128元素原子性；cp.async/weak bulk/TMA/矩阵的完整分解对应仍待逐指令核对，未据此修改运行语义或弱化已有协议。
