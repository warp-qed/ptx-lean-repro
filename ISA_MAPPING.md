# PTX ISA 范围与实现对应

规范基准固定为 [PTX ISA 9.4 / CUDA 13.4.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)，来源哈希见 [sources.lock.json](References/sources.lock.json)。本页列出当前明确表示或拒绝的形式；不是“整个 ISA 已完成”的清单。通过 Lean 检查与证明模型包含真实 PTX 行为分别记录。

论文§5.1的目标是81个固定限定符形式，作者未公开逐项清单；本页不以构造器数量冒充一一覆盖。tcgen05与cluster级分布式共享内存等属于论文列出的未来扩展。

所有指令最终使用 [Unified](Common/PTX/Unified.lean) 的同一解释器；[Admission](Common/PTX/Admission.lean) 检查完整程序，包括不可达指令。组件存在、通过统一准入、满足全部协议、完成 Kernel 证书是四个不同阶段。实际检查日期见 validation.json。

## 数据与执行

| 固定规范位置 | 当前形式与实现 | 代表检查 | 已知差异或未完成项 |
| --- | --- | --- | --- |
| §8.2、§8.3，字节与状态空间 | [Address](Common/PTX/Address.lean)、[Addressing](Common/PTX/Addressing.lean)、[Memory](Common/PTX/Memory.lean)：虚实地址、generic 窗口、空间所有者、对齐/范围/分配检查 | [OrdinarySpaces](Tests/MemoryModel/OrdinarySpaces.lean) | 普通访存/atom/cvta地址声明类型已检查；全架构地址转换/窗口及完整module/ABI验证未完成；通用cvta的global/const/local/sharedCTA/generic双向形式及参数逆转换已连接；cluster转换仍拒绝；固定shared/local/global/const声明及已支持的模块初始化现有独立接口，完整模块/ABI对应未完成。 |
| §9.7.10.8、§9.7.10.11，普通 ld/st | 标量整数/raw 1/2/4/8B 与 f32/f64；[Memory](Common/PTX/Memory.lean)、[Frontend/Memory](Frontend/Memory.lean) | [Memory frontend](Tests/Frontend/Memory.lean)、[MemoryDataRules](Common/PTX/MemoryDataRules.lean) | 普通 v2/v4 与受限 v8 已接入；较宽PTX 寄存器扩展/截断、sink、b128 及其他 packed 分解仍未完成；volatile、acquire/release、只读空间等由实际形式检查限制。 |
| §9.7 标量、谓词与控制流 | [Arithmetic](Common/PTX/Arithmetic.lean)、[Instruction](Common/PTX/Instruction.lean)、[Machine](Common/PTX/Machine.lean)、[Frontend/Scalar](Frontend/Scalar.lean)、[Frontend/Predicate](Frontend/Predicate.lean) | [Scalar](Tests/Frontend/Scalar.lean)、[RealPredicate](Tests/Execution/RealPredicate.lean) | 当前准入主要为16/32/64位整数及列明的精确实数形式；声明类型按Table26检查，整数neg/abs/not入口已连接；声明类型按Table26检查，整数neg/abs/not入口已连接；声明类型按Table26检查，整数neg/abs/not入口已连接；未知格式/FTZ/饱和等不会静默剥离。不是全部算术指令支持声明。 |
| §9.7.10.24，cvt | [IntegerConversion](Common/PTX/IntegerConversion.lean)、[Frontend/IntegerConversion](Frontend/IntegerConversion.lean)：16/32/64位整型扩展/截断 | [IntegerConversion](Tests/Execution/IntegerConversion.lean) | f16/f32/f64标量浮点格式转换已接入RealConversion；整数/浮点互转、积分舍入、饱和与其余未表示形式仍拒绝；真实数值舍入未建立。 |
| §9.7.15.5，atom | [Atomic](Common/PTX/Atomic.lean)、[AtomicDataRules](Common/PTX/AtomicDataRules.lean)：标量整型操作、实际 RMW 读写 | [RMWCommunication](Tests/MemoryModel/RMWCommunication.lean)、[SimpleMegakernel](Kernels/SimpleMegakernel/README.md) | 浮点/packed/vector 原子与完整 red 不在当前准入范围；合法类型/操作组合仍须通过形式检查。 |
| §8.2.4–§8.2.5，vector/packed 访问 | [VectorMemory](Common/PTX/VectorMemory.lean)、[VectorMemoryRules](Common/PTX/VectorMemoryRules.lean)：整条向量对齐/范围检查、逐标量事件、显式分量排列；统一源码/准入/step/寄存器足迹/clock 接入 | [Vector frontend](Tests/Frontend/VectorMemory.lean)、[Vector execution](Tests/Execution/VectorMemory.lean) | 当前接入非sink、互异目的寄存器的v2/v4、32位v8；整数/raw分量支持16/32/64位较宽声明寄存器；32B 形式限定 global 和 PTX8.8/sm100。整数/raw较宽声明寄存器接入RegisterMemory；sink、b128及其他packed操作仍缺失。 |

| §9.7.3，实数一元运算 | [RealFunctions](Common/PTX/RealFunctions.lean)、[Frontend/Real](Frontend/Real.lean)、[Admission](Common/PTX/Admission.lean)：neg/abs、合法 rcp/sqrt/rsqrt/ex2/lg2 形式 | [RealUnary](Tests/Frontend/RealUnary.lean) | 复用既有精确实数求值并保留舍入/approx；FTZ、饱和和其他组合拒绝。IEEE 特殊值与数值误差不在本证据范围。 |

详见[本轮连接及证据边界](References/reviews/ordinary-vector-and-real-unary.md)。

## 同步、异步与矩阵

| 固定规范位置 | 当前形式与实现 | 代表检查 | 已知差异或未完成项 |
| --- | --- | --- | --- |
| §9.7.15.1，bar/barrier | full-CTA sync；[Barrier](Common/PTX/Barrier.lean)、[BarrierDataRules](Common/PTX/BarrierDataRules.lean)、[Frontend/Barrier](Frontend/CTABarrier.lean) | [BarrierInvocation](Tests/MemoryModel/BarrierInvocation.lean)、[CTABarrier](Tests/Execution/CTABarrier.lean) | named count、arrive/reduction 不通过当前统一准入；cluster barrier 没有伪装成 CTA barrier。 |
| §9.7.10.6，shfl.sync | up/down/bfly/idx；[Shuffle](Common/PTX/Shuffle.lean)、[Frontend/Shuffle](Frontend/Shuffle.lean) | [Shuffle frontend](Tests/Frontend/Shuffle.lean) | 保留成员掩码、clamp、可选谓词输出；旧 shfl 及未知修饰符拒绝。shuffle 不提供内存 sw。 |
| §9.7.15.4，fence / proxy / alias | acq_rel/sc 与双向 async/alias；[ProxyFenceMachine](Common/PTX/ProxyFenceMachine.lean)、[ProxyOrdering](Common/PTX/ProxyOrdering.lean)、[Frontend/Fence](Frontend/Fence.lean) | [Fence execution](Tests/Execution/Fence.lean)、[ProxyCTA](Tests/MemoryModel/ProxyCTA.lean)、[DirectionalProxy](Tests/MemoryModel/DirectionalProxy.lean) | 已表示的 generic→tensormap release/acquire 接到源码与统一准入；acquire 保留实际 generic-global128B范围，实际记录经 ProxyFenceUnifiedFrameRules 绑定。sync/op_restrict、fabric、单方向普通 fence 等仍拒绝；设备端 descriptor 编辑及跨launch更新仍未完整接入。 |
| §9.7.10.28.3.1，cp.async | ca 4/8/16B、cg 16B、full/partial/ignore 源；[AsyncCopy](Common/PTX/AsyncCopy.lean)、[CpAsyncDataRules](Common/PTX/CpAsyncDataRules.lean) | [CpAsyncData](Tests/Execution/CpAsyncData.lean)、[CpAsyncWeak](Tests/Execution/CpAsyncWeak.lean)、[OrdinaryCopyIntegration](Tests/Admission/OrdinaryCopyIntegration.lean) | 保留弱数据访问、padding 和 issuer 外异步身份；访问粒度对应未认证。copy 的 .read wait 不能冒充 full wait。 |
| §9.7.10.28.4.1，线性 cp.async.bulk | 四条线性路线与合法 weak/relaxed 组合；[BulkCopy](Common/PTX/BulkCopy.lean)、[BulkCompletion](Common/PTX/BulkCompletion.lean)、[BulkUnifiedFrameRules](Common/PTX/BulkUnifiedFrameRules.lean) | [BulkGroup](Tests/Execution/BulkGroup.lean)、[BulkReadReuse](Tests/Execution/BulkReadReuse.lean)、[BulkIntegration](Tests/Admission/BulkIntegration.lean) | tensor/multicast/OOB/mask/report 变体不通过此构造降级；16B chunk 与弱访问细分仍待规范复核。旧 raw fixture 的 placeholder RF/CO 不算全约束见证。 |
| §9.7.10.28.1、异步 group/wait 子节 | [AsyncGroups](Common/PTX/AsyncGroups.lean)、[CopyOrdering](Common/PTX/CopyOrdering.lean)、[BulkCompletion](Common/PTX/BulkCompletion.lean)：动态 commit/rank、pending、full/read 区别 | [AsyncCopy](Tests/MemoryModel/AsyncCopy.lean)、[TensorMapCompletion](Tests/MemoryModel/TensorMapCompletion.lean) | 完成必须由实际 issue/group/机制得出；read wait 不完成纯 destination write。全范围架构/语义对应未认证。 |
| §9.7.15.16，mbarrier；cp.async.mbarrier.arrive | [MBarrierMachine](Common/PTX/MBarrierMachine.lean)、[MBarrierLife](Common/PTX/MBarrierLife.lean)、[MBarrierProtocol](Common/PTX/MBarrierProtocol.lean)、[CopyMBarrierProtocol](Common/PTX/CopyMBarrierProtocol.lean) | [MBarrierForms](Tests/MemoryModel/MBarrierForms.lean)、[CpAsyncMBarrier](Tests/Execution/CpAsyncMBarrier.lean) | 明确形式、生命周期、token/parity、计数及完成身份；完整 v1 report-on 指令和目标版本校验缺失。已有计数代数不代表所有指令已实现。 |
| §9.7.10.28.5.3，cp.async.bulk.tensor | incoming 非交错 tiled 2D、cta_group1、零填充；[TensorMap](Common/PTX/TensorMap.lean)、[Tma2D](Common/PTX/Tma2D.lean)、[TmaCompletion](Common/PTX/TmaCompletion.lean) | [Tma2D](Tests/MemoryModel/Tma2D.lean)、[TmaIntegration](Tests/Admission/TmaIntegration.lean) | 抽象 tensor-map 物理编码未证明；其他维数/交错、multicast、设备端 replace、转换模式未完整接入。 |
| §9.7.16.5.8、§9.7.16.5.14，mma | dense m16n8k16 half/BF16→f32；[MmaMachine](Common/PTX/MmaMachine.lean)、[MmaFragments](Common/PTX/MmaFragments.lean)、[MmaProtocol](Common/PTX/MmaProtocol.lean) | [Matrix admission](Tests/Admission/Matrix.lean)、[Ampere](Kernels/AmpereTiledMatmul/README.md) 的完整原规约证明 | 只覆盖所表示的 shape/dtype；Ampere 原矩阵 Post、逐 Pre 联合见证与 Pre 实例已闭环，完整 ISA 对应仍未认证。 |
| §9.7.16.5.15，ldmatrix | m8n8.b16 x1/x2/x4 与转置；[LdMatrixMachine](Common/PTX/LdMatrixMachine.lean)、[LdMatrixProtocol](Common/PTX/LdMatrixProtocol.lean) | [LdMatrixUnusedRow](Tests/Execution/LdMatrixUnusedRow.lean)、[Matrix frontend](Tests/Frontend/Matrix.lean) | 区分供地址线程，实际分量顺序与参与者匹配保留；其他新 shape/type 没有静默转换。 |
| §9.7.17.5–§9.7.17.7，WGMMA 与控制 | dense m64nNk16 half/BF16→f32、寄存器/共享A、共享B；[WgmmaMachine](Common/PTX/WgmmaMachine.lean)、[WgmmaRegisters](Common/PTX/WgmmaRegisters.lean)、[WgmmaProtocol](Common/PTX/WgmmaProtocol.lean) | [Wgmma admission](Tests/Admission/Wgmma.lean)、[WgmmaRegisters](Tests/MemoryModel/WgmmaRegisters.lean)、[HopperMatmulParam](Kernels/HopperMatmulParam/README.md) 的全称正确性和逐Pre联合见证 | 描述符字段单位、swizzle/fragment 与计算有定义及局部证明；非零 base、全部 ISA 形式的对应仍待复核。HopperMatmulParam原矩阵Post、逐Pre联合见证和Pre实例已检查；完整ISA对应仍待复核。 |

## 内存关系与边界

§8.5–§8.10 对应 Scope、Ordering、ByteGraph、Communication、MemoryAxioms、ProxyOrdering、CopyAwareCausality 与 WgmmaOrdering。relation 合法性、实际事件源、所有协议在同一 CandidateConstraints 中组装；混合尺寸竞争仍全局禁用相应内存公理。存在真实 race 才触发限制，单纯重叠不是 race。

§8.9.4 的 API 同步对应 Completion、Observation 与 Sequential；实际 MoE 三阶段以 observe 交接 global 字节。tensormap 的跨 launch 例外不能当作普通 API acquire 消除。

论文明确省略 NTA / Fence-SC 公理，不因此省略 sc 同步关系。ISA 中而当前未实现的指令/协议、完整 target/module/ABI 校验及参数解释缺口另外记录；编译通过不认证这些差异。作者源码身份、UB-freedom 与硬件/编译器假设见 [TRUSTED_COMPUTING_BASE.md](TRUSTED_COMPUTING_BASE.md)。

本轮较宽声明寄存器传输、整条entry的访存/标量/地址/atomic声明类型检查及整数一元入口见[实现复核](References/reviews/declared-register-memory-and-source-types.md)。

通用cvta及顺序参数global别名优先级修复见[实现复核](References/reviews/address-conversion-and-sequential-parameters.md)和[逐源码检查记录](References/address-conversion-and-sequential-parameters-check.json)。固定入口描述符现有全称顺序协议证明；可变global描述符跨launch缓存历史仍未补齐。

本轮标量f16/f32/f64格式转换、矩阵声明类型与alternate-format声明边界见[实现复核](References/reviews/real-conversion-and-matrix-source-types.md)。仍采用论文的精确实数抽象，完整覆盖与语义对应未认证。

固定入口tensor-map顺序支持条件和实际Hopper来源证明见[协议复核](References/reviews/sequential-entry-tensormap-protocol.md)；同步/协议源码声明类型见[类型复核](References/reviews/protocol-source-register-types.md)。完整论文模型及作者源码身份仍未认证。

.ptr入口属性已连接实际host参数slot读取、地址空间/owner及对齐检查，见[启动指针ABI复核](References/reviews/runtime-pointer-abi.md)。这不构成完整物理ABI/硬件认证。

普通generic虚拟别名的alias-fence路径与原因果公理的陈旧读取拒绝见[因果复核](References/reviews/generic-alias-causality.md)。此项修正computed cause，保留原22项约束字段与全部异步规则路径；不能声称整个一致性谓词含义未变。

存储声明、完整范围与所有者检查、显式模块装载初始化及真实PTX文本链路见[实现复核](References/reviews/source-storage-and-module-initialization.md)和[针对性整合记录](References/source-storage-targeted-integration-check.json)。本批10个Kernel原Pre下的完整证书与实际MoE组合已重验，未重跑未改动的完整异步测试集合；全项目审计历史记录保留为2144，不标成本批重新执行。SC生成边与普通base关系的表示证明见[复核](References/reviews/fence-sc-generator-order.md)。完整论文/ISA/原生ABI及作者源码身份仍未认证。
