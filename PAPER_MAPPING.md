> 本轮10个独立Kernel变体及实际MoE顺序组合已有统一模型证书；HopperMatmulParam完成原Pre下全称Post、逐Pre联合非空洞性和Pre可满足性。完整论文/ISA语义审核及作者源码对应仍未完成。

# 论文与当前实现的对应

基准为[论文 v1](https://arxiv.org/html/2611.04447v1)。版本与来源哈希见 [sources.lock.json](References/sources.lock.json)。这里记录实现位置及剩余义务；Lean 构建通过与论文语义对应是两个不同结论。当前检查结果以 [validation.json](validation.json) 为准，完整复现仍未完成。

## 统一证明主线

| 论文位置 / 义务 | 实际实现 | 当前覆盖与限制 |
| --- | --- | --- |
| §3.2 浮点建模 | [Value](Common/PTX/Value.lean)、[Arithmetic](Common/PTX/Arithmetic.lean)、[RealFunctions](Common/PTX/RealFunctions.lean)、[Codec](Common/PTX/Codec.lean) | 使用带格式的精确实数及符号字节片段；不能推导 IEEE 舍入、NaN、溢出或量化误差结论。 |
| §3.3 启动 K=(P,G,I) | [Launch](Common/PTX/Launch.lean)、[Execution](Common/PTX/Execution.lean) | 显式启动几何、地址布局与初始字节图。launch参数作为MemoryEnvironment.entryParameters中的固定字节映像；ld.param直接解码该输入并保留读取事件；固定入口及实际generic/global参数别名证书已检查。 |
| §3.3 Oracle、状态、step、有限执行 | [Machine](Common/PTX/Machine.lean)、[Unified](Common/PTX/Unified.lean)、[Execution](Common/PTX/Execution.lean) | 一套实际解释器；外部回答带类型，错误操作进入 fault，fault 不算退出；Complete 要求每个启动线程已退出，不证明所有执行终止。 |
| §3.3 向量多次查询与标量事件分解 | [VectorMemory](Common/PTX/VectorMemory.lean)、[VectorMemoryRules](Common/PTX/VectorMemoryRules.lean)、[Frontend/Memory](Frontend/Memory.lean) | 普通非 sink 向量形式已接到同一 step 与准入；每个分量保留实际标量访问和选择的顺序，先检查整条向量对齐。参数数据直接读取固定字节，但向量仍有一个排列查询；整数/raw较宽声明寄存器通过RegisterMemory接入；sink/b128/其他packed形式仍未完成。 |
| §3.1、§3.3 事件与 rf/co/sc | [Event](Common/PTX/Event.lean)、[ByteGraph](Common/PTX/ByteGraph.lean)、[RelationWellFormed](Common/PTX/RelationWellFormed.lean)、[Ordering](Common/PTX/Ordering.lean) | 逐物理字节关系、独立虚拟地址和动态事件身份；合并列表不产生跨线程顺序。 |
| §3.3 内存公理适用条件 | [MemoryLaws](Common/PTX/MemoryLaws.lean)、[MemoryAxioms](Common/PTX/MemoryAxioms.lean) | 保留全执行 noMixedSizeRace 条件，以及 uniform race/taint 的读值例外。不能为了恢复参数值而删除保护条件。 |
| §3.3 一致性组装 | [ComponentConsistency](Common/PTX/ComponentConsistency.lean)、[Consistency](Common/PTX/Consistency.lean)、[Admission](Common/PTX/Admission.lean) | Consistent = KernelAdmitted ∧ ComponentConsistent；后者存在同一图上的关系/匹配见证，满足原有全部22项 CandidateConstraints。准入不替代协议检查。 |
| §3.4 最终内存 | [Observation](Common/PTX/Observation.lean)、[Completion](Common/PTX/Completion.lean)、[Observer](Common/PTX/Observer.lean) | 同步后逻辑 observer 读受相同内存规则约束，observe 读取它们的 payload。全局物理字节代表与覆盖定义的规范对应仍需复核。 |
| §3.5 CTA barrier | [Barrier](Common/PTX/Barrier.lean)、[BarrierDataRules](Common/PTX/BarrierDataRules.lean) | full-CTA sync、实际 arrival/return、generation 和退出豁免；named-count、arrive/reduction barrier 仍拒绝。 |
| §3.5 proxy | [ProxyOrdering](Common/PTX/ProxyOrdering.lean)、[ProxyFenceMachine](Common/PTX/ProxyFenceMachine.lean) | 普通 alias/双向 async fence，以及已表示的 generic→tensormap release/acquire 已接入源码、统一准入与实际事件保持。acquire 使用实际 generic-global 地址的128B范围；配对、scope、字节覆盖与CTA条件沿用原关系。受限/fabric等其他形式仍拒绝；cause 不假定传递。 |
| §3.5 异步复制 | [AsyncCopy](Common/PTX/AsyncCopy.lean)、[AsyncGroups](Common/PTX/AsyncGroups.lean)、[BulkCopy](Common/PTX/BulkCopy.lean)、[BulkCompletion](Common/PTX/BulkCompletion.lean)、[CopyMBarrierProtocol](Common/PTX/CopyMBarrierProtocol.lean) | 普通 cp.async、所表示的四条线性 bulk 路线、copy-mbarrier 及分组完成接入同一模型；异步数据不进入 issuer po。访问分解粒度与 ISA 的包含关系尚未认证。 |
| §3.5 mbarrier / TMA | [MBarrierLife](Common/PTX/MBarrierLife.lean)、[MBarrierProtocol](Common/PTX/MBarrierProtocol.lean)、[Tma2D](Common/PTX/Tma2D.lean)、[CopyAwareCausality](Common/PTX/CopyAwareCausality.lean) | 保留对象生命周期、计数、阶段、实际传输完成身份与非传递 proxy 可见性。TMA 当前仅 incoming 非交错 tiled 2D 范围；其他模式与物理 descriptor 编码对应未完成。 |
| §3.5 WGMMA | [WgmmaMachine](Common/PTX/WgmmaMachine.lean)、[WgmmaProtocol](Common/PTX/WgmmaProtocol.lean)、[WgmmaRegisters](Common/PTX/WgmmaRegisters.lean)、[WgmmaMatrices](Common/PTX/WgmmaMatrices.lean) | 所表示的 dense half/BF16→f32 m64nNk16；只有原寄存器及内存同步条件满足时，才约束 Oracle 结果为矩阵计算。 |
| §3.5 shuffle | [Shuffle](Common/PTX/Shuffle.lean)、[Frontend/Shuffle](Frontend/Shuffle.lean) | shfl.sync 四模式、成员/代次/partner 输入输出约束；不增加内存 sw。 |
| §3.5 顺序 Kernel | [Sequential](Common/PTX/Sequential.lean)、[MoEPipeline](Kernels/MoEPipeline/README.md) | 实际前一阶段 observe 的 global 字节交接，以及每阶段私有 ABI 初始化；跨 launch tensormap 交接仍受静态限制。 |

MMA 与 ldmatrix 是论文 Ampere 应用的必要依赖，见 [ISA_MAPPING.md](ISA_MAPPING.md)。每个公共模块的路径、源码哈希、导入可达性及22项字段清单见[模块审查](References/reviews/public-model-module-audit.json)；导入可达性本身不证明语义完成。

## 应用对应与证据边界

当前闭环包括上述9个Kernel及HopperMatmulParam，共10个独立变体entry。TwoThreadAdd 是额外基础例子；MoE 三阶段组合另列，不重复计数。独立变体覆盖论文所述7/7类应用的计算职责；作者源码身份及完整验证范围仍未认证。

各闭环均要求实际统一模型下的全称 Post、逐原 Pre 的同图 Consistent ∧ Complete 见证、独立 Pre 可满足性。真实定理名称与最近检查时间保存在 model-status.json / validation.json 的 unified_kernel_certificates，证明仍在各自目录。不能把“给定 Complete 提取轨迹”当作 Complete 执行存在性。

[Ampere](Kernels/AmpereTiledMatmul/README.md) 已在固定入口参数语义下完成原 Pre 的全称 Post、逐 Pre 一致完整见证与 Pre 可满足性，见[检查记录](References/ampere-direct-parameter-check.json)。原参数 Oracle 失败诊断所属实现已删除；当前源码不保留其并行模式。[HopperMatmulParam](Kernels/HopperMatmulParam/README.md) 已完成独立按值描述符变体的原矩阵 Post、逐原 Pre 的一致完整见证及 Pre 可满足性。旧 [HopperMatmul](Kernels/HopperMatmul/README.md) 保留全局描述符反例诊断，不计为另一项迁移。

作者原始 Lean/PTX artifact 尚未取得。独立 PTX 的指令数、布局或启动范围差异必须在 Kernel README 中保留；计算目标相近不能证明源码身份或完整应用范围相同。

## 论文明确的边界与当前额外缺口

论文§5.1报告81个固定限定符组合的指令形式（66个标量/控制/内存、5个Ampere、10个Hopper），但没有给出逐项完整清单。当前只能逐条映射已核实形式，不能以本项目构造器数量推断已覆盖作者的81项。tcgen05、分布式共享内存等被论文列为未来扩展，不能混入其已形式化范围。

论文 §3.3、§5.4 明确省略 NTA 与 Fence-SC 公理；当前也未添加它们，sc 产生的同步仍存在。§3.5 的 Cluster Launch Control 描述明确未形式化，不计为原论文 Lean 已完成机制。§3.2 的实数抽象及 §5.3 的外部 UB-freedom/编译器/硬件假设亦保留。

当前额外未完成的准入、前端/ABI/目标检查、固定参数与规范的完整对应、访问粒度复核和受限 proxy，均不是论文授权的省略。它们继续记录为未完成，不能因为构建通过而消除。

本轮新增[HopperMatmulParam完整证明](Kernels/HopperMatmulParam/README.md)及[逐源码检查记录](References/hopperparam-direct-parameter-check.json)。其68条按值描述符PTX不是作者98条源码；旧HopperMatmul只保留全局描述符反例诊断。

普通向量及实数一元形式的具体准入、实际执行检查和剩余缺口见[实现复核](References/reviews/ordinary-vector-and-real-unary.md)；本轮不修改22项公共约束或既有异步语义。

本轮较宽声明寄存器传输、整条entry的访存/标量/地址/atomic声明类型检查及整数一元入口见[实现复核](References/reviews/declared-register-memory-and-source-types.md)。

通用cvta及顺序参数global别名优先级修复见[实现复核](References/reviews/address-conversion-and-sequential-parameters.md)和[逐源码检查记录](References/address-conversion-and-sequential-parameters-check.json)。固定入口描述符现有全称顺序协议证明；可变global描述符跨launch缓存历史仍未补齐。

本轮标量f16/f32/f64格式转换、矩阵声明类型与alternate-format声明边界见[实现复核](References/reviews/real-conversion-and-matrix-source-types.md)。仍采用论文的精确实数抽象，完整覆盖与语义对应未认证。

固定入口tensor-map顺序支持条件和实际Hopper来源证明见[协议复核](References/reviews/sequential-entry-tensormap-protocol.md)；同步/协议源码声明类型见[类型复核](References/reviews/protocol-source-register-types.md)。完整论文模型及作者源码身份仍未认证。

.ptr入口属性已连接实际host参数slot读取、地址空间/owner及对齐检查，见[启动指针ABI复核](References/reviews/runtime-pointer-abi.md)。这不构成完整物理ABI/硬件认证。

普通generic虚拟别名的alias-fence路径与原因果公理的陈旧读取拒绝见[因果复核](References/reviews/generic-alias-causality.md)。此项修正computed cause，保留原22项约束字段与全部异步规则路径；不能声称整个一致性谓词含义未变。

存储声明、完整范围与所有者检查、显式模块装载初始化及真实PTX文本链路见[实现复核](References/reviews/source-storage-and-module-initialization.md)和[针对性整合记录](References/source-storage-targeted-integration-check.json)。本批10个Kernel原Pre下的完整证书与实际MoE组合已重验，未重跑未改动的完整异步测试集合；全项目审计历史记录保留为2144，不标成本批重新执行。SC生成边与普通base关系的表示证明见[复核](References/reviews/fence-sc-generator-order.md)。完整论文/ISA/原生ABI及作者源码身份仍未认证。
