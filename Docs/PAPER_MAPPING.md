# 论文与当前实现对应

基准为[论文 v1](https://arxiv.org/html/2611.04447v1)。版本与来源哈希见 [sources.lock.json](../References/sources.lock.json)。这里记录实现位置及剩余义务；Lean 构建通过与论文语义对应是两个不同结论。当前检查结果以 [validation.json](../validation.json) 为准，完整复现仍未完成。
| 论文位置 / 义务 | 实际实现 | 当前覆盖与限制 |
| --- | --- | --- |
| §3.2 浮点建模 | [Value](../Common/PTX/Base/Value.lean)、[Arithmetic](../Common/PTX/Semantics/Arithmetic.lean)、[RealFunctions](../Common/PTX/Base/RealFunctions.lean)、[Codec](../Common/PTX/Base/Codec.lean) | 使用带格式的精确实数及符号字节片段；不能推导 IEEE 舍入、NaN、溢出或量化误差结论。 |
| §3.3 启动 K=(P,G,I) | [Launch](../Common/PTX/Execution/Launch.lean)、[Execution](../Common/PTX/Execution/Execution.lean) | 显式启动几何、地址布局与初始字节图。launch参数作为MemoryEnvironment.entryParameters中的固定字节映像；ld.param直接解码该输入并保留读取事件；固定入口及实际generic/global参数别名证书已检查。 |
| 整数语义与固定 ISA §9.6.1 | [Machine](../Common/PTX/Execution/Machine.lean)、[精度范围](INTEGER16.md) | 静态 PC 精度策略、物理 backing 和类型化写回已接入；规范化输入下三种乘法模式、任意u32计数移位、六种比较及实际evalScalar写回已有任意值证明，两个真实run展示精度边界；全部机器/编译器包含仍未认证。 |
| §3.3 Oracle、状态、step、有限执行 | [Machine](../Common/PTX/Execution/Machine.lean)、[Unified](../Common/PTX/Execution/Unified.lean)、[Execution](../Common/PTX/Execution/Execution.lean) | 一套实际解释器；外部回答带类型，错误操作进入 fault，fault 不算退出；Complete 要求每个启动线程已退出，不证明所有执行终止。 |
| §3.3 向量多次查询与标量事件分解 | [VectorMemory](../Common/PTX/Semantics/VectorMemory.lean)、[VectorMemoryRules](../Common/Proof/Execution/Memory/VectorMemoryRules.lean)、[Frontend/Memory](../Frontend/Memory.lean) | 普通非 sink 向量形式已接到同一 step 与准入；每个分量保留实际标量访问和选择的顺序，先检查整条向量对齐。参数数据直接读取固定字节，但向量仍有一个排列查询；整数/raw较宽声明寄存器通过RegisterMemory接入；sink/b128/其他packed形式仍未完成。 |
| §3.1、§3.3 事件与 rf/co/sc | [Event](../Common/PTX/Events/Event.lean)、[ByteGraph](../Common/PTX/MemoryModel/ByteGraph.lean)、[RelationWellFormed](../Common/PTX/MemoryModel/Relations/RelationWellFormed.lean)、[Ordering](../Common/PTX/MemoryModel/Relations/Ordering.lean) | 逐物理字节关系、独立虚拟地址和动态事件身份；合并列表不产生跨线程顺序。 |
| §3.3 内存公理适用条件 | [MemoryLaws](../Common/PTX/MemoryModel/Axioms/MemoryLaws.lean)、[MemoryAxioms](../Common/PTX/MemoryModel/Axioms/MemoryAxioms.lean) | 保留全执行 noMixedSizeRace 条件，以及 uniform race/taint 的读值例外。不能为了恢复参数值而删除保护条件。 |
| §3.3 一致性组装 | [ComponentConsistency](../Common/PTX/MemoryModel/ComponentConsistency.lean)、[Consistency](../Common/PTX/MemoryModel/Consistency.lean)、[Admission](../Common/PTX/Syntax/Admission.lean) | Consistent context = context.Admitted ∧ ComponentConsistent context；single 按定义保持原 KernelAdmitted，stream 检查实际源/资源准入；后者存在同一图上的关系/匹配见证，满足原有全部22项 CandidateConstraints。准入不替代协议检查。 |
| §3.4 最终内存 | [Observation](../Common/PTX/Observation/Observation.lean)、[Completion](../Common/PTX/Observation/Completion.lean)、[Observer](../Common/Proof/Execution/State/Observer.lean) | 同步后逻辑 observer 读受相同内存规则约束，observe 读取它们的 payload。[字节域对应](OBSERVER_DOMAIN.md)核对任意别名下的全部 global 物理像、唯一代表、实际读取范围/载荷、事件无重复及域外 framing；更换虚拟代表地址后的候选一致性、完整完成/proxy 对应仍须独立核对。 |
| §3.5 CTA barrier | [Barrier](../Common/PTX/MemoryModel/Protocols/Barrier.lean)、[BarrierDataRules](../Common/Proof/Execution/Collectives/BarrierDataRules.lean) | 论文 full-CTA 的实际事件、generation、退出豁免、ready/SW 与公共协议已有双向对应（反向限定实际 return 省略计数），并连接同一 single/stream CandidateConstraints 见证。显式计数仍保留额外参与列表协议；arrive/reduction 拒绝。完整 warp/退出计数、aligned 收敛与 ISA 对应仍待核对，见 [CTA barrier](CTA_BARRIERS.md)。 |
| §3.5 proxy | [ProxyOrdering](../Common/PTX/MemoryModel/Relations/ProxyOrdering.lean)、[ProxyFenceMachine](../Common/PTX/Semantics/ProxyFenceMachine.lean) | 普通 alias/双向 async fence，以及已表示的 generic→tensormap release/acquire 已接入源码、统一准入与实际事件保持。acquire 使用实际 generic-global 地址的128B范围；配对、scope、字节覆盖与CTA条件沿用原关系。受限/fabric等其他形式仍拒绝；cause 不假定传递。 |
| §3.5 异步复制 | [AsyncCopy](../Common/PTX/Semantics/AsyncCopy.lean)、[AsyncGroups](../Common/PTX/MemoryModel/Protocols/AsyncGroups.lean)、[BulkCopy](../Common/PTX/Semantics/BulkCopy.lean)、[BulkCompletion](../Common/PTX/MemoryModel/Protocols/BulkCompletion.lean)、[CopyMBarrierProtocol](../Common/PTX/MemoryModel/Protocols/CopyMBarrierProtocol.lean) | 普通 cp.async、所表示的四条线性 bulk 路线、copy-mbarrier 及分组完成接入同一模型；异步数据不进入 issuer po。已表示 relaxed.b128 的真实元素事件已对应16字节自然对齐、scope/proxy和公共强读写分类，见 [访问粒度](ACCESS_GRANULARITY.md)；其余访问分解与完整 ISA 包含仍未认证。 |
| §3.5 mbarrier / TMA | [MBarrierLife](../Common/PTX/MemoryModel/Protocols/MBarrierLife.lean)、[MBarrierProtocol](../Common/PTX/MemoryModel/Protocols/MBarrierProtocol.lean)、[Tma2D](../Common/PTX/Semantics/Tma2D.lean)、[CopyAwareCausality](../Common/PTX/MemoryModel/Relations/CopyAwareCausality.lean) | 保留对象生命周期、计数、阶段、实际传输完成身份与非传递 proxy 可见性。TMA 当前仅 incoming 非交错 tiled 2D 范围；其他模式与物理 descriptor 编码对应未完成。 |
| §3.5 WGMMA | [WgmmaMachine](../Common/PTX/Semantics/WgmmaMachine.lean)、[WgmmaProtocol](../Common/PTX/MemoryModel/Protocols/WgmmaProtocol.lean)、[WgmmaRegisters](../Common/PTX/MemoryModel/Protocols/WgmmaRegisters.lean)、[WgmmaMatrices](../Common/PTX/Base/Layouts/WgmmaMatrices.lean) | 所表示的 dense half/BF16→f32 m64nNk16；只有原寄存器及内存同步条件满足时，才约束 Oracle 结果为矩阵计算。 |
| §3.5 shuffle | [Shuffle](../Common/PTX/Semantics/Shuffle.lean)、[Frontend/Shuffle](../Frontend/Shuffle.lean) | shfl.sync 四模式的独立 ISA 源 lane/谓词，以及直接实际事件的全部匹配字段已有双向对应；single/stream 连接同一见证，保留每 lane 独立 offset/clamp；不增加内存 sw。完整收敛/静态指令/调度对应仍待核对，见 [SHUFFLE_SELECTION](SHUFFLE_SELECTION.md)。 |
| §3.5 顺序 Kernel | [Sequential](../Common/PTX/Composition/Sequential.lean)、[MoEPipeline](../Kernels/MoEPipeline/README.md) | 实际前一阶段 observe 的 global 字节交接，以及每阶段私有 ABI 初始化；跨 launch tensormap 交接仍受静态限制。 |

应用职责已覆盖 7 类、9 个论文角色的独立 entry，另有 TwoThreadAdd。每个独立变体均有原 Pre 下三项最终证明，MoE 顺序组合另列。职责相同不证明作者源码身份或完整验证范围相同。

下表将论文 §4 的静态指令数与当前真实源码逐项列开。当前数量由固定 parser 提取，并核对实际 Ptx.lean 导出，完整 opcode 拼写、操作数形状和源码位置见 [instruction-uses.json](../References/instruction-uses.json)。

| 应用职责 | 论文报告 | 当前独立源码 |
| --- | --- | --- |
| Elementwise | 18 | 18 |
| Scalar matmul | 42 | 42 |
| Ampere tiled matmul | 94 | 109 |
| Hopper matmul | 98 | 68 |
| FlashAttention | 67 | 74 |
| MoE 三阶段 | 120 | 103（Routing 20、Experts 54、Combine 29） |
| Simple megakernel | 15 | 15 |
| 上述 9 个 entry 合计 | 454 | 429 |

额外的 TwoThreadAdd 有13条指令，不计入论文9个 entry。静态条数不同要求继续核对程序、规约和必要机制；条数相同也不能认证作者源码身份。该索引只记录本仓库程序实际使用，不能将其 opcode/操作数形状数量当作论文81个固定形式的覆盖率，也不通过添加无关指令来追平数量。源码变化后须重新生成索引并核对本表。

论文 §3.2 使用实数浮点抽象；§3.3/§5.4 省略 NTA 和 Fence-SC；§3.5 的 Cluster Launch Control 未被作者形式化。终止性、UB-freedom、SASS、多 GPU、非一致性读取及 TorchLean 集成属于论文说明的边界或未来工作。

论文 §5.1 报告 81 个固定限定符形式，但未给出完整逐项清单。完整覆盖与语义可靠性仍待逐定义复核；不能根据本项目构造器或测试数量推断完成。具体剩余项见 [状态清单](STATUS.md)。


论文 §3 的唯一来源与读值联立表达由 [ReadValueSpecification](../Common/Proof/Correspondence/ReadValueSpecification.lean) 双向对应到当前两个公共约束，并接到统一候选的实际 cause；[Applicability](../Tests/MemoryModel/Applicability.lean)单独检查混合大小保护边界。两项均不作为完整内存模型可靠性证明。

[Native 参数入口](NATIVE_PARAMETERS.md)将实际 host 字节 buffer 经过既有源码 ABI 检查，转换为原不可变参数映像，并复用同一个 decodeSourceLaunch/step。TwoThreadAdd 的新 native 入口与原启动相同，保留原 Pre 下三项证书；其 kernel.ptx 在已有 CUDA13.2 ptxas/sm_80 下的独立 ELF 参数记录与0/8/16、每项8字节布局一致。该证据不认证所有驱动/编译器、完整原生内存映像或任意浮点/tensor-map 位编码；浮点运行算术仍遵循论文实数抽象。

[普通 acquire/release fence](ORDINARY_FENCES.md) 已连接源码 module 的PTX8.6/sm_90检查、统一准入、真实公共执行事件和原release/acquire通信模式。单独两条fence不产生SW或SC；proxy tensormap保留自身PTX8.3条件。当前重验范围以validation.json为准，完整模型与硬件包含关系仍未认证。

[操作因果表达](OPERATION_CAUSALITY.md)以实际虚拟地址、别名及全部现有显式/隐式协议路线定义不调用字节 cause 的操作关系，并与当前完整因果投影双向对应。无描述符更新程序的实际图中，统一大小 race、两类 taint 及原 mixed-size 保护下的三项联合约束比较已连接同一 Consistent 见证，显式保留 ProgramReadOnlyTensorMaps；128B弱更新的接入及待完成范围见 [TENSOR_MAP_UPDATES](TENSOR_MAP_UPDATES.md)。基本协议的独立 ISA 对应及 mixed-size 保护的逆向仍未认证，没有替换运行模型或添加 Pre。

[保留字节覆盖的整组内存表达](ADDRESS_INDEXED_MEMORY.md)已将当前 cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段与虚拟地址/协议路径双向对应，并连接同一 CandidateConstraints/Consistent 见证。这里保留指定字节的范围信息；任意字节操作投影的保护逆向仍未认证。五个不依赖 cause 的字段原样复用，基本协议/字段与完整ISA的独立对应仍需审核；没有修改运行约束或 Pre。

[ISA 内存条款核对](ISA_MEMORY_AXIOMS.md)已把PTX9.4 §8.10.3的单拷贝/RMW禁止通信形式及§8.10.5的显式重叠切片循环形式，与原三项字段双向对应，并连接同一 CandidateConstraints/Consistent 见证及原 noMixedSizeRace 保护。端点类型与合法性来自既有约束/实际执行；基础 moral-strength、rf/co 和 communication 编码沿用原语，仍须分别完成其独立审核。


显式计数 CTA sync 的 [namedCountReady](../Common/PTX/MemoryModel/Protocols/Barrier.lean) 现将同代有效计数一致、全部实际 arrival 归属同一参与集合，以及返回者所在 warp 的启动线程到达/退出义务一起检查；省略计数按 CTA 线程数解释。[BarrierNamedCohort](../Tests/MemoryModel/BarrierNamedCohort.lean) 检查三个固定代际的协议图拒绝条件，[BarrierExitCount](../Tests/MemoryModel/BarrierExitCount.lean) 继续接受退出豁免正例。当前原 Kernel 和 MoE 证书已在该公共协议下重验；这不认证部分末尾 warp 的计数、完整代际复用、aligned 收敛或全部 ISA 行为。论文全 CTA 的原 ready、22项字段、原 Pre/Post 和全部异步语义保持。

同宽符号 raw 访存见 [RawFloatMemory](../Tests/Execution/RawFloatMemory/README.md)。论文 §5.1 将相应位视图往返列为原模型限制；本项目扩展仍使用实数片段，不能标为作者原实现覆盖或 IEEE 位重解释完成，也不以此扩展代替论文必要机制的验收。


[普通同步锚点](ORDINARY_ANCHORS.md)已将实际内存/普通fence的道德强判定与独立限定符、双方作用域、proxy及完整区间条件双向比较，覆盖四种端点组合。真实普通模式自行推出锚点范围；同一原22项single/stream见证同时连接逐分量通信、普通同步/base和完整SC顺序。未改变运行语义、Pre或约束；其他控制事件分类、完整访问分解及ISA包含关系仍未认证。


[16位普通算术对应](INTEGER16.md#普通二元一元运算与除零的对应)已覆盖当前全部10种二元运算和neg/abs/not，在输入规范化的静态profile范围内连接实际evalScalar及目的寄存器。除零保持任意同宽Oracle答案，signed除法/余数保留两种既有舍入与溢出回绕，输出掩码及生产者backing任意。未改运行语义、原Pre或22项约束；未规范化策略及完整机器包含关系仍待审核。

## 作者补充讲座

[GPU MODE第125讲](https://github.com/gpu-mode/lectures/tree/09a09b68a691f979e1add2d5b0c6955b245bef42/lecture_125) 的67页图像型幻灯片已逐页渲染核对，固定来源与页码见 [author-presentation-basis.json](../References/author-presentation-basis.json)。其中线程Oracle、候选筛选、完成后观察、协议和局限说明可辅助阅读本项目；该资料未提供 Lean 实现或81种指令的逐项清单，不能据此提高作者源码同一性或完整模型认证等级。论文v1和固定ISA仍为正式依据。

[MN-major的双外层原子块](WGMMA_CANONICAL_LAYOUT.md#mn-major任意-leadingstride-的双外层分块) 已将固定ISA的任意LBO/SBO canonical表接到实际完整八行TMA复制，覆盖MN/K两个外层方向、块内范围、真实写入事件保留和成功WGMMA转置读取的完整footprint。保留原相位条件、独立Oracle及in-bounds/OOB分支；未固定stride=8W或限制MN只在首面板内。其他生产者布局、原始descriptor合法性和独立硬件语义仍未认证；原运行语义、Pre/Post及22项保持。

[mbarrier 同步条件](MBARRIER_SYNC.md)已独立展开实际 release/acquire 和双方作用域，与原阶段同步及实际完成范围双向比较；原协议条目推导共同物理对象和限定符合法性，同一 single/stream 的原22项见证连接实际 base。生命周期、阶段观察及复制可见性规则保持；完整协议、访问分解和 ISA 包含仍未认证。

[WGMMA 片段与矩阵结果](MATRIX_FRAGMENTS.md#wgmma片段坐标与有条件的矩阵结果)已量化全部当前N形状，比较A/f32累加器分段坐标，并从实际输入构造三块矩阵，双向对应原带符号乘加结果；同一原22项 single/stream 见证保留全部实际同步条件。B仅为shared读取的逻辑分工；完整协议、访问分解与硬件包含仍未认证。

[WGMMA 寄存器前缀与完成组](WGMMA_REGISTERS.md)已比较真实run/tick访问、A/累加器保护、同形状累加链例外、首个提交及包含空组的完成计数，并连接同一原22项single/stream见证的有条件矩阵结果。实际fetch/足迹和动态指令编号已连接；集体匹配、完整shared/proxy协议、访问分解和硬件包含仍待审核。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。

[实际源码 Load Buffering](../Tests/Execution/LoadBuffering/README.md) 已建立与论文省略 NTA 相符的完整候选边界：初值x=y=0、两次依赖读取均为1、写入复制实际读值，原22项 Consistent/Complete、全部11项 EnabledMemoryLaws、全局noMixed及程序读取未taint同时成立；同一图有po∪rf环，SC-per-location保持。结论不认证硬件会产生该结果或完整ISA允许性，不增加NTA、不改实际cause或原Kernel规约。完整模型仍未完成，当前源码检查见validation.json。

[16位提升移位](INTEGER16.md#提升后移位的两种计数边界)新增每静态PC固定的名义16位/完整32位计数选择，接入同一evalScalar。独立逐位规范覆盖任意32位物理字、u32计数、左右移和符号填充；规范化输入的原名义结果对应已扩展到两种选择。大计数的真实统一run回归区分65534/32767/0，并保留退出和零查询。原Kernel Pre/PTX/Post、22项及异步语义保持；本项不认证全部机器选择或硬件包含，公共语义变更后的重验状态见validation.json。

MoECombine 的任意兼容扩表证书已接入原论文应用的逐元素专家输出求和职责：原 Pre/Post 不变，完整新 Observer 域的全称正确性、同候选全部22项联合非空洞性及独立原生 Pre 均有证明。专用文件及流程见 [Kernel 说明](../Kernels/MoECombine/README.md)；这不构成作者原源码身份或完整 ISA 行为包含关系的证明。
