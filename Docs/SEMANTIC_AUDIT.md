# 语义审核与证据层级

| 证据 | 能说明什么 | 不能说明什么 |
| --- | --- | --- |
| 结构/依赖检查 | 路径有效、无循环、无 Kernel 特化进入公共层、Audit 覆盖当前源码 | 指令含义正确 |
| 前端 AST 再生成和 Lean 解码 | 当前 PTX 与当前 Lean 程序的可检查对应 | Python parser 已形式化验证 |
| Lean 构建与公理审计 | 当前定理由内核接受，仅依赖允许的标准逻辑公理 | 模型忠实于完整 PTX |
| Allowed/Forbidden/Boundary/Regression 测试 | 被检查行为的局部或端到端性质 | 全部硬件行为包含关系 |
| 当前 Kernel 最终证书 | 原 Pre 下的全称 Post、逐 Pre 联合非空洞性和 Pre 实例 | 一般终止性、IEEE 精度、作者源码身份 |

当前模型保留统一 22 项约束、mixed-size guard、taint 例外、异步来源和 guarded 矩阵结果。普通 generic 虚拟别名经过 alias fence 的因果路径已有回归测试；[GenericAlias](../Tests/MemoryModel/GenericAlias.lean) 不能单独替代完整 proxy 审核。

SC 生成关系的闭包与普通与实际集成 base-causality 表示性质由 [SCOrderRules](../Common/Proof/Relations/SCOrderRules.lean) 证明；该证明未增加论文省略的 Fence-SC 公理。固定参数读取、模块装载初始化与普通启动分开，防止启动时重置持久全局数据。

仍须完成逐定义的内存/proxy/访问分解对应、目标与 ABI 边界审核及论文应用范围核对。全部完成标志保持 false，具体缺口见 [STATUS](STATUS.md)。验证日期、检查范围与源码绑定见 [validation.json](../validation.json)；不得把历史成功或复用 artifact 写成重新编译。

[普通向量排序](VECTOR_ORDERING.md)以独立的时间先后枚举核对 EventOrder 的表示范围，并从实际成功的 load/store 推导分量 po。任意替代排列保持解释器可执行，其他 query 的数据答案保持；固定参数仍直接读取。它不假设改变 po 后的候选仍然 Consistent，也不新增或削弱公共约束。分量来源、分解与排序的局部对应不代替完整硬件行为包含关系；当前通过范围见 validation.json。

源码启动入口调用 [ConstantPointers](../Frontend/ConstantPointers.lean)，依据固定 PTX9.4 §5.1.6.1：显式 .ptr.const 参数与创建 generic 常量指针的 cvta.const 组合被拒绝。检查整条程序，包括带谓词的指令；常量参数本身、其他指针空间和反向 cvta.to.const 不因此一概拒绝。该检查只覆盖显式源码组合，未认证任意 generic 输入指针、constant bank 编码或原生 ABI。

[实际 PTX fixture](../Tests/Frontend/fixtures/ConstantPointers.ptx)与[启动拒绝证明](../Tests/Frontend/ConstantPointers.lean)连接真实源码及任意启动输入；检查结果见 validation.json。

SCOrderRules 的 integrated_base_unchanged_by_explicit_sc_closure 将生成边表示的闭包等价性接到实际 copy/mbarrier/WGMMA 共用的 base-causality，而不是仅在普通子模型成立。它不增加 Fence-SC 公理，也不把字节 cause 改成传递关系；任意外部严格偏序见证的表示范围由 FenceSCSpecification 的双向定理单独检查；完整模型可靠性仍未证明。

StoreBuffering 的两个线程关系为 W(x,1);R(y,0) 与 W(y,1);R(x,0)。[符合性检查](../Tests/MemoryModel/StoreBuffering.lean)对同一 ByteGraph 构造 rf/co，证明完整 EnabledMemoryLaws 与 noMixedSizeRace，同时证明跨位置的 po∪communication 存在环。这检查 SC-per-location 没有被误写成全局 SC。该测试显式提供无同步 cause=False，是内存公理层的 Allowed/Regression 证据；没有声称已从统一 step 推出该 cause 或构造完整 Consistent/Complete 执行。

[实际源码 Store Buffering](../Tests/Execution/StoreBuffering/README.md) 在同一公共模型中证明完整源码启动、Consistent、Complete、noMixedSizeRace、两次读到 0，以及跨位置 po/communication 环。它使用公共解释器和实际计算的因果关系；plain 事件顺序边界由 [PlainCausalityRules](../Common/Proof/Relations/PlainCausalityRules.lean) 的缺席证明导出。关系级测试仍单独保留，其手工 cause 不用作完整候选证据。该测试不认证其他指令/协议的语义对应。

[SC 见证规范对应](../Common/Proof/Correspondence/FenceSCSpecification.lean)直接表示固定 PTX9.4 §8.9.3 的严格偏序、真实 SC fence 端点和 morally strong 配对比较义务。specification_iff_admitted_generator_closure 证明：一个关系满足该规范，当且仅当它是某个通过公共 SCStructure 的生成见证的闭包。SCStructure 不额外要求每条生成边的两端必须 morally strong；规范要求比较所有 morally strong 配对，并不排除其他 SC fence 之间的顺序。[SCWitnessRange](../Tests/MemoryModel/SCWitnessRange.lean)用不同 CTA 的两个 CTA-scope fence 检查该范围。ordinary_base_with_closed_sc、copy_base_with_closed_sc、integrated_base_with_closed_sc 和 integrated_cause_with_closed_sc 进一步证明：在实际普通/copy/mbarrier/WGMMA 基础关系以及最终计算的字节 cause 内，将 SC 生成关系替换为其闭包，关系完全相同。没有增加 Fence-SC/NTA 公理，也没有把最终字节 cause 假设为传递。该结论只认证所列 SC 关系的数学表示，不认证整套内存模型。


ldmatrix 的目标条件由 [sourceTargetProgram](../Frontend/Module.lean) 接到实际指令：sm_75 为所有 lane 设置 checkAllLaneAddresses；sm_80 及以后目标沿用实际行地址供应者检查。实际解释器先检查全 lane 地址是否解析到本 CTA 的已分配 shared 字节，再执行原有供应者对齐、标量数据读取及集体协议。额外地址检查不产生内存事件、不读取数据、不消耗 Oracle，也不改变矩阵地址供应关系。decodeTargetedEntryBody_sm75_checked 证明任意成功的目标感知 body 解码保留该标记；evalLdMatrix_all_lane_address_provenance 证明任意成功指令在该目标规则下持有有效 shared 地址。该条件来自执行语义，不添加到 Kernel Pre。body-only 解码没有模块目标，调用方仍需证明其目标对应。

[LdMatrixTarget](../Tests/Frontend/LdMatrixTarget.lean)检查完整模块解码的 sm_75/sm_80、x1/x2 组合；[LdMatrixUnusedRow](../Tests/Execution/LdMatrixUnusedRow.lean)检查同一未使用 global 操作数在 sm_80+ 规则下不阻碍实际片段读取、在 sm_75 规则下被拒绝，以及 sm_75 未分配 shared 地址的拒绝。这些是前端及实际解释器边界检查，不是新增应用 Kernel、完整合法候选或硬件执行证据。


[BidirectionalProxySpecification](../Common/Proof/Correspondence/BidirectionalProxySpecification.lean)将双向 proxy/alias 关系显式列为九类路径，并证明 bidirectional_proxy_paths_iff：对任意传递 base，九类路径表示与当前 genericProxyLeg 分解在两个方向上相同。integrated_bidirectional_proxy_paths_iff 使用当前普通/copy/mbarrier/WGMMA 共用的真实 base，而非手工 cause。参考是固定 NVlabs/mixedproxy 的 alloy/ptx.als 路径组合；本证明复用当前实际端点字节及 fence guard，只认证路径分解与次序，没有独立认证这些 guard、方向性 tensormap fence、隐式完成规则或硬件包含关系。没有修改 proxy 或异步运行语义。


[AsyncFenceGuardSpecification](../Common/Proof/Correspondence/AsyncFenceGuardSpecification.lean)从实际 asyncProxyFence 构造推导源端/目的端 bridge 的双向对应：端点 proxy 必须为 async，真实 GPU participant 与 fence 同 CTA，端点实际虚拟地址须覆盖该物理字节并属于限定状态空间，同时保留相应 base 前后顺序。状态空间条件直接按 all/global/shared::cta/shared::cluster 给出，不把 coversAddress 本身当作规范。eval_async_fence_context_guards 将这些对应绑定到任意成功 evalProxyFence 在任意事件上下文中实际追加的 fence；异步事件保留 issuer，不被改成程序顺序事件。状态空间与双向方向对应固定 PTX9.4 §9.7.15.4，CTA guard 的结构参考固定 mixedproxy；该结论不认证方向性 tensormap fence、隐式完成、完整硬件行为包含关系。没有修改运行语义或增加同步。

[VectorComponentProvenance](../Common/Proof/Execution/Memory/VectorComponentProvenance.lean)从任意成功 evalVectorLoad/evalVectorStore 推导实际追加事件：每个分量恰有一个 scalar 事件，phase 来自实际读取的 EventOrder 排列，每个地址由 raw + bytes × i 单独解析，足迹宽度等于声明分量字节数且至多 8 字节。该证明不以 Consistent、Kernel Pre 或预期输出为假设；整条向量对齐/范围验证不生成额外的整向量内存事件。它核对固定 PTX9.4 §8.2.4 的已支持普通向量分解，不宣称补齐 b128、其他 packed、bulk/TMA 或全部访存形式。


[ReadValueSpecification](../Common/Proof/Correspondence/ReadValueSpecification.lean)把论文 §3 的“未 taint 读取逐字节具有唯一 rf 来源且得到其值”写成联立规范。read_source_value_iff_specification 证明它与当前 ReadSourceLaw ∧ ValueAgreement 对同一图、同一 rf 的双向等价；CandidateConstraints.paper_read_value 和 Consistent.paper_read_value 保留同一候选见证和实际计算的集成 cause，并保留全执行 noMixedSizeRace 前提。该结论核对读值条款的表达及接入，不单独认证 taint、cause 或整套内存模型与硬件的对应。

[Applicability](../Tests/MemoryModel/Applicability.lean)使用两个部分重叠写入和一个不相交读取，检查同一关系级图的两个边界：无因果顺序时存在混合大小竞争，整组 MemoryAxioms 的保护条件关闭，即使不相交读取未 taint 也不再保证有 rf；给部分重叠操作因果顺序后，部分重叠本身不构成竞争，缺失读取来源仍被拒绝。测试显式提供 cause，只认证 ByteGraph/MemoryAxioms 适用条件，不是完整 Consistent/Complete 或硬件见证。

固定 PTX9.4 §8.7.2 还单独规定：对作用域相互覆盖的重叠原子 RMW，即使存在混合大小竞争，也保证两次 RMW 整体先后执行。当前默认内存层按论文 §3 将所列内存保证统一置于 noMixedSizeRace 之下，没有单独建立这一无条件混合大小原子串行化约束。因此此处只声称复现论文的全局保护策略，不声称覆盖 PTX9.4 在混合大小原子竞争下的全部额外保证；不能通过把该更强约束静默加入默认模型来宣称模型与论文完全相同。

## 16 位整数执行精度

当前模型以静态 PC 精度策略、逻辑值与额外物理 backing 区分窄计算和保留 32 位精度。类型化 load/cvt 写回与所有已表示的标量消费者已接入同一解释器；非 16 位写回恒等式供原 Kernel 证明复用。实际 run 回归检查精度可见、显式截断及覆盖失效，见 [INTEGER16](INTEGER16.md)。这不是完整逐操作机器对应或编译器行为包含证明；辅助 CUDA13.2 sm80 编译探针未进行 GPU 执行。全部当前 Kernel 的复核状态按 validation.json 判定。

[冲突表示对应](CONFLICT_CORRESPONDENCE.md)证明实际物理字节 conflict 与虚拟重叠加写入条件的双向等价，一般关系图的证明显式要求被比较操作合法且字节已映射；[GraphMemoryEventInvariantRules](../Common/Proof/Execution/Memory/GraphMemoryEventInvariantRules.lean)已从全部当前 Opcode 的真实执行检查推导这些前提，并贯穿任意 run、线程拼接和既有观察事件，因此实际完整图的冲突等价无须外加这些假设。无映射关系级边界仍说明一般图不能省略该条件。该结论不认证字节 cause、race、taint 或完整语义，不修改公共运行定义及原 Kernel 规约。

[Proxy fence 局部对应](PROXY_FENCE_CORRESPONDENCE.md)区分双向路径、实际 async guard 和实际方向性 tensormap fence guard。TensormapFenceGuardSpecification 从两条成功公共 evalProxyFence 推出真实范围及事件位置，并证明双方作用域、generic→tensormap 方向与128字节 global 范围的双向对应。通信链、alias 路径、隐式完成及完整 ISA 对应仍未认证，运行语义保持不变。

[RaceSpecification](../Common/Proof/Correspondence/RaceSpecification.lean)仅比较实际字节 race/taint 与显式 ByteUnionCause 操作投影，证明形状/映射前提下的单向包含及需要额外 transfer 条件的 race 等价；[RaceProjection](../Tests/MemoryModel/RaceProjection.lean)说明无条件等价失败。该关系级边界显式提供 cause，不是硬件或完整候选反例，单向包含也不认证整组 coherence/memory 约束。[ProxyFenceSeparationRules](../Common/Proof/Relations/ProxyFenceSeparationRules.lean)另从真实成功 fence step 排除普通 release/acquire SW 锚点，保留代理专属通信及其他同步。

[Native 参数入口](NATIVE_PARAMETERS.md)将实际 host 字节 buffer 经过既有源码 ABI 检查，转换为原不可变参数映像，并复用同一个 decodeSourceLaunch/step。TwoThreadAdd 的新 native 入口与原启动相同，保留原 Pre 下三项证书；其 kernel.ptx 在已有 CUDA13.2 ptxas/sm_80 下的独立 ELF 参数记录与0/8/16、每项8字节布局一致。该证据不认证所有驱动/编译器、完整原生内存映像或任意浮点/tensor-map 位编码；浮点运行算术仍遵循论文实数抽象。

[实际 atomic/bulk 事件对应](CONFLICT_CORRESPONDENCE.md)从真实成功解释器调用推出操作合法与所有访问字节已映射；atomic 读写完整区间一致，bulk 分量还保留自然对齐16字节及真实 issue/completion 控制分离。固定 PTX9.4 对 relaxed.b128 明确规定16字节元素原子宽度，不能盲目按普通64位标量拆分。weak bulk 的当前分组不因此获得原子性或完整分解认证；全部当前事件来源的合法性/映射已由公共运行不变量连接完整实际图；race/coherence 联合对应仍未完成。没有更改解释器、22项约束、原 Kernel 规约或异步协议，也没有新增异步测试程序、观察语义或存在性见证。


[Observation 与实际 cause 端点](CONFLICT_CORRESPONDENCE.md)的公共证明保留 Observation 链的完整访问区间、proxy 和实际地址映射；最终 ConsistencyWitness.cause 的每条字节边两端均有实际访问与 payload，覆盖所有当前 proxy/完成分支及 Observation 前缀。不要求新增输入/Oracle/Consistent/Complete 假设，不改变解释器、22项约束或异步完成语义。该结论不把 causality 或 morally strong 当成传递关系，也不认证全局 uniform-cause、ranged proxy 的完整对应或整组 coherence/memory 行为包含。


[Native raw 结构体浮点入口](NATIVE_PARAMETERS.md)扩展同一个 native 参数接口：源 .b8 数组内可按调用方显式 ABI 字段类型/偏移，从实际 buffer 解码有限浮点，保留其余原始字节；范围、标量/指针覆盖和补丁重叠均检查。规范化后复用既有固定参数读取器和源启动 sound 证明，不增加 Oracle 或一致性谓词。设备输入字节现可经原 layout 初始化所给物理区域，其余初值保持 base；TwoThreadAdd 已从实际 host 参数与任意32位设备输入推导原 Pre 并复用原正确性/非空洞性。字段说明与真实 host ABI 的外部对应、generic 指针/驱动分配映射、其他 Kernel 的完整原生入口、任意混合位视图和 tensor-map 编码/跨启动历史仍未认证。

[普通访存 race/taint 对应](CONFLICT_CORRESPONDENCE.md)已从实际集成 cause 推导无 proxyFence/mbarrier/asyncWait 图中 generic 端点的统一大小 race 与两类 taint 双向等价，并在任意完成的 TwoThreadAdd 图中消解上述事件范围条件。全局 mixed-size guard、范围受限 proxy 及整组 coherence 对应仍未认证；没有新增 Pre 或一致性约束。

[完整 generic→tensormap cause 分类](PROXY_FENCE_CORRESPONDENCE.md)已从全部当前 Opcode/任意有限 run 的真实 fence 元数据来源，证明最终因果边必须使用原方向性发布路径及实际覆盖目的字节的128字节 acquire；API/普通同步或其他完成分支不能绕过该范围。独立发布通信/别名对应、其他 proxy 形式及整组 memory/coherence 对应仍未认证。

[统一大小因果与联合约束比较](CONFLICT_CORRESPONDENCE.md)现保留全部当前 proxy/异步完成协议，证明非 tensormap 完全重叠端点的逐字节转移，无描述符更新程序的真实 Opcode/run 写入宽度与只读128B tensor-map 分类已推导 UniformConflictsAvoidTensorMap；该程序范围的实际图中，统一大小 race、两类 taint 与三项联合比较不再需要外部形状条件，显式保留 ProgramReadOnlyTensorMaps 分类，仍保留原 noMixedSizeRace guard，并连接同一 CandidateConstraints/Consistent 见证。非统一大小 guard、独立完整 ISA 因果及整组内存对应仍未认证；没有新增 Pre 或运行约束。

[普通 acquire/release fence](ORDINARY_FENCES.md) 已连接源码 module 的PTX8.6/sm_90检查、统一准入、真实公共执行事件和原release/acquire通信模式。单独两条fence不产生SW或SC；proxy tensormap保留自身PTX8.3条件。当前重验范围以validation.json为准，完整模型与硬件包含关系仍未认证。

[操作因果表达](OPERATION_CAUSALITY.md)以实际虚拟地址、别名及全部现有显式/隐式协议路线定义不调用字节 cause 的操作关系，并与当前完整因果投影双向对应。任意实际图的统一大小 race、两类 taint 及原 mixed-size 保护下的三项联合约束比较已连接同一 Consistent 见证。基本协议的独立 ISA 对应及 mixed-size 保护的逆向仍未认证，没有替换运行模型或添加 Pre。

[保留字节覆盖的整组内存表达](ADDRESS_INDEXED_MEMORY.md)已将当前 cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段与虚拟地址/协议路径双向对应，并连接同一 CandidateConstraints/Consistent 见证。这里保留指定字节的范围信息；任意字节操作投影的保护逆向仍未认证。五个不依赖 cause 的字段原样复用，基本协议/字段与完整ISA的独立对应仍需审核；没有修改运行约束或 Pre。

[ISA 内存条款核对](ISA_MEMORY_AXIOMS.md)已把PTX9.4 §8.10.3的单拷贝/RMW禁止通信形式及§8.10.5的显式重叠切片循环形式，与原三项字段双向对应，并连接同一 CandidateConstraints/Consistent 见证及原 noMixedSizeRace 保护。端点类型与合法性来自既有约束/实际执行；基础 moral-strength、rf/co 和 communication 编码沿用原语，仍须分别完成其独立审核。

[内存 strong/scope 与 coherence 基础比较](MEMORY_STRENGTH_COHERENCE.md)直接展开当前强内存限定符、volatile 系统作用域及参与者集合，并联合比较逐字节 coherence 四字段与严格偏序/来源/初始化/比较/因果/竞争写入条款。co 来源类型证明了任意竞争操作排除与竞争写入排除的衔接；同一 CandidateConstraints/Consistent 保留原 mixed-size 保护。完整虚拟区间与物理位置/alias proxy的整体条件、communication/RMW身份及完整协议仍未认证，运行语义与原规约未修改。

[通信分量与Table20分类](COMMUNICATION_CORRESPONDENCE.md)在同一实际候选上证明带类型分量投影与communication等价，隐藏边只在合法RMW内部；原内存法则下、morally-strong配对中的red内部RF/FR分别由co表达。该比较依赖现有SC/RMW法则，不能用来替换原SC约束或宣称完整独立ISA等价；保留原mixed-size guard、运行语义与规约。

[物理位置与alias地址条件](ALIAS_MEMORY_STRENGTH.md)把内存完整虚拟区间与相同物理起点/宽度及地址proxy条件联立双向对应，结合显式strong/scope，连接任意实际图。起点映射由全部Opcode真实分量的已分配性质推导，无新增Pre/Consistent/Complete/单射layout假设。该对应不认证硬件页表/完整布局、非内存操作分类或跨proxy/完成协议，运行语义及原规约保持。

[Native generic设备输入](NATIVE_PARAMETERS.md)按所有启动线程与每个字节调用既有resolver/参数别名分类，接受后复用原global初始化与源启动；回归覆盖第二线程遮蔽、跨窗口、const/参数别名/矛盾/溢出/未分配拒绝。TwoThreadAdd已由任意原布局/输入推导原Pre和同一kernel，保留原全称正确性、联合非空洞性与Pre实例；驱动元数据来源及全ABI仍未认证。

[16位输入/结果独立规范化](INTEGER16.md)已接到静态PC策略和实际共享evalScalar：三个16位算术数据输入分别可按声明符号性规范化，结果独立保留/规范化。wide32累加数/结果、u32移位计数、显式cvt和类型化输入边界保持；实际run比较完整保留/两个输入/单输入/结果掩码及signed/wide/count边界。模型策略及其回归不等于所有机器/编译器行为包含关系。公共语义已变，原Kernel/组合/native证书必须按当前依赖重新验证，状态以validation.json的pending及来源绑定为准。

[普通 release/acquire 序列](ORDINARY_PATTERNS.md)已核对程序顺序内的 proxy/完整虚拟区间条件，以及与跨线程首末锚点双方作用域的区别；保留 alias 条件，未按物理地址直接放宽。普通 memory-anchor continuation 有双向表达，关系级回归检查别名、proxy、fence 与 reduction 边界。运行时、22项约束、原 Kernel PTX/Pre/Post 和异步协议保持。完整 Observation/完成协议对应仍待审核，当前检查状态见 validation.json。

[Observation 分量路径](OBSERVATION_PATHS.md)已将 strong RF 与同一真实 RMW 的 read→write 转接形成的无界有限路径，同当前 Observation 双向比较，并接到同一 CandidateConstraints/Consistent 与原普通/异步 SW；只使用既有无条件 rf 端点类型，不改内存公理的 mixed-size 保护。关系级回归区分 atom/red 内部转接、普通 load/store 无法转接及外端 moral-strength 不传递。其余原语/完整协议的独立规范对应仍未认证，当前验证状态见 validation.json。

[逐字节 causality 与通信分量](CAUSAL_COMMUNICATION.md)已将原正向 coherence/两项读取因果约束，同“因果写入可比较＋通信不能反向抵触 cause”联合双向比较；严格 co 和正向 coherence 还保证内部 FR 的操作投影保持，覆盖 morally-weak pair，无须 SC/moral-strength 前提。内部 RMW 读取与外部 READ/acquire 分类保持分离；同一 Consistent witness 保留原 mixed-size 保护。全部现代分类/访问分解和完整协议仍未认证，当前检查状态见 validation.json。

[WGMMA 非零 base 的相位核对](WGMMA_PATTERN_PHASE.md)覆盖完整3位字段、任意地址/offset、模式周期、带边界例外的编码代表及公共 shared operand 读取绑定。位证明使用高位代数消去、有限位比较与商余数推导，保持三项公理白名单。此项核对当前相对图案解释的代数，未独立认证 producer 布局、任意原始描述符合法性或硬件包含关系；不限制 base 为零、不改原 Kernel Pre/异步协议。当前检查状态见 validation.json。

[WGMMA canonical 坐标与单位](WGMMA_CANONICAL_LAYOUT.md)把固定 ISA 的八项 CuTe 坐标轴表与字节偏移实现逐项比较，量化任意坐标/步长，覆盖当前地址层的1/2/4字节元素；真实14位描述符步长以16字节单位接入同一公共地址函数。此项不新增 dtype 准入、不认证非零 base 硬件含义或 producer 布局，当前验证状态见 validation.json。

[16位乘法、移位和比较](INTEGER16.md)已建立规范化输入下的任意值对应：三种乘法模式保留各自目的宽度，移位保留完整u32计数与当前声明宽度上限，六种比较保留signed/unsigned次序；实际evalScalar写回连接及两个真实run的精度边界检查覆盖任意物理backing/输出规范化/Oracle。此项不改变运行语义或Kernel Pre，不认证未规范化输入的全部机器行为；当前验证状态见validation.json。

[顺序启动历史](SEQUENTIAL_HISTORY.md)现以统一 ExecutionContext.single/stream 接入同一 Consistent 和全部22项约束。原始候选不经局部一致性筛选；共同图保留实际身份、每事件布局及出生初始化。API 控制边只扩展 base，逐字节 cause 使用原 completion/proxy/Observation 公式并保留 tensormap 例外。源准入检查实际资源所有者、生命周期、持久地址身份和此前实际 Observer 导出；这些条件不是 Kernel Pre 或内存公理的替代。

[按启动协议上下文](PROTOCOL_CONTEXT.md)在同一共同图关系和 cause 上调用原五类检查器，保留全部内存和实际寄存器前缀。单启动定义和原证书保持不代表已有完整共同历史见证；仍需从真实 allocator/relocation 推出源准入，证明实际 Observation 地址局部性，并为多启动程序构造同一22项、Complete、输出与原 Pre 下非空洞性。可变 global tensor-map 门限保留，完整论文/硬件对应仍未认证。


## CTA barrier 显式计数与退出线程

[Barrier](../Common/PTX/MemoryModel/Protocols/Barrier.lean) 对显式计数选择无重复的本 CTA 启动线程集合，每名线程提供该 generation 的真实 arrival 或 ExitedBeforeGeneration 证据。退出证据不能制造 arrival 或同步边；全 CTA 显式计数的同步定理只为未获退出豁免的线程导出真实 barrierSW。无显式计数的既有就绪规则和全部异步协议保持。

对应规范为固定 [PTX9.4 §9.7.14.7 exit](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#control-flow-instructions-exit) 与 [§9.7.15.1 bar](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-bar)。[BarrierExitCount](../Tests/MemoryModel/BarrierExitCount.lean) 在32线程具体协议图中检查一名实际到达者、31名已退出者满足全部 CTA barrier 字段，并证明只计实际 arrival 的条件拒绝该例。该回归不提供完整解释器 Consistent/Complete 候选；整套 Kernel 与 MoE 重验是兼容性证据，不能替代退出计数、warp 粒度、aligned 收敛和代际复用的完整 ISA 对应。源码版本门限另由 [CTABarrier](../Tests/Frontend/CTABarrier.lean) 检查完整模块，包括不可达的显式 .cta 指令。

[Shuffle源lane及谓词](SHUFFLE_SELECTION.md)已对四种模式、任意32位控制字和所有lane证明与固定PTX伪代码的对应，包括显式范围检查不排除规范允许选择；实际evalShuffle谓词写入/query及同一CandidateConstraints见证中的值规则均已连接。保留成员/warp/generation条件，不增加内存SW、不固定任意Oracle答案；匹配协议和架构收敛的完整对应仍未认证，当前源码检查范围见validation.json。

[矩阵片段与实际来源](MATRIX_FRAGMENTS.md)已核对当前ldmatrix x1/x2/x4及两种transpose的每元素唯一接收lane/half、真实行地址供应者和成功evalLdMatrix读地址；MMA的A/B/C分段坐标已同原代数坐标比较并连接原乘加表达及真实匹配协议。复用既有覆盖/逆映射和执行证明，未改运行语义、访问分解、22项约束或原Kernel规约；完整dtype/粒度/收敛及硬件对应仍未认证，当前源码检查范围见validation.json。

[访问粒度](ACCESS_GRANULARITY.md)登记了已验证的关系级边界：相同字节载荷的弱访问合并，仍可能改变全局mixed-size保护与MemoryAxioms接受性。该例不构造完整PTX执行或否定原Kernel证书。规范明确区分weak bulk与relaxed.b128元素原子性；cp.async/weak bulk/TMA/矩阵的完整分解对应仍待逐指令核对，未据此修改运行语义或弱化已有协议。


[论文 full-CTA 协议对应](CTA_BARRIERS.md#论文-full-cta-规则的可检查对应) 使用直接实际事件表达，核对 arrival/return、严格早代退出豁免、SW 和公共规则；省略计数 return 的范围内双向等价。原资源界限与同次调用表示条件明确保留。实际 single/stream 的结论来自同一个 CandidateConstraints 见证，未另外选择匹配，也未省略其他21项。该比较不是 aligned/warp 级 ISA 或 UB-freedom 证明，原 named-count 额外协议保持。

[设备端 tensor-map 更新](TENSOR_MAP_UPDATES.md) 对已表示的global-address字段生成整个128B弱generic读写事件，并由实际操作数/Oracle、公共查址和写保护检查推导载荷与状态变化。它不满足原子isRMW，也不隐含proxy发布。原“小写入排除tensormap统一冲突”的推导现在显式限定无描述符更新的程序；原22项、Kernel Pre/Post和异步协议保留。实际可变描述符共同历史已有同一22项、源/资源/输入准入与 Consistent/Complete 联合见证；任意候选新鲜度、完整独立语义对应及原生位编码仍未认证。

[普通 release/acquire 模式对应](ORDINARY_FENCES.md#模式和通信链的独立表达) 已双向核对当前三类普通内存/fence模板的实际字段、完整虚拟位置/proxy及red排除条件，并组合独立split-facet RF/RMW通信。单启动与顺序历史的内存形状由实际事件推出，同一个统一见证给出原base闭包的同步边；不新增Pre/约束、不推断任意proxy可见性。完整异步/mbarrier模式、访问分解及ISA包含关系仍需独立核对，当前源码检查范围见validation.json。

[统一逐字节 proxy/cause 接入](ADDRESS_INDEXED_MEMORY.md#单启动和顺序历史共用的-cause-对应) 使用同一实际单启动/顺序历史见证的 base 与同步关系，对所有当前传播分支逐字节比较，并连接 split-facet RF/RMW 通信和完整条件内存记录。内存形状及 proxy-fence 来源由真实事件推出；保留 API 的 tensormap 例外、范围/alias/CTA/完成条件及原 mixed-size 保护，不新增 Pre，不把 cause 传递闭包化。完整协议和访问分解的独立对应仍未认证。

[ldmatrix/MMA完整匹配比较](MATRIX_FRAGMENTS.md#完整匹配记录与统一候选)已用实际控制事件分别双向比较原六项/五项协议字段，并连接同一single/stream候选。ldmatrix真实2B弱读取的宽度、对齐和shared归属已从成功执行推出；MMA逆向以任意实际片段构造输入矩阵，排除无法满足矩阵前提造成的空洞性。未增加内存同步、Pre或约束，未认证整行原子性、完整访问分解或ISA/硬件包含关系。

[TMA生产者与WGMMA读取的布局桥接](WGMMA_CANONICAL_LAYOUT.md#与实际-tma-生产者的匹配)已比较绝对/相对swizzle完整地址函数的相位条件，并对三种swizzled K-major满行布局连接实际TMA写入（含OOB）和同CTA实际half读取的完整footprint。Hopper原Pre下的真实issue已复用公共桥接核对两套A/B描述符。未增加Pre/约束、固定读取Oracle或从地址一致推出可见性；其他producer布局、原始描述符合法性及完整访问分解仍待核对。

[合法分配扩表基础](NATIVE_ALLOCATIONS.md#合法扩表与输入保持)已从真实分配表检查推导保留已有映射、整个实际输入初始化映像，以及成功标量load/store的完整状态；TwoThreadAdd实际host/device输入已恢复原Pre。额外视图仍做范围/位宽/兼容检查，不修改原Pre或22项约束。扩表可能启用原来失败的访问，除TwoThreadAdd/SimpleMegakernel/Elementwise/ScalarMatmul外的完整Kernel执行、全称Post及统一候选frame迁移仍待证明，未据正向成功保持宣称等价。

[TwoThreadAdd完整扩表证书](NATIVE_ALLOCATIONS.md#twothreadadd-的扩表完整证书)已从实际有限分配表和原生输入，保留整个初始化及原Pre，证明扩表统一Consistent/Complete下的全称原Post，并构造同一满足全部22项约束且Complete的候选。完整Observer域从实际检查结果生成，保留额外global字节和物理别名；原noMixed与读值来源均从实际程序推出。其他Kernel的任意扩表、通用重定位、驱动allocator和生命周期仍待完成；此项不提高完整模型/ISA/硬件认证等级。

[SimpleMegakernel完整扩表证书](NATIVE_ALLOCATIONS.md#simplemegakernel-的扩表完整证书)已从实际检查通过的有限表和原生参数/counter字节，保持整个初始化并独立推出原Pre；任意Oracle/步数的RMW/分支/错误状态保持。真实扩表图使用原coherence/atomicity等法则推出ticket0/1、counter=2及原全称Post；逐字节rank/co和所有额外Observer读源支持同一个原全部22项/Consistent/Complete联合见证。未将counter当作单写者，未新增Pre或约束。任意兼容扩表证书现覆盖TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul和MoERouting，其余四个及通用重定位/驱动来源/生命周期仍待完成。


[异步基础排序独立对照](ASYNC_ORDERING.md)已从真实issue/data/commit/wait事件比较issue→data、同一cp.async内部read→write和full/read-only组完成条件；有限集合card与原List计数对任意图相等。一个single/stream统一见证处理全部事件对并保留原API/output-cut/WGMMA fence/base闭包；异步对象控制不因该分支得到issue→data边，字节cause不被闭包化。访问分解、其他同步/协议与完整ISA包含关系仍待审核；未修改运行/22项约束或新增局部测试/见证。


[普通同步锚点](ORDINARY_ANCHORS.md)已将实际内存/普通fence的道德强判定与独立限定符、双方作用域、proxy及完整区间条件双向比较，覆盖四种端点组合。真实普通模式自行推出锚点范围；同一原22项single/stream见证同时连接逐分量通信、普通同步/base和完整SC顺序。未改变运行语义、Pre或约束；其他控制事件分类、完整访问分解及ISA包含关系仍未认证。


[16位普通算术对应](INTEGER16.md#普通二元一元运算与除零的对应)已覆盖当前全部10种二元运算和neg/abs/not，在输入规范化的静态profile范围内连接实际evalScalar及目的寄存器。除零保持任意同宽Oracle答案，signed除法/余数保留两种既有舍入与溢出回绕，输出掩码及生产者backing任意。未改运行语义、原Pre或22项约束；未规范化策略及完整机器包含关系仍待审核。

[mbarrier 同步条件](MBARRIER_SYNC.md)已独立展开实际 release/acquire 和双方作用域，与原阶段同步及实际完成范围双向比较；原协议条目推导共同物理对象和限定符合法性，同一 single/stream 的原22项见证连接实际 base。生命周期、阶段观察及复制可见性规则保持；完整协议、访问分解和 ISA 包含仍未认证。

[WGMMA寄存器与完成组](WGMMA_REGISTERS.md)已连接实际源码/动态时钟、寄存器保护、fence/wait和空组计数，并与同一原22项见证下的有条件矩阵结果双向比较。完整集体/shared/proxy协议和访问分解仍待审核。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。

[实际源码 Load Buffering](../Tests/Execution/LoadBuffering/README.md) 已建立与论文省略 NTA 相符的完整候选边界：初值x=y=0、两次依赖读取均为1、写入复制实际读值，原22项 Consistent/Complete、全部11项 EnabledMemoryLaws、全局noMixed及程序读取未taint同时成立；同一图有po∪rf环，SC-per-location保持。结论不认证硬件会产生该结果或完整ISA允许性，不增加NTA、不改实际cause或原Kernel规约。完整模型仍未完成，当前源码检查见validation.json。
