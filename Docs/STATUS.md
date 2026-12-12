# 已完成与未完成

本页区分统一模型接入、当前应用证书及语义对应。完整论文模型与完整 PTX 行为包含关系尚未认证，完成标志保持 false。当前源码的检查结果以 [validation.json](../validation.json) 为准；pending 标志为 true 时，不能把已发布版本的证据移用于开发中的源码。

## 当前文件组织

公共模型位于 [Common/PTX](../Common/PTX/README.md)，共享推导位于 [Common/Proof](../Common/Proof/README.md)；每个 Kernel 的源码、原规约与全部特化证明保持同目录。`Tests.lean` 是当前测试入口，`Audit.lean` 覆盖全部项目模块。架构、导航和当前职责见 [ARCHITECTURE](ARCHITECTURE.md)，后续项目计划统一见 [ROADMAP](ROADMAP.md)。文件移动不代表语义覆盖增加。

## 已完成

| 项目 | 当前结果 |
| --- | --- |
| 统一执行主线 | Program/Oracle/State/step/run、字节事件、统一 Consistent/Complete/observe 已用于全部当前 Kernel。Consistent 保留共同的 22 项约束与适用保护。 |
| 基础与应用证明 | 当前已验集合含 10 个独立 Kernel：原 Pre 下全称正确性、同一候选的逐 Pre 联合非空洞性、独立 Pre 实例；实际 MoE 三阶段另有证书。公共语义修改后须按当前源码重验。 |
| GPU 机制 | 当前已表示的 barrier/shuffle/proxy/cp.async/bulk/mbarrier/TMA/ldmatrix/MMA/WGMMA 接入统一执行图和协议；不代表所有指令形式及语义已认证。 |
| 入口与源码 | 固定入口字节直接读取，保留实际读取事件；PTX/AST、解码与启动配置有专项证明。可选 native buffer 入口保留整数/指针字节，转换 typed 有限浮点及显式 ABI 标注的 raw 结构体浮点字段，所给设备输入区域经原 layout 写入 I，未提供字节保留 base；可选generic设备入口按实际窗口检查每个线程/字节，拒绝遮蔽、歧义和参数别名，再复用原初始化/源码启动；TwoThreadAdd 从实际 host 参数及任意两组32位设备输入字节、SimpleMegakernel 从实际24字节 host 参数及四字节 counter 输入、Elementwise 从实际28字节参数及任意长度有限浮点 X、ScalarMatmul 从实际36字节参数及两块二维矩阵字节、MoERouting 从实际28字节参数及两块分数数组、AmpereTiledMatmul 从实际36字节参数及A行主序/B列主序binary16输入、MoECombine从实际32字节参数及两块行主序binary32矩阵、MoEExperts从实际60字节参数及路由/X/W0/W1输入、FlashAttention从实际48字节参数及Q/K/V输入并按Scale×log(2)解释原alpha后推导各自原 Pre，并与原启动、全称正确性、同候选逐 Pre 联合非空洞性和 Pre 可满足性证书对应，见 [NATIVE_PARAMETERS](NATIVE_PARAMETERS.md)。 |
| 内存对应 | SC 闭包表示与严格偏序见证范围、九类双向 proxy 路径、实际 async fence 的方向/CTA/空间 guard、普通向量分量来源、论文读源/读值条款的双向表达对应均已有局部证明。虚拟/物理冲突表示的形状与映射前提已由全部当前 Opcode 的真实检查推导，并贯穿任意 step/run、线程拼接和既有观察事件；实际完整图的冲突等价不再需要外加这些前提，见 [CONFLICT_CORRESPONDENCE](CONFLICT_CORRESPONDENCE.md)。Observation 链的完整区间/proxy/实际地址映射保持，以及最终实际 cause 两端确实访问所索引字节均已证明。race/taint 与操作投影已有一般单向比较；在实际无 proxyFence/mbarrier/asyncWait 的 generic 访存范围，统一大小 race 及两类 taint 已双向对应，并覆盖任意完成的 TwoThreadAdd 图。保留全部完成协议时，非 tensormap 统一大小因果转移/race 已对应；无描述符更新程序的实际 Opcode/step/run 事件宽度已推导统一冲突避开 tensormap，贯穿线程拼接和原观察事件；上述程序范围中的实际统一大小 race、两类 taint 及读源/读值/coherence-race 联合比较不再需要外部形状假设，显式保留 ProgramReadOnlyTensorMaps 分类，仍保留原 noMixedSizeRace guard。全部现有因果路线的无字节参数操作地址表达已双向对应，并连接实际 race/taint 与同一候选的三项联合约束，见[操作因果表达](OPERATION_CAUSALITY.md)。保留指定字节覆盖的 cause、任意大小 race/taint、原 mixed-size 保护及全部11项 memory 字段已[整组双向对应](ADDRESS_INDEXED_MEMORY.md)。单拷贝/RMW原子性及SC-per-location三条规范表达已有[双向条款比较](ISA_MEMORY_AXIOMS.md)，相对于既有端点/moral-strength/communication原语成立。strong qualifier/作用域及逐字节coherence四字段已有[联合比较](MEMORY_STRENGTH_COHERENCE.md)，保留实际候选、来源端点与原保护；通信分量投影/RMW内部FR及原法则下的red/Table20分类已[对应](COMMUNICATION_CORRESPONDENCE.md)，未替换SC约束。完整虚拟区间与物理起始位置/宽度、地址alias-proxy条件已有[联立比较](ALIAS_MEMORY_STRENGTH.md)，映射由实际运行推导；完整硬件布局与跨proxy协议仍待核对。任意字节投影的保护逆向、其余公理/基础原语和协议的独立 ISA 对应、范围受限发布及其他访问分解仍待审核。实际方向性 tensormap fence 的作用域/128字节范围 guard 已双向对应，并已证明全部实际运行的 proxy fence 来源/合法记录以及最终 generic→tensormap cause 必须经方向性路径、实际128字节 acquire 覆盖已证明；实际 proxy fence 不直接充当普通 acquire/release SW 锚点，见 [PROXY_FENCE_CORRESPONDENCE](PROXY_FENCE_CORRESPONDENCE.md)。 |
| 独立回归 | 实际源码 Store Buffering 已有统一 Consistent/Complete 同一候选；模型允许两次读取 0，同时不强加全局 SC。mixed-size 全局保护与局部 taint 边界另有关系级检查。 |
| 目标与精度 | ldmatrix 已区分 sm_75 全 lane 与 sm_80+ 地址供应者义务。16位静态精度策略、物理backing与类型化写回已接入；promoted算术的三个输入掩码及16位结果规范化可独立选择，wide32累加/结果和u32计数保持；真实 run 回归通过，完整机器对应仍未认证，见 [INTEGER16](INTEGER16.md)。 |
| 可信检查 | 当前依赖哈希、项目定理公理审计、来源固定与代表测试由验证记录给出；不把复用成功 artifact 记作重新编译。 |

正式 Kernel：AmpereTiledMatmul、Elementwise、FlashAttention、HopperMatmulParam、MoECombine、MoEExperts、MoERouting、ScalarMatmul、SimpleMegakernel、TwoThreadAdd。MoEPipeline 是实际组合，不计为第 11 个 Kernel。它们覆盖论文 7 类计算职责，不声称作者源码同一。

## 未完成及下一阶段顺序

| 优先级 | 实际工作与验收条件 |
| --- | --- |
| P1 | 固定布局 MoEPipeline 已在同一共同图完成原始数学输出的全称证明、原全部22项共同关系见证、同一候选 Consistent/Complete、逐 Pre 联合非空洞性及独立 Pre 可满足性。共同历史、原10 Kernel、九个原生输入桥与当前公共模型的整合已通过源码闭包和项目定理公理检查，保留阶段契约证书。MoE的五块外部原生输入与三次实际host参数也已连接同一原共同历史，显式保留Route/E0/E1/Y任意初值，不在内部重新初始化设备输入；IEEE/驱动及物理输出位编码未认证。继续cause、race/taint、proxy、完成与访问分解的剩余独立审核。 |
| P2 | 核对论文必需指令形式、限定符及目标条件；16位各输入/结果规范化已独立表示并接入，逐操作位位置/移位等策略及编译器行为包含关系仍未建立。 |
| P3 | native 参数和所给设备输入区域到原 I 已接入；TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、MoERouting、AmpereTiledMatmul、MoECombine、MoEExperts 和 FlashAttention 已从各自实际参数/设备字节推导原 Pre 并闭环原证书；Elementwise 覆盖有限浮点 X 和 alpha/beta，ScalarMatmul 覆盖运行时 M/N/K、A/B 行主序输入和 K=0，保留空数组及其原对齐/不重叠例外。其余 Kernel 的完整原生入口尚未迁移；generic设备输入窗口已按所给元数据逐线程/字节检查并闭环TwoThreadAdd原规约；继续驱动 relocation、窗口元数据来源、constant-bank、显式 raw 浮点字段说明与真实 host ABI 的对应及任意位重解释。 |
| P4 | global-address 描述符更新已接入公共 Opcode/step、实际128B弱读写事件与严格Hopper源准入，见 [TENSOR_MAP_UPDATES](TENSOR_MAP_UPDATES.md)。该global-address模式的实际更新/发布/消费历史已证明同一见证的完整22项组件约束与 Complete，见 [TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md)。实际源/资源接纳、输入交接、通用TMA源能力与同一 Consistent/Complete 联合非空洞性已连接。原inputImage下任意Consistent/Complete候选的描述符未taint、整体noMixed及无条件新鲜度已证明；完整功能输出已证明；原生编码及其他字段仍待完成。 |
| P5 | 可靠接口稳定后再推进证明自动化、独立基准和真实证明成本测量；共享引理按具体依赖开发。 |

PTX9.4 对混合大小原子额外保证与论文全局 mixed-size 保护策略的差异见 [ISA_MAPPING](ISA_MAPPING.md)。不能通过静默增加更强约束消除差异。作者源码及 81 个具体限定符形式清单未获得，不能因此免除独立覆盖核对。

## 项目要求验收对照

| §17 项 | 结论 | 证据与边界 |
| --- | --- | --- |
| 1–5 统一执行、Oracle、字节图、Consistent、Complete/Observer | 当前支持范围已接入 | Common/PTX 与全部当前 Kernel；完整语义覆盖仍待认证 |
| 6 论文及 NVIDIA 语义审核 | 部分完成 | PAPER_MAPPING、ISA_MAPPING、SEMANTIC_AUDIT；局部对应不代替整体包含关系 |
| 7 独立语义与回归测试 | 已有 | Tests；区分关系级、实际执行与完整候选 |
| 8 多类 Kernel 共用模型 | 当前集合已接入 | 10 个独立 Kernel、实际 MoE 组合 |
| 9–10 全称正确性及非空洞性 | 按当前源码证据验收 | 原 Pre、同候选逐 Pre 联合见证及独立 Pre 可满足性 |
| 11 无占位/自定义逻辑公理 | 按当前审计判定 | 源扫描与所有项目定理的公理审计 |
| 12 统一脚本复现 | 入口已实现 | scripts/check_all.sh 与 validation.json；脚本存在不等于完整执行通过 |
| 13 范围/抽象/假设 | 明确记录 | LIMITATIONS、TRUSTED_COMPUTING_BASE、INTEGER16 |
| 14 模型、引理、Kernel、自动化解耦 | 模型/共享证明物理分层，自动化未完成 | 模型不导入共享证明层；公共层不引用 Kernel；索引与导入边界由统一结构检查核对 |

## 收尾边界

公开树只保留当前实现、说明、固定来源和必要证据。开发检查点及失败阶段留在项目隔离目录，不发布为替代版本。已有异步实现、证明和测试全部保留；除核心错误、必要协议或实际依赖外不继续扩充该分支。整理和应用证书通过均不代表完整论文复现完成。

[普通 acquire/release fence](ORDINARY_FENCES.md) 已连接源码 module 的PTX8.6/sm_90检查、统一准入、真实公共执行事件和原release/acquire通信模式。单独两条fence不产生SW或SC；proxy tensormap保留自身PTX8.3条件。当前重验范围以validation.json为准，完整模型与硬件包含关系仍未认证。

[普通 release/acquire 序列](ORDINARY_PATTERNS.md)已核对程序顺序内的 proxy/完整虚拟区间条件，以及与跨线程首末锚点双方作用域的区别；保留 alias 条件，未按物理地址直接放宽。普通 memory-anchor continuation 有双向表达，关系级回归检查别名、proxy、fence 与 reduction 边界。运行时、22项约束、原 Kernel PTX/Pre/Post 和异步协议保持。完整 Observation/完成协议对应仍待审核，当前检查状态见 validation.json。

[Observation 分量路径](OBSERVATION_PATHS.md)已将 strong RF 与同一真实 RMW 的 read→write 转接形成的无界有限路径，同当前 Observation 双向比较，并接到同一 CandidateConstraints/Consistent 与原普通/异步 SW；只使用既有无条件 rf 端点类型，不改内存公理的 mixed-size 保护。关系级回归区分 atom/red 内部转接、普通 load/store 无法转接及外端 moral-strength 不传递。其余原语/完整协议的独立规范对应仍未认证，当前验证状态见 validation.json。

[逐字节 causality 与通信分量](CAUSAL_COMMUNICATION.md)已将原正向 coherence/两项读取因果约束，同“因果写入可比较＋通信不能反向抵触 cause”联合双向比较；严格 co 和正向 coherence 还保证内部 FR 的操作投影保持，覆盖 morally-weak pair，无须 SC/moral-strength 前提。内部 RMW 读取与外部 READ/acquire 分类保持分离；同一 Consistent witness 保留原 mixed-size 保护。全部现代分类/访问分解和完整协议仍未认证，当前检查状态见 validation.json。

[WGMMA 非零 base 的相位核对](WGMMA_PATTERN_PHASE.md)覆盖完整3位字段、任意地址/offset、模式周期、带边界例外的编码代表及公共 shared operand 读取绑定。位证明使用高位代数消去、有限位比较与商余数推导，保持三项公理白名单。此项核对当前相对图案解释的代数，未独立认证 producer 布局、任意原始描述符合法性或硬件包含关系；不限制 base 为零、不改原 Kernel Pre/异步协议。当前检查状态见 validation.json。

[WGMMA canonical 坐标与单位](WGMMA_CANONICAL_LAYOUT.md)把固定 ISA 的八项 CuTe 坐标轴表与字节偏移实现逐项比较，量化任意坐标/步长，覆盖当前地址层的1/2/4字节元素；真实14位描述符步长以16字节单位接入同一公共地址函数。此项不新增 dtype 准入、不认证非零 base 硬件含义或 producer 布局，当前验证状态见 validation.json。

[16位乘法、移位和比较](INTEGER16.md)已建立规范化输入下的任意值对应：三种乘法模式保留各自目的宽度，移位保留完整u32计数与当前声明宽度上限，六种比较保留signed/unsigned次序；实际evalScalar写回连接及两个真实run的精度边界检查覆盖任意物理backing/输出规范化/Oracle。此项不改变运行语义或Kernel Pre，不认证未规范化输入的全部机器行为；当前验证状态见validation.json。

[顺序启动历史](SEQUENTIAL_HISTORY.md)现统一到 `ExecutionContext.single/stream` 和同一 `Consistent`。单启动定义归约保持；流使用生命周期映射后的原公共图、实际 Observer 导出、源准入及全部22项约束。同一实际 API 边和论文逻辑输出 cut 进入 base；原同步/proxy 公式保留物理字节、proxy 与 tensormap 例外，避免中间 Observer 与后继写入产生表示性的 mixed-size race。按启动协议视图复用原五类检查器，WGMMA 使用共同 cause 和实际寄存器前缀。

[分配与初始化](SEQUENTIAL_INITIALIZATION.md) 的 NonCollapsing/Covers、所有者、私有/持久生命周期、按实际虚拟地址的持久身份及实际输入交接已成为源准入义务。固定布局 MoE 已从真实 arena/三阶段布局与直接交接推导七项源准入、统一流 Admitted、终端 Observer，以及同一共同图的原 Pre 下全称正确性和逐 Pre 联合非空洞性；原 Pre 可满足性独立证明。来源按每个 read 选择真实先行唯一 store，否则保留根/私有出生 W0，不把后继最新输入作为新初始化。上述证书已在当前公共模型下整合重验，依赖复用仅限有成功记录且传递源码完全相同的产物；真实 allocator/relocation 原生来源及其他可变 global tensor-map 字段/协议仍未认证；当前global-address实际历史的准入、全部22项和全称功能证书另见 TensorMapHistory。8/18→80 回归仍只表示初始化映射及交接，不能替代完整证书。

[事件地址上下文](EVENT_ADDRESS_CONTEXTS.md)继续保留各事件的真实地址解释；原冲突/统一大小比较不增加 Kernel Pre。完整论文及硬件语义仍未认证，实际通过范围见 validation.json。

[普通向量顺序](VECTOR_ORDERING.md)已从任意成功的实际 load/store 证明：任意时间先后枚举均可由排列回答实现，分量 po 恰等于所选次序，其他数据 query 及固定参数读取保持。运行语义、原 Kernel Pre/Post 和全部22项约束未改；不声称换序保持 Consistent，也不增加 sink/b128/其他 packed 形式准入。当前源码及公理检查通过范围见 validation.json，完整模型与硬件包含关系仍未完成。

[普通访存源码形式](MEMORY_SOURCE_FORMS.md)已连接状态空间在前的规范示例拼写，并对任意环境/操作数证明与既有拼写的完整解码结果相同。完整模块和非法形式检查保留；该解码扩展使用同一公共指令，原 Kernel PTX/Pre/Post、22项约束及异步协议保持。mov 的当前运行规则另见下文；完整模型与 ISA 对应仍未认证。

[符号字值与原始位传值](MACHINE_MOVES.md)使用同一公共 mov/store 路线。bit-sized mov 保留字宽匹配的符号浮点值；按浮点类型复制或保存的原始位模式按宽度检查并保留原始字节，标量和向量分量共用传值规则；声明宽度适配中的等宽浮点辅助分支保持一致，浮点 wrapper 尚未开放统一准入。类型化数据 Oracle 仍严格检查，固定参数直接读取、整向量对齐、查询次序、22项约束、原 Kernel PTX/Pre/Post 和全部异步协议保持。实际源码回归区分原始位模式与数学浮点值；selp 的原始字源码回归、符号字执行证明及当前整合检查均已通过；任意非零位模式的浮点数值解释及一般 raw 内存视图仍未完整接入。原10 Kernel、实际 MoE 组合和九个原生输入桥已按当前公共模型完成整合检查；标量源码和向量成功/对齐/查询回归通过，具体源码闭包和检查范围见 validation.json。完整模型未认证。

同宽符号浮点 raw 访存的公共编码、普通加载/存储、声明宽度适配、固定参数解码及真实源码执行已完成定向检查，见 [MACHINE_MOVES](MACHINE_MOVES.md)。本次扩展后的原10 Kernel、实际 MoE 组合及原生入口证书已按当前源码完成整合重验；当前源码完整检查状态以 validation.json 为准。数值/原子读取保持严格类型规则，raw 读取保留实际 Oracle 与逐字节一致性约束。完整模型、任意位数值解释和硬件包含关系仍未认证。

MoERouting 的实际 host/device 字节入口已完成定向证书：从原28字节参数及两块有限 binary32 分数数组推导原 Pre，包含空数组，并复用原全称正确性与同候选联合非空洞性；原生 Pre 可满足性独立证明。当前新入口的完整公共源码整合状态见 validation.json，[说明](NATIVE_PARAMETERS.md) 和 [记录](../References/moerouting-native-memory-check.json)。

AmpereTiledMatmul 的实际36字节host参数与A行主序/B列主序有限binary16数组现由本Kernel目录的四步原生桥连接原Pre、原全称正确性和同候选联合非空洞性；普通维度及K=0的原生Pre实例独立构造。原PTX/Pre/Post、公共模型及全部异步协议保持；当前整合状态见validation.json和[记录](../References/ampere-native-memory-check.json)。

[Shuffle源lane及谓词](SHUFFLE_SELECTION.md)已对四种模式、任意32位控制字和所有lane证明与固定PTX伪代码的对应，包括显式范围检查不排除规范允许选择；实际evalShuffle谓词写入/query及同一CandidateConstraints见证中的值规则均已连接。保留成员/warp/generation条件，不增加内存SW、不固定任意Oracle答案；匹配协议和架构收敛的完整对应仍未认证，当前源码检查范围见validation.json。

[矩阵片段与实际来源](MATRIX_FRAGMENTS.md)已核对当前ldmatrix x1/x2/x4及两种transpose的每元素唯一接收lane/half、真实行地址供应者和成功evalLdMatrix读地址；MMA的A/B/C分段坐标已同原代数坐标比较并连接原乘加表达及真实匹配协议。复用既有覆盖/逆映射和执行证明，未改运行语义、访问分解、22项约束或原Kernel规约；完整dtype/粒度/收敛及硬件对应仍未认证，当前源码检查范围见validation.json。

[访问粒度](ACCESS_GRANULARITY.md)登记了已验证的关系级边界：相同字节载荷的弱访问合并，仍可能改变全局mixed-size保护与MemoryAxioms接受性。该例不构造完整PTX执行或否定原Kernel证书。规范明确区分weak bulk与relaxed.b128元素原子性；cp.async/weak bulk/TMA/矩阵的完整分解对应仍待逐指令核对，未据此修改运行语义或弱化已有协议。

[Tensor-map 类型化 API 参数](TENSOR_MAP_ARGUMENTS.md) 已连接 Hopper 原 Pre 到 A/B 的原语义描述符，并检查无符号字段、Driver 枚举、布局及设备参数别名对齐。运行语义和原 Pre 保持；opaque 原生编码与实际驱动调用未认证；可变 global-address tensor-map 的实际两阶段发布已有单独完整证书，其他字段及发布模式仍待审核，原生输入证书数量保持九个。实际源码检查范围见 validation.json。

[跨启动 tensor-map 发布对应](PROXY_FENCE_CORRESPONDENCE.md#不同启动和实际共同历史) 已覆盖不同启动几何/布局、真实 API 边进入方向性发布路径、共同 cause 的必要 acquire 范围和原内存法则下的旧来源排除。此项不开放可变 global 描述符流准入，不改变公共运行语义或现有证书。实际global-address两阶段程序的端到端功能验证已另行完成；其他字段/模式仍待审核，当前检查范围见 validation.json。

[Observer 字节域对应](OBSERVER_DOMAIN.md) 核对任意别名下的全部已分配 global 物理像、唯一代表、实际附加读取事件及载荷、无重复和输出 framing；不要求布局单射。

[有限分配视图](NATIVE_ALLOCATIONS.md) 已覆盖十个现有独立 Kernel 的原布局及MoE顺序入口，其中九个连接实际host/device字节入口，Hopper连接原类型化描述符/参数映像。检查范围、地址位宽与重叠兼容性均由原条件推出；Ampere保留任意原grid的逐CTA shared视图，FlashAttention保留原Scale及空尺寸保护，Hopper保留参数global别名和原shared区域。原全称正确性、同候选联合非空洞性和独立Pre实例保持。真实驱动allocator/relocation、窗口来源、任意分配表的frame与跨启动生命周期、Hopper原生opaque编码仍未认证。

公开入口 `bash scripts/check_all.sh` 已在冻结的1985模块基线（提交 `51b0ea70`）从空项目缓存完整通过，实际退出码0：全部1985模块、39015项项目定理公理审计、24项前端源码回归及18项检查器/报告回归均通过。当前新增证明按受影响闭包与整项目公理审计验收，未将该基线冷运行冒记为新增证明的冷重放。运行语义、前端、原10 Kernel/Pre/Post、实际 MoE、共同22项约束及既有异步语义保持；完整模型和语义认证仍未完成。见 [实际冷检查证据](../References/cold-workflow-evidence.json)。

[访问粒度对应](ACCESS_GRANULARITY.md#relaxedb128-的实际事件对应) 已将任意成功 relaxed.b128 chunk 的实际事件分类为自然对齐16字节元素，保留真实scope与async proxy，并连接原公共强读写判断。单拷贝原子性仍要求原noMixedSizeRace和道德强冲突对；未将整个bulk视为原子，未认证weak复制的分解或全部ISA包含关系。运行语义、原Pre/PTX、22项约束及已有异步协议保持。新证明及完整公理Audit已通过；其他产物仅按成功且传递源码一致的记录复用。完整冷验证与当前扩展的范围见下文。

[论文 full-CTA 对应](CTA_BARRIERS.md#论文-full-cta-规则的可检查对应) 已双向核对实际 arrival/return、代际和严格早代退出豁免，以及原 barrierSW。省略计数 return 的范围内，直接事件协议与原 FullCTABarrierRules 双向等价；资源界限与同次调用表示条件明确保留。single/stream 结论使用同一个统一 CandidateConstraints 见证。显式计数额外协议保持，aligned/warp 级 ISA 和 UB-freedom 仍未认证。新模块与完整公理Audit已通过；其他产物仅按成功且传递源码一致的记录复用，完整冷验证与当前扩展的范围见下文。

[Shuffle 匹配协议对应](SHUFFLE_SELECTION.md#匹配协议的实际事件对应) 已将全部六项原匹配字段与直接实际事件表达双向比较，连接独立ISA源lane计算；每lane的offset/clamp和输入值保持独立，退出/非成员来源的原保护保留。single/stream使用同一个原CandidateConstraints见证。目标架构收敛、同一静态指令/调度及UB-freedom仍未认证。新模块及完整公理Audit已通过，其他产物仅按成功且传递源码一致的记录复用；完整冷验证与当前扩展的范围见下文。运行语义、原Pre/PTX/Post、22项约束和异步协议保持。


## 统一检查的实际通过范围

公开入口 `bash scripts/check_all.sh` 已在冻结的1985模块基线（提交 `51b0ea70`）从空项目缓存完整通过，实际退出码0：全部1985模块、39015项项目定理公理审计、24项前端源码回归及18项检查器/报告回归均通过。当前新增证明按受影响闭包与整项目公理审计验收，未将该基线冷运行冒记为新增证明的冷重放。运行语义、前端、原10 Kernel/Pre/Post、实际 MoE、共同22项约束及既有异步语义保持；完整模型和语义认证仍未完成。见 [实际冷检查证据](../References/cold-workflow-evidence.json)。

公开入口 `bash scripts/check_all.sh` 已在冻结的1985模块基线（提交 `51b0ea70`）从空项目缓存完整通过，实际退出码0：全部1985模块、39015项项目定理公理审计、24项前端源码回归及18项检查器/报告回归均通过。当前新增证明按受影响闭包与整项目公理审计验收，未将该基线冷运行冒记为新增证明的冷重放。运行语义、前端、原10 Kernel/Pre/Post、实际 MoE、共同22项约束及既有异步语义保持；完整模型和语义认证仍未完成。见 [实际冷检查证据](../References/cold-workflow-evidence.json)。

弱描述符更新在公共执行中使用有明确内部 phase 顺序的两个完整128B弱读写事件。实际共同历史的发布、完成协议、全部22项约束及同一 Consistent/Complete 联合见证已迁移；原因果法则在原 noMixed 适用保护下逐字节排除旧对象读取选择后续写入。压缩准备形状的[字节图边界](../Tests/Execution/TensorMapHistory/ReplacementSelfSourceProof.lean)仅说明表示义务，不是实际双事件执行或完整 Consistent 反例。任意完整候选的两次描述符读取已证明未taint；同一原见证的整体noMixed现已从实际访问推出，因此原inputImage下已无条件恢复旧/新map；实际传输预算16B已推出，TMA数据值、实际寄存器结果和全部已分配global输出均已证明；原 Kernel PTX/Pre/Post 和原22项约束保持。

[Shuffle 成员通信](SHUFFLE_SELECTION.md#从参与条件到真实来源) 已从原就绪、限定符及唯一性规则构造实际来源，不再把 peer 存在作为选值推导的额外前提。真实同代 peer 与严格早代退出豁免互斥；被 ISA 公式选中的未豁免成员提供实际输入。single/stream 保持同一统一见证。该结果未补齐 sm_6x 及以下的静态指令收敛与活动掩码调度，完整架构对应仍未认证；执行器、原 Kernel 规约及22项约束未修改。

[普通 release/acquire 模式对应](ORDINARY_FENCES.md#模式和通信链的独立表达) 已双向核对当前三类普通内存/fence模板的实际字段、完整虚拟位置/proxy及red排除条件，并组合独立split-facet RF/RMW通信。单启动与顺序历史的内存形状由实际事件推出，同一个统一见证给出原base闭包的同步边；不新增Pre/约束、不推断任意proxy可见性。完整异步/mbarrier模式、访问分解及ISA包含关系仍需独立核对，当前源码检查范围见validation.json。

[统一逐字节 proxy/cause 接入](ADDRESS_INDEXED_MEMORY.md#单启动和顺序历史共用的-cause-对应) 使用同一实际单启动/顺序历史见证的 base 与同步关系，对所有当前传播分支逐字节比较，并连接 split-facet RF/RMW 通信和完整条件内存记录。内存形状及 proxy-fence 来源由真实事件推出；保留 API 的 tensormap 例外、范围/alias/CTA/完成条件及原 mixed-size 保护，不新增 Pre，不把 cause 传递闭包化。完整协议和访问分解的独立对应仍未认证。

[ldmatrix/MMA完整匹配比较](MATRIX_FRAGMENTS.md#完整匹配记录与统一候选)已用实际控制事件分别双向比较原六项/五项协议字段，并连接同一single/stream候选。ldmatrix真实2B弱读取的宽度、对齐和shared归属已从成功执行推出；MMA逆向以任意实际片段构造输入矩阵，排除无法满足矩阵前提造成的空洞性。未增加内存同步、Pre或约束，未认证整行原子性、完整访问分解或ISA/硬件包含关系。

[TMA生产者与WGMMA读取的布局桥接](WGMMA_CANONICAL_LAYOUT.md#与实际-tma-生产者的匹配)已比较绝对/相对swizzle完整地址函数的相位条件，并对三种swizzled K-major满行布局连接实际TMA写入（含OOB）和同CTA实际half读取的完整footprint。Hopper原Pre下的真实issue已复用公共桥接核对两套A/B描述符。未增加Pre/约束、固定读取Oracle或从地址一致推出可见性；其他producer布局、原始描述符合法性及完整访问分解仍待核对。

[合法分配扩表基础](NATIVE_ALLOCATIONS.md#合法扩表与输入保持)已从真实分配表检查推导保留已有映射、整个实际输入初始化映像，以及成功标量load/store的完整状态；TwoThreadAdd实际host/device输入已恢复原Pre。额外视图仍做范围/位宽/兼容检查，不修改原Pre或22项约束。扩表可能启用原来失败的访问，除TwoThreadAdd/SimpleMegakernel/Elementwise外的完整Kernel执行、全称Post及统一候选frame迁移仍待证明，未据正向成功保持宣称等价。

[TwoThreadAdd完整扩表证书](NATIVE_ALLOCATIONS.md#twothreadadd-的扩表完整证书)已从实际有限分配表和原生输入，保留整个初始化及原Pre，证明扩表统一Consistent/Complete下的全称原Post，并构造同一满足全部22项约束且Complete的候选。完整Observer域从实际检查结果生成，保留额外global字节和物理别名；原noMixed与读值来源均从实际程序推出。其他Kernel的任意扩表、通用重定位、驱动allocator和生命周期仍待完成；此项不提高完整模型/ISA/硬件认证等级。

[SimpleMegakernel完整扩表证书](NATIVE_ALLOCATIONS.md#simplemegakernel-的扩表完整证书)已从实际检查通过的有限表和原生参数/counter字节，保持整个初始化并独立推出原Pre；任意Oracle/步数的RMW/分支/错误状态保持。真实扩表图使用原coherence/atomicity等法则推出ticket0/1、counter=2及原全称Post；逐字节rank/co和所有额外Observer读源支持同一个原全部22项/Consistent/Complete联合见证。未将counter当作单写者，未新增Pre或约束。任意兼容扩表证书现覆盖TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting和MoECombine，其余三个及通用重定位/驱动来源/生命周期仍待完成。


[异步基础排序独立对照](ASYNC_ORDERING.md)已从真实issue/data/commit/wait事件比较issue→data、同一cp.async内部read→write和full/read-only组完成条件；有限集合card与原List计数对任意图相等。一个single/stream统一见证处理全部事件对并保留原API/output-cut/WGMMA fence/base闭包；异步对象控制不因该分支得到issue→data边，字节cause不被闭包化。访问分解、其他同步/协议与完整ISA包含关系仍待审核；未修改运行/22项约束或新增局部测试/见证。


[可变描述符历史的任意写入来源](../Tests/Execution/TensorMapHistory/README.md#任意完整历史的写入来源)覆盖任意完整两阶段历史、Oracle、有限轮询和Observer输出：global写入仅为生产者事件5的真实128B对象更新，其他写入仅在消费者shared分配。完整物理写入分类现已接入整体noMixed证明；原输入图下的旧/新描述符已无条件恢复。TMA输入/输出数据值、实际R1/R2和全部已分配global输出均已证明，不选择期望Oracle或加强原Pre。


[任意历史的描述符读取](../Tests/Execution/TensorMapHistory/README.md#任意候选的描述符读取)从真实布局、唯一物理写入、内部po和完整128B定向发布推出两次读取未taint。原noMixed适用条件现已在同一原22项见证下从全部实际global/shared/API/Observer情况推出，因此原inputImage下旧/新对象的恢复不再需要额外条件。TMA数据值、实际R1/R2及全部已分配global输出均已证明。


[任意历史的控制匹配来源](../Tests/Execution/TensorMapHistory/README.md#任意候选的控制匹配来源)已连接原run的全部初始化/到达/未知字节数complete-tx/任意有限失败轮询/成功wait/失效事件，与同一原Consistent见证的实际对象历史和apply状态转移。对象仅为真实shared6:128，匹配历史是源控制投影的排列，其他对象历史为空；没有固定异步完成位置或phase。实际map.transferBytes=16及完成先于成功等待已由原协议推出；实际完成可见性与整体noMixed已接入，最终数据值、实际R1/R2和全部已分配global输出均已证明，未新增程序、Observer输出/存在性证明或修改原协议。


[实际控制预算](../Tests/Execution/TensorMapHistory/README.md#从实际协议推出完成预算)已从同一原匹配见证、programOrder、真实等待区间和有符号计数转移，推出所有实际complete-tx及其中map的传输量为16B，且完成先于成功等待。完成先于或后于arrive两种顺序均保留，不新增Pre/期望Oracle/noMixed条件，不改变原协议。实际完成观察、共同生命周期和shared读写cause已接入；整体noMixed现已由全部global/shared/API/Observer情况推出，该实际历史的端到端功能输出已证明；完整论文模型仍未认证。


[实际完成观察与 shared 竞争](../Tests/Execution/TensorMapHistory/README.md#任意候选的完成观察与-shared-竞争)已在任意完整候选、同一原22项见证下接入：完成 primary/成功 wait phase及共同生命周期、真实 issue 来源、release.cluster/acquire 作用域、全部 shared 写入的完成 acquire、全部 shared load 的后继 po，以及同物理字节的非传递 bulk-completion cause。实际 shared 读写无 race；写写由同一次实际 map 的宽度/自然对齐推出 uniform size。因此 shared 分配的 race 适用义务已完成。global/API/Observer 全部竞争情况及整体noMixed现已接入；TMA输入值、实际R1/R2及全部已分配global输出均已证明。没有新增程序、Observer/存在性见证、Pre 或模型约束。

[整体内存保护与无条件新鲜度](../Tests/Execution/TensorMapHistory/README.md#整体内存保护与无条件新鲜度)已覆盖任意完整两阶段历史：global读取清单包括生产者/消费者完整描述符、真实TMA数据读取及两个实际Observer域；真实API完成排除数据/Observer读写race，描述符128B访问保持uniform，shared竞争由实际完成协议及同一次map的宽度/对齐处理。所有真实写字节仅落在descriptor或消费者shared分配，因而整体原noMixedSizeRace成立。原inputImage加原Consistent/Complete即可在同一见证中恢复oldMap/newMap；没有新增Pre、内存保护或期望Oracle。该历史最终数据值、实际R1/R2及全部已分配global输出已证明；其他必要模型/ISA与原生接口对应仍未完成。


[可变描述符历史的完整功能证明](../Tests/Execution/TensorMapHistory/README.md#完整功能正确性与原有见证复用)已闭环：原inputImage的任意两个64位输入、任意原Consistent/Complete实际历史，都推出消费者全部实际线程的R1/R2及最终M全部160个已分配global字节的正确值。证明保留实际Oracle/有限失败轮询/完整Observer域，使用同一原22项见证；TMA输入从同一W0推出，真实数据效果、完成cause、shared读取、整数编码注入性和实际终端Observer逐步连接。既有完整Consistent/Complete候选直接复用于逐输入联合非空洞性，没有新增测试程序、Oracle/Observer候选、Pre或模型约束。该具体历史的完整功能证书不代表通用PTX模型、全部ISA形式、其他描述符字段或原生opaque编码已经完成。


[普通同步锚点](ORDINARY_ANCHORS.md)已将实际内存/普通fence的道德强判定与独立限定符、双方作用域、proxy及完整区间条件双向比较，覆盖四种端点组合。真实普通模式自行推出锚点范围；同一原22项single/stream见证同时连接逐分量通信、普通同步/base和完整SC顺序。未改变运行语义、Pre或约束；其他控制事件分类、完整访问分解及ISA包含关系仍未认证。


[16位普通算术对应](INTEGER16.md#普通二元一元运算与除零的对应)已覆盖当前全部10种二元运算和neg/abs/not，在输入规范化的静态profile范围内连接实际evalScalar及目的寄存器。除零保持任意同宽Oracle答案，signed除法/余数保留两种既有舍入与溢出回绕，输出掩码及生产者backing任意。未改运行语义、原Pre或22项约束；未规范化策略及完整机器包含关系仍待审核。

[普通消息传递回归](../Tests/Execution/MessagePassing/README.md)已从实际 PTX 的完整源码启动证明 `Consistent ∧ Complete ∧ flag=1 → data=42`，并给出同一22项约束下包含实际发布的联合非空洞性。任意 Oracle、有限步数及实际 Observer 域被量化，noMixed 与 untaint 由公共规则推导；应用 Kernel 数量仍为10，完整论文对应仍未认证。

公开入口 `bash scripts/check_all.sh` 已在冻结的1985模块基线（提交 `51b0ea70`）从空项目缓存完整通过，实际退出码0：全部1985模块、39015项项目定理公理审计、24项前端源码回归及18项检查器/报告回归均通过。当前新增证明按受影响闭包与整项目公理审计验收，未将该基线冷运行冒记为新增证明的冷重放。运行语义、前端、原10 Kernel/Pre/Post、实际 MoE、共同22项约束及既有异步语义保持；完整模型和语义认证仍未完成。见 [实际冷检查证据](../References/cold-workflow-evidence.json)。

[Elementwise完整扩表证书](NATIVE_ALLOCATIONS.md#elementwise-的扩表完整证书) 已保留原 Pre/Post、N=0、任意合法兼容额外视图和完整实际 Observer 域。任意 Oracle/有限步数的完整运行对应、真实图上的 noMixed/输入未 taint、全称 Post、同候选全部22项 Consistent/Complete，以及独立实际初始化 Pre 实例已接入。扩表证书现覆盖七个 Kernel；原10 Kernel 与实际 MoE 组合证书仍使用同一公共模型。其余三个的扩表迁移和完整语义对应仍未完成。

[MN-major生产者布局](WGMMA_CANONICAL_LAYOUT.md#mn-major物理生产者坐标交换) 已核对满swizzle行宽、MN在行内的实际TMA坐标交换、字节地址与WGMMA转置读取足迹，保留任意k/leading、真实in-bounds/OOB写入及独立Oracle；没有新增Pre、运行语义或异步程序。任意LBO/SBO及MN/K双外层的八行原子块现另由 [完整实际TMA块对应](WGMMA_CANONICAL_LAYOUT.md#mn-major任意-leadingstride-的双外层分块) 连接；部分行宽、其他生产者布局和独立硬件对应仍待审核。

[mbarrier 同步条件](MBARRIER_SYNC.md)已独立展开实际 release/acquire 和双方作用域，与原阶段同步及实际完成范围双向比较；原协议条目推导共同物理对象和限定符合法性，同一 single/stream 的原22项见证连接实际 base。生命周期、阶段观察及复制可见性规则保持；完整协议、访问分解和 ISA 包含仍未认证。

[WGMMA 片段与矩阵结果](MATRIX_FRAGMENTS.md#wgmma片段坐标与有条件的矩阵结果)已量化全部当前N形状，比较A/f32累加器分段坐标，并从实际输入构造三块矩阵，双向对应原带符号乘加结果；同一原22项 single/stream 见证保留全部实际同步条件。B仅为shared读取的逻辑分工；完整协议、访问分解与硬件包含仍未认证。

[WGMMA 寄存器前缀与完成组](WGMMA_REGISTERS.md)已比较真实run/tick访问、A/累加器保护、同形状累加链例外、首个提交及包含空组的完成计数，并连接同一原22项single/stream见证的有条件矩阵结果。实际fetch/足迹和动态指令编号已连接；集体匹配、完整shared/proxy协议、访问分解和硬件包含仍待审核。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。

Ampere 的任意合法兼容扩表已完成原 Pre 下全称原矩阵积 Post、逐 Pre 同候选全部22项 Consistent/Complete 联合非空洞性及独立实际初始化 Pre 构造。完整 Observer 域从实际检查通过的有限分配表生成，保留额外 global 视图和指向已写 shared backing 的物理别名。联合候选复用实际 Oracle/步数，观察字节从实际写入选源；原11项 EnabledMemoryLaws 和全部非内存协议在同一见证上证明，没有增加 Pre、投影旧 Consistent 或削弱异步语义。完整扩表证书现覆盖 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting、MoECombine 七个；其余三个、通用重定位、驱动来源、生命周期和完整论文/ISA 对应仍待完成。 证明文件与边界见 [AMPERE_ALLOCATION_FRAME](AMPERE_ALLOCATION_FRAME.md)。

MoERouting 已从任意原 Pre 完成兼容扩表下的全称路由 Post、同一候选全部22项 Consistent/Complete 联合非空洞性及独立原生初始化 Pre 构造。任意 Oracle/有限步数的完整状态、错误类型 fault、inactive 提前退出和 N=0 保持；两次实际 score 读取由原内存法则确定，真实 route store 经完成同步确定最终 Observer。完整域保留新 global 视图、参数物理别名、额外字节和输出尾部；九块 arena 缓冲区中未提供的字节保持任意初值。完整扩表证书现为七个；其余三个、通用重定位、驱动来源、生命周期和完整论文/ISA 语义对应仍未完成。 证明流程与源码见 [NATIVE_ALLOCATIONS](NATIVE_ALLOCATIONS.md#moerouting-的扩表完整证书)。

[实际源码 Load Buffering](../Tests/Execution/LoadBuffering/README.md) 已建立与论文省略 NTA 相符的完整候选边界：初值x=y=0、两次依赖读取均为1、写入复制实际读值，原22项 Consistent/Complete、全部11项 EnabledMemoryLaws、全局noMixed及程序读取未taint同时成立；同一图有po∪rf环，SC-per-location保持。结论不认证硬件会产生该结果或完整ISA允许性，不增加NTA、不改实际cause或原Kernel规约。完整模型仍未完成，当前源码检查见validation.json。

[16位提升移位](INTEGER16.md#提升后移位的两种计数边界)新增每静态PC固定的名义16位/完整32位计数选择，接入同一evalScalar。独立逐位规范覆盖任意32位物理字、u32计数、左右移和符号填充；规范化输入的原名义结果对应已扩展到两种选择。大计数的真实统一run回归区分65534/32767/0，并保留退出和零查询。原Kernel Pre/PTX/Post、22项及异步语义保持；本项不认证全部机器选择或硬件包含，公共语义变更后的重验状态见validation.json。

[MoECombine 完整扩表证书](NATIVE_ALLOCATIONS.md#moecombine-的扩表完整证书)已完成原 Pre 下全称加法 Post、同一完整候选的全部22项 Consistent/Complete 联合非空洞性及独立原生零输入 Pre。实际运行保持任意 Oracle、有限步数、错误类型 fault 与行列越界退出；完整新 Observer 域保留所有兼容视图、参数别名和未写输出尾部。九块 arena 未提供字节保持任意初值。现有完整扩表证书为七个；FlashAttention、HopperMatmulParam、MoEExperts 三个及通用重定位、驱动来源、生命周期、完整论文/ISA 语义对应仍待完成。
