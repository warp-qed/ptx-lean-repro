# 项目目标与后续路线

最终目标是 [REQUIREMENTS](REQUIREMENTS.md) 所要求的独立、通用、可复用且语义可靠的完整论文 PTX 模型。10 个独立 Kernel 和实际 MoE 三阶段组合是当前应用基础，不能代替完整模型验收。项目状态以本公开仓库的源码及验证记录为准。

## 当前基础

当前支持范围使用同一个解释器、字节事件图、22 项 CandidateConstraints、Consistent、Complete 和 Observer。固定入口参数直接读取，普通数据与集体答案使用 Oracle 和公共协议约束。已验集合中的 Kernel 保留原始 Pre/Post，并分别提供全称正确性、同候选的逐 Pre 联合非空洞性及 Pre 可满足性。

公共模型、使用侧共享推导和具体 Kernel 已按实际依赖分层；导航、导入边界和证据绑定由检查脚本核对。当前源码的通过范围以 [validation.json](../validation.json) 为准。目录整理及构建通过不提高语义认证等级。

## 实施顺序与验收条件

1. **共同历史的初始化和分配生命周期。** 每个历史事件已保留所属启动的地址映射；分配生命周期、出生初始化及公共图组件见 SEQUENTIAL_INITIALIZATION。源准入已明确所有者、私有/持久生命周期、持久地址身份和真实 Observer 交接；实际 MoE 的九缓冲区 arena、各启动参数区及真实交接已推出全部源准入和统一流 Admitted；真实 allocator / relocation 的原生来源仍待建立。初始化遵循 ISA 的假想 W0，不用普通 store 代替；不能通过加强原 Kernel Pre 掩盖缺口。
2. **共同历史整合与通用扩展。** 固定布局 MoEPipeline 已在同一共同图完成原 InitialSpec 下的全称正确性、同候选全部22项/Consistent/Complete、逐 Pre 联合非空洞性及原 Pre 可满足性。新增共同图证书、原10 Kernel 及原阶段证书已与当前公共模型整合重验；后续推进真实 allocator/relocation 和其他必要历史。保留原 mixed-size/taint 保护、原 PTX/Pre/Post 与全部异步协议；可变 global-address tensor-map 历史已有实际源/资源准入和同一 Consistent/Complete 联合见证；原inputImage下任意Consistent/Complete候选的描述符未taint、整体noMixed与无条件新鲜度已证明；完整功能输出已证明；其他字段仍待审核。
3. **论文必要机制的独立语义审核。** mov/store 与 selp 的原始字传递共用复制兼容性检查，按当前源码完成整合验收；保留数据 Oracle 的独立严格检查。继续 cause、race/taint、范围受限发布、访问分解、指令形式、限定符和目标条件的核对。现有局部等价、16位规范化、WGMMA 坐标/相位证明不代替完整机器行为包含关系、producer 布局或真实精度认证。
4. **原生入口和描述符。** TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、MoERouting、AmpereTiledMatmul、MoECombine、MoEExperts 与 FlashAttention 已有从实际参数/设备字节推导原 Pre 的闭环；Elementwise 覆盖有限浮点参数和任意长度 X，ScalarMatmul 覆盖运行时 M/N/K、两块行主序输入及 K=0，均保留空数组；MoERouting处理两块分数数组，Ampere处理A行主序/B列主序binary16及K=0；MoECombine处理两块N×H行主序binary32矩阵，MoEExperts处理0/1整数路由与X/W0/W1行主序矩阵，FlashAttention处理实际Scale和Q/K/V并保持原alpha=Scale×log(2)约定。MoE五块外部原生输入和三次host参数已连接原共同SAME22历史，内部不重跑设备输入初始化；其余Kernel、relocation、窗口元数据、constant-bank、任意位重解释、原生tensor-map编码及设备更新的其余字段及其他完整发布消费模式仍需接入（当前两阶段global-address模式的功能闭环已完成）。
5. **模型可靠后推进证明自动化和成本基准。** 共享引理按实际依赖补充。保留全部异步实现、证明和测试；只因核心错误、必要协议或实际阶段依赖扩充。

每一步都要给出真实源码、量化范围、相关检查和明确剩余义务。不能以新增定理或文件数量替代接入程度和端到端验证。

## 范围与优先级

论文 §5.1 将任意浮点位重解释及 ld.f32→st.b32 往返列为限制。同宽符号 raw 访存是本项目额外扩展；完成当前整合后保留实现及证据，不继续将 IEEE 位解释、较宽符号截断等论文外扩展作为前置工作。后续优先完成论文必要机制的独立对应、原生输入与描述符接口中仍影响端到端证书的实际缺口，以及 REQUIREMENTS 的逐项验收。硬件和编译器正确性、UB-freedom、数值误差与终止性继续按明确的外部假设或范围边界记录。

## 检查与发布边界

已发布证据来自项目隔离环境；维护验证的资源上限为合计20 CPU、200 GiB，每模块1800秒。通常检查受影响依赖；模块身份或公共语义大范围变更时，重新检查完整闭包。产物复用必须有成功记录和完全相同的传递源码。

完整模型、完整 PTX/硬件行为包含关系及作者源码身份仍未认证。实际缺口见 [STATUS](STATUS.md)，逐项验收见 [requirements-audit.json](../References/requirements-audit.json)。公开访问入口为 warp-qed/ptx-lean-repro；发布操作见维护说明，开发检查点不进入当前公开文件树。

Hopper 的类型化 CUDA tiled2D 参数已在原 Pre 下连接原 aMap/bMap，见 [TENSOR_MAP_ARGUMENTS](TENSOR_MAP_ARGUMENTS.md)。其原生 opaque 编码、其他设备更新字段及其他发布消费模式仍属于第4项待完成范围；当前global-address两阶段实际历史已另有全称功能和逐输入联合非空洞性证书，不能以类型化参数接口代替该历史证明。

共同历史的可变 tensor-map 后续工作可复用 [SequentialTensorMapPublicationRules](../Common/Proof/Composition/SequentialTensorMapPublicationRules.lean)：不同启动环境的真实 fence 记录、实际 API 发布链和共同 cause 必要范围已接通。真实更新/读取程序已在同一共同图证明全部22项组件约束及 Complete，见 [TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md)。实际源/资源准入、输入交接和统一 Consistent/Complete 联合非空洞性已连接；接纳采用已证明的任意TMA调用源能力。原inputImage下任意Consistent/Complete候选的新鲜度及完整功能输出已证明；后续回到其他必要机制和描述符字段审核，该结论仍限定于已列实际global-address历史。

[有限分配视图](NATIVE_ALLOCATIONS.md) 已对十个现有独立 Kernel 及MoE顺序入口检查并构造原布局：九个实际host/device字节入口、Hopper原类型化参数映像分别连接原证书。逐CTA shared、动态空尺寸例外和参数别名保持。TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul和MoERouting已在原Pre下完成任意合法兼容扩表的实际初始化、全称Post和同候选联合非空洞性；下一步推进其他Kernel的任意扩表及通用重定位传递、真实驱动元数据及跨启动生命周期；Hopper原生opaque描述符编码仍未完成。此项不等于完整原生接口或完整模型认证。

公开入口 `bash scripts/check_all.sh` 已在冻结的1985模块基线（提交 `51b0ea70`）从空项目缓存完整通过，实际退出码0：全部1985模块、39015项项目定理公理审计、24项前端源码回归及18项检查器/报告回归均通过。当前新增证明按受影响闭包与整项目公理审计验收，未将该基线冷运行冒记为新增证明的冷重放。运行语义、前端、原10 Kernel/Pre/Post、实际 MoE、共同22项约束及既有异步语义保持；完整模型和语义认证仍未完成。见 [实际冷检查证据](../References/cold-workflow-evidence.json)。

[global-address 设备更新](TENSOR_MAP_UPDATES.md) 已接入公共执行和严格Hopper源准入，保留整个128B弱读写分量；旧宽度投影显式限定为无更新程序。真实更新/发布/消费历史已连接同候选22项组件约束与 Complete；实际源/资源/输入交接接纳和通用源能力已连接为同一 Consistent/Complete。原inputImage下任意Consistent/Complete候选的描述符未taint、整体noMixed和无条件新鲜度已证明；该实际历史的端到端功能输出已证明，不限定期望Oracle或改变内存保护。

弱描述符更新在公共执行中使用有明确内部 phase 顺序的两个完整128B弱读写事件。实际共同历史的发布、完成协议、全部22项约束及同一 Consistent/Complete 联合见证已迁移；原因果法则在原 noMixed 适用保护下逐字节排除旧对象读取选择后续写入。压缩准备形状的[字节图边界](../Tests/Execution/TensorMapHistory/ReplacementSelfSourceProof.lean)仅说明表示义务，不是实际双事件执行或完整 Consistent 反例。任意完整候选的两次描述符读取已证明未taint；同一原见证的整体noMixed现已从实际访问推出，因此原inputImage下已无条件恢复旧/新map；实际传输预算16B已推出，TMA数据值、实际寄存器结果和全部已分配global输出均已证明；原 Kernel PTX/Pre/Post 和原22项约束保持。


异步三个基础排序分支已有独立原始事件/有限组计数表达，并连接同一single/stream见证及原base闭包，见[ASYNC_ORDERING](ASYNC_ORDERING.md)。后续继续逐指令访问分解、其他必要同步/协议和完整论文对应，保留原mixed-size/proxy保护；不将这项排序比较计作完整async/硬件认证。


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

[mbarrier 同步条件](MBARRIER_SYNC.md)已独立展开实际 release/acquire 和双方作用域，与原阶段同步及实际完成范围双向比较；原协议条目推导共同物理对象和限定符合法性，同一 single/stream 的原22项见证连接实际 base。生命周期、阶段观察及复制可见性规则保持；完整协议、访问分解和 ISA 包含仍未认证。

[WGMMA 片段与矩阵结果](MATRIX_FRAGMENTS.md#wgmma片段坐标与有条件的矩阵结果)已量化全部当前N形状，比较A/f32累加器分段坐标，并从实际输入构造三块矩阵，双向对应原带符号乘加结果；同一原22项 single/stream 见证保留全部实际同步条件。B仅为shared读取的逻辑分工；完整协议、访问分解与硬件包含仍未认证。

[WGMMA 寄存器前缀与完成组](WGMMA_REGISTERS.md)已比较真实run/tick访问、A/累加器保护、同形状累加链例外、首个提交及包含空组的完成计数，并连接同一原22项single/stream见证的有条件矩阵结果。实际fetch/足迹和动态指令编号已连接；集体匹配、完整shared/proxy协议、访问分解和硬件包含仍待审核。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。

Ampere 的完整扩大 Observer 域已有真实完成因果关系及双向无竞争；实际 shared 写入的 CTA/K 迭代/A/B 身份、copy 区间和真实 wait_group 0 也已连接。实际 shared 读来源、稀疏 barrier 匹配、copy/ldmatrix 逐字节顺序及完整图 mixed-size guard 已建立，原内存法则已启用。实际读取、MMA 分组、完整 K 累加与四条真实 store 的矩阵积 payload 已证明；最终 Observer 的 Post、同候选逐Pre联合非空洞性和独立扩表 Pre 实例均已完成，完整证书见下段。

Ampere 的任意合法兼容扩表已完成原 Pre 下全称原矩阵积 Post、逐 Pre 同候选全部22项 Consistent/Complete 联合非空洞性及独立实际初始化 Pre 构造。完整 Observer 域从实际检查通过的有限分配表生成，保留额外 global 视图和指向已写 shared backing 的物理别名。联合候选复用实际 Oracle/步数，观察字节从实际写入选源；原11项 EnabledMemoryLaws 和全部非内存协议在同一见证上证明，没有增加 Pre、投影旧 Consistent 或削弱异步语义。完整扩表证书现覆盖 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting、MoECombine 七个；其余三个、通用重定位、驱动来源、生命周期和完整论文/ISA 对应仍待完成。 证明文件与边界见 [AMPERE_ALLOCATION_FRAME](AMPERE_ALLOCATION_FRAME.md)。

MoERouting 已从任意原 Pre 完成兼容扩表下的全称路由 Post、同一候选全部22项 Consistent/Complete 联合非空洞性及独立原生初始化 Pre 构造。任意 Oracle/有限步数的完整状态、错误类型 fault、inactive 提前退出和 N=0 保持；两次实际 score 读取由原内存法则确定，真实 route store 经完成同步确定最终 Observer。完整域保留新 global 视图、参数物理别名、额外字节和输出尾部；九块 arena 缓冲区中未提供的字节保持任意初值。完整扩表证书现为七个；其余三个、通用重定位、驱动来源、生命周期和完整论文/ISA 语义对应仍未完成。 证明流程与源码见 [NATIVE_ALLOCATIONS](NATIVE_ALLOCATIONS.md#moerouting-的扩表完整证书)。

[16位提升移位](INTEGER16.md#提升后移位的两种计数边界)已补充静态16/32位计数边界并接入同一evalScalar，逐位规范覆盖任意物理字与u32计数；规范化输入的原名义结果对应保持。原10个Kernel、MoE、七个扩表证书和异步证明的当前重验状态见validation.json。此项扩充保守机器选择，不认证全部编译器/机器行为；后续继续其他必要指令、访问分解、描述符与原生接口义务。

[MoECombine 完整扩表证书](NATIVE_ALLOCATIONS.md#moecombine-的扩表完整证书)已完成原 Pre 下全称加法 Post、同一完整候选的全部22项 Consistent/Complete 联合非空洞性及独立原生零输入 Pre。实际运行保持任意 Oracle、有限步数、错误类型 fault 与行列越界退出；完整新 Observer 域保留所有兼容视图、参数别名和未写输出尾部。九块 arena 未提供字节保持任意初值。现有完整扩表证书为七个；FlashAttention、HopperMatmulParam、MoEExperts 三个及通用重定位、驱动来源、生命周期、完整论文/ISA 语义对应仍待完成。
