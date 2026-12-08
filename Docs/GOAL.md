# 当前 Goal 与执行顺序

应用 goal 保持 active。目标是独立完整复现 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1 的通用模型，并满足 [REQUIREMENTS](REQUIREMENTS.md)。当前 Kernel 证书不代替完整模型验收。

## 当前阶段：公共语义对应与实际跨启动接入

当前已接入所表示的 16 位精度策略，以及带PTX8.6/sm_90条件的普通acquire/release fence；继续内存/proxy逐定义审核，见 [INTEGER16](INTEGER16.md)、[ORDINARY_FENCES](ORDINARY_FENCES.md) 与 [NEXT_PHASE](NEXT_PHASE.md)。16位promoted算术已按静态PC独立控制三个16位数据输入及16位结果的规范化，保留wide32累加/结果、u32移位计数及显式cvt边界；完整机器/编译器对应仍待核对。保留 10 个独立 Kernel 的原 Pre 下全称正确性、同候选逐 Pre 联合非空洞性、Pre 可满足性及实际 MoE 三阶段组合；当前源码是否已通过以 [validation.json](../validation.json) 判定。

已有局部对应包括 SC 生成闭包与严格偏序范围、九类双向 proxy 路径、实际 async fence guard、普通向量分量来源，以及论文读源/读值条款的同见证双向表达。实际源码 Store Buffering 已有统一 Consistent/Complete 同一候选；这些独立语义检查不增加应用 Kernel 数量。

[顺序启动历史](SEQUENTIAL_HISTORY.md)现已保留未经局部一致性过滤的真实候选、原事件/地址上下文及可双向查回的共享编号，并证明实际相邻完成启动的API控制边。已连接原公共ExecutionGraph/ByteGraph：按每个事件的原启动映射，读写及历史来源与原启动完全对应；单启动图等于原图，历史来源继续受原ValueAgreement与mixed-size/taint保护约束。后继私有初始化、API/proxy完整cause及共同22项协议见证尚未组装，原可变global描述符准入限制保持；不新增端到端Kernel。

## 接下来的工作

当前扩展优先完成共同历史的初始化/地址解释、API与proxy因果接入和同一见证的完整协议组装，再开放可变global tensor-map；不能以条件图对应代替端到端一致性。

1. 保持当前受影响依赖、应用证书和全部项目定理审计的有效闭包；继续内存/proxy 语义审核，按来源闭包更新证据并同步发布。
2. 实际全运行宽度已消解通用 uniform-conflict 的 tensormap 形状义务；当前完整操作地址表达及保留字节覆盖的全部11项内存字段/原保护已双向对应；strong qualifier/作用域及逐字节coherence联合条款已核对；通信投影/RMW身份及原法则下red通信冗余已有对应；内存完整区间与物理位置/地址proxy联立条件已有实际图对应；继续非内存分类、独立完整通信及跨proxy/ISA基本协议、方向性proxy、隐式完成和其余访问分解。
3. 补齐论文必要指令形式、限定符和目标条件，继续核对 16 位物理策略与真实实现的对应。
4. 在 native 参数 buffer 及 TwoThreadAdd 原启动闭环的基础上，generic设备输入已逐线程/字节检查并接回TwoThreadAdd原规约；继续驱动relocation/窗口元数据来源、raw浮点字段、原生ABI/描述符与可变 tensor-map 跨启动缓存历史。
5. 根据实际证明依赖补共享引理；模型可靠后扩展自动化与成本测量。

全部异步成果保留，除核心错误、必要协议或真实依赖外不新增异步分支。完整模型、完整行为包含关系及作者源码身份仍未认证；已完成与未完成项见 [STATUS](STATUS.md)。

每 120 分钟汇报实际进度；Lean 仅在 hina 隔离环境运行，合计最多 20 CPU、200 GiB，每模块 1800 秒。默认合批修改与受影响检查，重要公共语义整合再扩大范围。

[普通 release/acquire 序列](ORDINARY_PATTERNS.md)已核对程序顺序内的 proxy/完整虚拟区间条件，以及与跨线程首末锚点双方作用域的区别；保留 alias 条件，未按物理地址直接放宽。普通 memory-anchor continuation 有双向表达，关系级回归检查别名、proxy、fence 与 reduction 边界。运行时、22项约束、原 Kernel PTX/Pre/Post 和异步协议保持。完整 Observation/完成协议对应仍待审核，当前检查状态见 validation.json。

[Observation 分量路径](OBSERVATION_PATHS.md)已将 strong RF 与同一真实 RMW 的 read→write 转接形成的无界有限路径，同当前 Observation 双向比较，并接到同一 CandidateConstraints/Consistent 与原普通/异步 SW；只使用既有无条件 rf 端点类型，不改内存公理的 mixed-size 保护。关系级回归区分 atom/red 内部转接、普通 load/store 无法转接及外端 moral-strength 不传递。其余原语/完整协议的独立规范对应仍未认证，当前验证状态见 validation.json。

[逐字节 causality 与通信分量](CAUSAL_COMMUNICATION.md)已将原正向 coherence/两项读取因果约束，同“因果写入可比较＋通信不能反向抵触 cause”联合双向比较；严格 co 和正向 coherence 还保证内部 FR 的操作投影保持，覆盖 morally-weak pair，无须 SC/moral-strength 前提。内部 RMW 读取与外部 READ/acquire 分类保持分离；同一 Consistent witness 保留原 mixed-size 保护。全部现代分类/访问分解和完整协议仍未认证，当前检查状态见 validation.json。

[WGMMA 非零 base 的相位核对](WGMMA_PATTERN_PHASE.md)覆盖完整3位字段、任意地址/offset、模式周期、带边界例外的编码代表及公共 shared operand 读取绑定。位证明使用高位代数消去、有限位比较与商余数推导，保持三项公理白名单。此项核对当前相对图案解释的代数，未独立认证 producer 布局、任意原始描述符合法性或硬件包含关系；不限制 base 为零、不改原 Kernel Pre/异步协议。当前检查状态见 validation.json。

[WGMMA canonical 坐标与单位](WGMMA_CANONICAL_LAYOUT.md)把固定 ISA 的八项 CuTe 坐标轴表与字节偏移实现逐项比较，量化任意坐标/步长，覆盖当前地址层的1/2/4字节元素；真实14位描述符步长以16字节单位接入同一公共地址函数。此项不新增 dtype 准入、不认证非零 base 硬件含义或 producer 布局，当前验证状态见 validation.json。

[16位乘法、移位和比较](INTEGER16.md)已建立规范化输入下的任意值对应：三种乘法模式保留各自目的宽度，移位保留完整u32计数与当前声明宽度上限，六种比较保留signed/unsigned次序；实际evalScalar写回连接及两个真实run的精度边界检查覆盖任意物理backing/输出规范化/Oracle。此项不改变运行语义或Kernel Pre，不认证未规范化输入的全部机器行为；当前验证状态见validation.json。

[按启动限定的协议上下文](PROTOCOL_CONTEXT.md)保留共同图的所有内存事件与全局编号，只有其他启动的非内存控制/集体记录被隐藏。原ByteGraph、内存端点po、race/noMixedSizeRace及两类taint保持，WGMMA继续使用共同图cause和真实寄存器前缀。全部当前Opcode/step/run及完整ObservedExecution的启动归属已建立来源桥，原五类集体证据无需新增Pre假设即可复用，历史po两端属于同一实际启动。完整跨启动初始化、API/proxy cause与共同22项组装仍未完成；原准入限制保持。

[事件地址上下文](EVENT_ADDRESS_CONTEXTS.md)已接入原公共图、读写/proxy/mbarrier端点和实际历史图。单启动仍是固定映射；原单映射冲突/uniform比较明确保留其表示前提，Observation物理地址转移不再静默假设异构映射相同。这些证明前提不加入Kernel Pre或22项约束。当前源码的全依赖与原证书复验以validation.json的pending/实际检查状态为准；后继初始化、物理生命周期和完整历史cause仍未完成。
