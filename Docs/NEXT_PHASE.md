# 下一阶段目标

最终目标仍是 [REQUIREMENTS](REQUIREMENTS.md) 的独立、通用、可复用且语义可靠的完整论文模型。当前正式集合为 10 个独立 Kernel 与实际 MoE 三阶段组合，数量和原规约均保持。

## 已验证的精度接入

静态 PC 精度策略和物理 backing 已连接公共解释器、标量消费者及类型化访存写回。[Integer16](../Tests/Execution/Integer16.lean) 的真实 run 回归已通过。相同原 Pre/Post 下的受影响依赖、10 个应用证书及实际 MoE 组合已通过本批重验；检查状态见 [validation.json](../validation.json)，具体范围见 [INTEGER16](INTEGER16.md)。

当前受影响证明与同一源码的全部项目定理审计已通过；10 个原规约证书、实际 MoE 组合及来源闭包哈希保持。检查采用成功记录与完全相同传递来源闭包复用，没有重新进行完整冷编译。完整机器精度对应保持未完成，不据局部回归宣称全部 16 位 PTX 支持。

## 后续实施顺序

1. 继续逐定义审核内存的 cause、mixed-size race/taint 与适用条件；已有读值双向表达、SC 范围、Store Buffering 完整候选及普通标量实际事件的[冲突表示对应](CONFLICT_CORRESPONDENCE.md)为证据基础；race/taint 与显式操作投影的单向比较及非等价关系级边界已检查；全部当前 Opcode 的实际合法性/映射已贯穿公共 step/run 和完整图，实际图的冲突表示等价已无额外形状/映射假设；Observation 全区间/proxy/实际地址映射保持及最终集成 cause 的真实字节端点已证明；实际无 proxy 切换/异步完成的 generic 范围已推导统一大小 race 与 taint 双向对应，并连接任意完成的 TwoThreadAdd；全部当前完成协议下的非 tensormap 统一大小转移/race 已对应，全部当前 Opcode/step/run 的实际宽度不变量已证明：写入分量至多16B，tensormap 事件只读128B，由此在任意实际图中推导 UniformConflictsAvoidTensorMap，无须外部形状假设。统一大小 race、两类 taint 及三项读源/读值/coherence-race 的通用比较已接到实际 CandidateConstraints/Consistent，保留原 noMixedSizeRace guard。当前完整因果关系的无字节参数操作地址表达及全部现有协议路线已[双向对应](OPERATION_CAUSALITY.md)，实际 race/taint 与三项联合约束已连接同一候选。保留指定字节覆盖后，cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段已有[整组双向对应](ADDRESS_INDEXED_MEMORY.md)，并连接同一候选。任意字节投影的保护逆向仍未认证。单拷贝/RMW原子性的两种禁止通信形式及SC-per-location显式切片循环形式已与原字段双向对应，并连接实际候选，见[ISA条款核对](ISA_MEMORY_AXIOMS.md)。strong qualifier/作用域集合已独立展开，原coherence四字段与逐字节偏序/合法来源/初始化/moral比较/因果顺序/竞争写入排除已[联合双向对应](MEMORY_STRENGTH_COHERENCE.md)，连接同一候选及原保护。通信分量到操作的投影及RMW内部FR隐藏已[核对](COMMUNICATION_CORRESPONDENCE.md)；在原内存法则和morally-strong范围，red内部读取通信可由co表达，保留Table20的read分类。内存完整区间与物理起始位置/宽度及地址alias-proxy联立条件已[双向比较](ALIAS_MEMORY_STRENGTH.md)，任意实际图无需额外映射前提。下一步核对非内存操作分类、非morally-strong通信、独立完整rf/co与跨proxy协议语义，再继续同步/完成协议与ISA的对应、范围受限发布和其余访问分解，不预设全局 uniform-cause。
2. 核对方向性 tensormap fence 的通信/别名路径、隐式完成和其余访问分解。实际 release/acquire 的方向、双方作用域及128字节 global 范围 guard 已[双向对应](PROXY_FENCE_CORRESPONDENCE.md)。实际 proxy fence 与普通 acquire/release SW 的锚点分离已证明；全部当前 Opcode/run/graph 的 fence 记录来源已推导，最终 generic→tensormap cause 已分类并保留实际 acquire 覆盖，无法由其他完成分支绕过；完整发布通信及别名协议仍待对应。双向路径、实际 async fence guard 与普通向量分量已有局部对应；只在发现必要协议或实际依赖时扩充异步代码。
3. 补齐论文实际需要的形式、限定符、目标条件；普通 fence.acquire/release 已按PTX8.6/sm_90接入同一解释器与准入，保留原SW通信条件，见[普通 fence](ORDINARY_FENCES.md)；继续核对其余必要形式；16位算术的逐输入掩码/符号扩展与结果规范化已独立接入同一静态PC策略，保留wide32结果/累加数、u32移位计数与显式cvt边界；规范化输入下的三种乘法模式、任意u32计数移位、六种比较及实际写回已证明名义结果对应；继续核对未规范化输入与完整机器策略范围，再证明行为包含关系。
4. native 参数与所给设备输入区域的统一入口已有；TwoThreadAdd 已从实际 host 参数及任意32位设备输入字节推导原 Pre，原规约闭环已有[实际证据](NATIVE_PARAMETERS.md)；generic设备输入窗口已按所给元数据逐线程/字节检查并闭环TwoThreadAdd原规约；继续驱动 relocation/窗口元数据来源、显式 raw 浮点字段说明与实际 host ABI 的对应、原生描述符与可变 global tensor-map 跨启动缓存历史；固定 host 入口仍直接读，普通数据仍使用 Oracle 与公共约束。
5. 按实际 Kernel 需要补共享引理，模型可靠后再扩展自动化及证明成本基准。

每批记录当前源码、实际验证范围、定理量化范围和剩余义务。批量修改后默认检查受影响依赖；公共语义或重要整合时扩大检查。只有成功记录和完全相同传递来源闭包才可复用 artifact，不把复用记作重新编译。

Lean 只在 hina 项目隔离环境运行；并发合计最多 20 CPU、200 GiB，每模块 1800 秒。实际进度汇报间隔 120 分钟，出版或启动检查不重置报告时钟。

[普通 release/acquire 序列](ORDINARY_PATTERNS.md)已核对程序顺序内的 proxy/完整虚拟区间条件，以及与跨线程首末锚点双方作用域的区别；保留 alias 条件，未按物理地址直接放宽。普通 memory-anchor continuation 有双向表达，关系级回归检查别名、proxy、fence 与 reduction 边界。运行时、22项约束、原 Kernel PTX/Pre/Post 和异步协议保持。完整 Observation/完成协议对应仍待审核，当前检查状态见 validation.json。

[Observation 分量路径](OBSERVATION_PATHS.md)已将 strong RF 与同一真实 RMW 的 read→write 转接形成的无界有限路径，同当前 Observation 双向比较，并接到同一 CandidateConstraints/Consistent 与原普通/异步 SW；只使用既有无条件 rf 端点类型，不改内存公理的 mixed-size 保护。关系级回归区分 atom/red 内部转接、普通 load/store 无法转接及外端 moral-strength 不传递。其余原语/完整协议的独立规范对应仍未认证，当前验证状态见 validation.json。

[逐字节 causality 与通信分量](CAUSAL_COMMUNICATION.md)已将原正向 coherence/两项读取因果约束，同“因果写入可比较＋通信不能反向抵触 cause”联合双向比较；严格 co 和正向 coherence 还保证内部 FR 的操作投影保持，覆盖 morally-weak pair，无须 SC/moral-strength 前提。内部 RMW 读取与外部 READ/acquire 分类保持分离；同一 Consistent witness 保留原 mixed-size 保护。全部现代分类/访问分解和完整协议仍未认证，当前检查状态见 validation.json。

[WGMMA 非零 base 的相位核对](WGMMA_PATTERN_PHASE.md)覆盖完整3位字段、任意地址/offset、模式周期、带边界例外的编码代表及公共 shared operand 读取绑定。位证明使用高位代数消去、有限位比较与商余数推导，保持三项公理白名单。此项核对当前相对图案解释的代数，未独立认证 producer 布局、任意原始描述符合法性或硬件包含关系；不限制 base 为零、不改原 Kernel Pre/异步协议。当前检查状态见 validation.json。

[WGMMA canonical 坐标与单位](WGMMA_CANONICAL_LAYOUT.md)把固定 ISA 的八项 CuTe 坐标轴表与字节偏移实现逐项比较，量化任意坐标/步长，覆盖当前地址层的1/2/4字节元素；真实14位描述符步长以16字节单位接入同一公共地址函数。此项不新增 dtype 准入、不认证非零 base 硬件含义或 producer 布局，当前验证状态见 validation.json。

[16位乘法、移位和比较](INTEGER16.md)已建立规范化输入下的任意值对应：三种乘法模式保留各自目的宽度，移位保留完整u32计数与当前声明宽度上限，六种比较保留signed/unsigned次序；实际evalScalar写回连接及两个真实run的精度边界检查覆盖任意物理backing/输出规范化/Oracle。此项不改变运行语义或Kernel Pre，不认证未规范化输入的全部机器行为；当前验证状态见validation.json。

[顺序启动历史](SEQUENTIAL_HISTORY.md)现已保留未经局部一致性过滤的真实候选、原事件/地址上下文及可双向查回的共享编号，并证明实际相邻完成启动的API控制边。已连接原公共ExecutionGraph/ByteGraph：在实际访问字节映射兼容时，读写及历史来源与原启动完全对应；单启动图等于原图，历史来源继续受原ValueAgreement与mixed-size/taint保护约束。后继私有初始化、API/proxy完整cause及共同22项协议见证尚未组装，原可变global描述符准入限制保持；不新增端到端Kernel。

[按启动限定的协议上下文](PROTOCOL_CONTEXT.md)保留共同图的所有内存事件与全局编号，只有其他启动的非内存控制/集体记录被隐藏。原ByteGraph、内存端点po、race/noMixedSizeRace及两类taint保持，WGMMA继续使用共同图cause和真实寄存器前缀。全部当前Opcode/step/run及完整ObservedExecution的启动归属已建立来源桥，原五类集体证据无需新增Pre假设即可复用，历史po两端属于同一实际启动。完整跨启动初始化、API/proxy cause与共同22项组装仍未完成；原准入限制保持。
