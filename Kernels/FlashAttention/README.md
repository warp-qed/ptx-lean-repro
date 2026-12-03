# Scalar FlashAttention

当前统一公共模型下的迁移闭环已完成：全称正确性、逐 Pre 同图非空洞性和独立 Pre 可满足性均通过完整回归。

本目录独立重建论文 §4 的标量 FlashAttention：Q 为 M×D，K、V 为 N×D，
三者均为 f32 行主序，输出为 O=softmax(alpha QKᵀ)V。
每个线程计算一个 O[r,c]；线程、行列分发、两层循环、实际读取和写回都在本目录的 PTX 中。

论文报告 67 条指令；作者原始源码未找到。本版本为 74 条独立源码，
不声称逐条复刻作者实现。源码对应证明检查的是本目录 PTX 与公共 decoder/解释器的连接。

## 计算和启动规约

一维输出坐标来自二维 grid/CTA；越界线程退出。
每个活动线程依次处理 N 个 key，每个 key 再遍历 D 个元素计算 Q、K 点积。

第一项显式设置 maximum=score、normalizer=1、numerator=V[j,c]。
后续每项用新的 maximum 重缩放已累计的分母和加权分子。
最终 numerator/normalizer 写入 O[r,c]。
这个初始化不需要给实数模型添加无穷大常量。

字节地址使用 u64；逻辑行列索引的启动乘积须不发生 u32 回绕。
矩阵缓冲区要求非空时对齐、地址不回绕、非空区间不别名。
非空输出要求 N>0；空输出允许 N=0，源码的零-key分支直接退出。

**Scale 的 ABI 约定明确写入 Pre**：PTX ex2 的精确实数解释为 exp(log(2)*x)，
所以传入的 Scale 初始化为逻辑 alpha/log(2)。
证明已核对其结果等于自然指数 exp(alpha*dot)。
没有把 f32 的有理数 log2e 近似字面量当作精确的 1/log(2)。
这是本独立重建采用的 ABI 约定，未声称发现作者的原始参数约定。

与论文一致，这里证明精确实数抽象下的语义，不声明 IEEE 数值误差性质。

## 本目录文件

| 文件 | 内容 |
| --- | --- |
| kernel.ptx | 74 条完整 PTX，包括八次参数读取、两层循环、首项初始化和实际 store |
| Ptx.lean | 固定 parser 生成的完整源码 AST |
| Kernel.lean | 公共指令 program、启动/内存/48字节 ABI、Pre/Post 以及参数前缀定义 |
| Proof.lean | 源码对应、准入、Pre 可满足性、在线 softmax 数学不变式及真实参数读取 |
| MemoryRegimeProof.lean | 任意实际有限运行的访存空间、宽度及对齐不变式 |
| MemoryOriginProof.lean | 任意实际运行中内存事件的线程/动态序号、退出事件及先后关系 |
| MemoryWellFormedProof.lean | 实际解释器产生的每个内存操作均满足 wellFormed |
| MemoryGraphProof.lean | 整图事件分类、API 完成因果、参数无写/无竞争及 noMixed |
| ParameterValueProof.lean | 从统一 Consistent 的内存公理恢复8个参数及实际寄存器值 |
| CoordinateProof.lean | 真实八条坐标指令、有限前缀及参数寄存器保持 |
| DispatchProof.lean | 实际行/列/零 key 分支及统一参数到分发状态的连接 |
| InitializationProof.lean | 实际13条指针/步长/输出地址初始化及循环入口 |
| DotLoopProof.lean | 任意动态入口、任意D次实际Q/K读取和FMA历史、出口与事件保持 |
| OuterLoopProof.lean | 外层守卫、点积重置、任意key的点积段及实际首key前缀 |
| OnlineProof.lean | 实际score、V读取、首项和一般项更新、数学寄存器不变式以及下一key指针更新 |
| OutputWriteProof.lean | 实际循环保持输出地址；越界线程无写；每个真实store的线程/地址/宽度 |
| BufferLayoutProof.lean | 字节地址/坐标/布局对应，实际写入仅O分配；Q/K/V无写、无taint及同图初始字节值恢复 |
| InputValueProof.lean | 实际Q/K/V加载事件由Pre初始字节和同图一致性恢复为矩阵元素；不预设Oracle |
| DotValueProof.lean | 任意实际动态D循环的原始历史与数学点积对应 |
| KeyValueProof.lean | 任意有效key入口到实际dot、score、V寄存器，及在线更新所需寄存器保持 |
| OuterValueProof.lean | 真实首key/一般key在线更新与参数寄存器保持；首key不预设累加器初值 |
| OuterHistoryProof.lean | 真实整轮与任意N层外循环归纳；正常到达最终除法及数学在线不变量 |
| WholeLoopProof.lean | 从实际参数/坐标/初始化推出完整循环入口，连接启动到所有key执行 |
| FinalWriteProof.lean | 实际最终除法、store、exit与候选最终状态；整图存在携带正确值的输出写事件 |
| StoreUniquenessProof.lean | 任意有限真实前缀的写入位置不变量；整图每个write均为所属线程唯一最终正确store |
| CorrectnessProof.lean | 实际物理输出唯一性、API完成后的Observer字节及完整全称Post；不假定期望Oracle |
| WitnessOracleProof.lean | 仅为存在性构造的查询调度Oracle、Q/K/V查询对应和参数正向执行；已在 WitnessClosureProof 中组装完整见证 |
| WitnessPrefixProof.lean | 显式Oracle下参数、坐标、分支和指针初始化的正向实际执行 |
| WitnessDotProof.lean | 构造每个D循环的实际读取历史并证明正向执行及数学点积 |
| WitnessIterationProof.lean | 完整实际单key正向执行与查询、地址、在线不变量递推；不预设Consistent或Complete |
| WitnessLoopProof.lean | 对每个原Pre构造所有线程有限退出的ExecutionCandidate，包括越界提前退出 |
| WitnessObservationProof.lean | Q/K/V/O全部全局分配的完整有效观察域与ObservedExecution候选；其Consistent由 WitnessClosureProof 证明 |
| WitnessTraceProof.lean | 构造候选的精确实际事件与指令时钟：D循环、单key、N循环、最终store/exit及越界退出 |
| WitnessEventProof.lean | 从真实run推出所有事件的完整分类、基本类型、归属和无release属性；分类不是额外执行前提 |
| WitnessReadProof.lean | 参数和Q/K/V实际载荷等于原Pre初始字节；同一ObservedExecution上的所有read分为原始初始值读或有效Observer读 |
| WitnessOrderProof.lean | 实际指令时钟严格递增、程序点唯一性与程序顺序 |
| WitnessWriteProof.lean | 同图实际输出写唯一、写值等于结果内存、输出字节均有写入 |
| WitnessSourceProof.lean | 为同一候选显式构造RF/CO、读取源、值一致性及关系端点 |
| WitnessPositionProof.lean | 实际程序/API/Observer事件位置和完成顺序 |
| WitnessClosureProof.lean | 组装全部22项同图约束、逐Pre联合非空洞性及正确性联合定理 |
| export_kernel.py / test_frontend.py | 本目录源码 AST 同步和结构检查 |

通用标量状态/内存事件性质位于 Common/PTX/ScalarStateRules.lean；
Kernel 专用矩阵、参数、索引、数学不变式与证明都在本目录。
实际语义使用公共 Common.PTX，没有局部 heap、专用 Consistent 或预设正确的读取回调。

## 当前完整证明链

任取原Pre下有限、Complete且Consistent的候选：实际指令先保证noMixed，再由原有内存约束恢复参数和Q/K/V；D循环给出点积，N循环保持在线softmax不变量；最终store和唯一写入连接到API同步后的Observer，得到Post。入口为 CorrectnessProof.lean 的 universal_correctness。

逐Pre非空洞性则显式构造Oracle与真实有限执行，覆盖活动和越界线程；在同一个ObservedExecution上选择RF/CO/SC和匹配，验证全部22项CandidateConstraints。Oracle仅用于存在性构造，不是全称定理假设。入口为 WitnessClosureProof.lean 的 joint_nonvacuity 和 correctness_and_nonvacuity。Proof.lean 的 pre_satisfiable、empty_output_pre_satisfiable 给出独立Pre实例。

本闭环仍针对本目录74指令独立源码和精确实数抽象；论文报告67条，作者原始Lean/PTX未找到，不声称逐条作者源码复刻或PTX/硬件语义包含证明。

## 历史检查点与逐步证据

以下保留各阶段缺口记录；当前完成状态以本页开头与 model-status.json 为准。

下列源码/组件检查点已于 2026-12-03T00:00:49.848109+00:00 在 hina 隔离 Lean 环境通过完整回归：

1. 完整 PTX 经公共 decoder 对应 program，并通过统一准入；48 字节 ABI 与源码头部对应。
2. 任意实数输入矩阵和 alpha 的具体 Pre 实例；一般输入和空输出均可满足。
3. 真实八次 ld.param 的类型、原始 oracle 回答、状态前缀，以及最终执行图中的参数读。
4. 在线分母/分子的更新与重归一化不变式；非空时分母为正；归一化比值等于数学 attention。
5. 对任意 oracle、任意有限步数，实际执行保持只读参数访问或对齐的4字节全局访问。
   这一步不假设参数已正确，也不假设内存一致性或 noMixed。

实际访存到退出/API/Observer 的整图连接已于 2026-12-03T00:27:28.649053+00:00 通过完整回归：不假设 Pre 或参数读值，先由实际运行证明 noMixed，再启用原有内存公理；参数区域无写且不受 taint，八个真实参数值（包括 Scale）由初始字节恢复。实际寄存器和坐标前缀也已连接。
这一检查点完整回归已通过。仍缺实际分发和两层循环的输入值/累加不变式，以及最终全称 Post 和逐 Pre 同图非空洞性。
数学在线不变式不能代替这些运行证明。
上述检查点完整回归通过；此阶段不宣称 Kernel 端到端正确。

参考：[论文 §3–§4](https://arxiv.org/html/2611.04447v1)。

实际分发、指针初始化和内层点积检查点已专项通过：任意动态入口及任意 D，真实两次 load/FMA 的历史连接到 score 位置；实际首 key 从统一 Consistent 的参数寄存器及初始化前缀接入。读取值仍是原 oracle 回答，未预设为矩阵输入。此证明检查点完整回归待确认；外层在线更新、输入/输出值和逐 Pre 同图见证仍未完成。

在线更新检查点已专项通过：score乘法及V的真实读取；首key的三个初始化move；一般key的max/exp2/FMA更新；实际寄存器值与数学normalizer/numerator不变式对应；下一key的指针/计数器和回跳。所有证明使用公共解释器，V仍是原oracle回答，未预设真实矩阵输入。此证明检查点完整回归待确认；完整N-key历史、输入/输出值、全称Post和逐Pre同图非空洞性仍未完成。

实际写入范围检查点已专项通过：从真实参数及初始化证明活动线程保持输出指针，越界线程退出且无写；结合Pre布局，整图所有实际write仅落到O的物理分配。输入分配因此无写、无taint；统一Consistent的同一候选图/见证上的实际输入字节读取等于初始字节。未假设期望读值，也未修改Pre、解释器或一致性。此检查点于 2026-12-03T01:32:24.469449+00:00 通过完整隔离回归。仍需连接Q/K/V实数操作数、完整N-key历史、最终Post与逐Pre同图见证。

实数数据连接检查点：实际Q/K/V读取的值由原有Pre和同图内存约束推出；任意实际D循环的累加值等于数学点积，任意有效key的dot/score/V操作数及必要寄存器保持已专项检查。此检查点于 2026-12-03T02:00:11.831108+00:00 通过完整证明回归；源码导出套件沿用stage95已通过结果并核验其全部原有源码依赖逐字节未变。完整N层在线历史、最终Post与逐Pre同图非空洞性仍未完成，迁移数仍为4。

完整实际执行检查点：从真实启动及原有Pre、同图Consistent，已专项证明任意N层在线循环、最终除法/store/exit及候选图中的正确输出写事件。此检查点于 2026-12-03T02:18:13.340700+00:00 通过完整证明回归；源码导出保留stage95结果并核验旧依赖哈希。尚须证明Observer最终输出确由正确写入确定，并构造逐Pre同图非空洞性；暂不将此Kernel计为迁移闭环。

全称正确性检查点：已专项证明任意满足原Pre的输入、任意Consistent且Complete的候选执行及有效Observer域，其最终观测满足attention的Post。此检查点于 2026-12-03T02:34:37.944751+00:00 通过完整证明回归；只使用原有22项同图约束，未把期望读取加入前提。逐Pre同图非空洞性尚未完成，Pre可满足性已有；迁移闭环仍为4。为非空洞性构造的显式Oracle及参数前缀已专项通过，但不被全称定理假设。

逐Pre完成执行检查点：已专项构造满足原Pre的任意输入对应的有限真实执行（活动与越界线程均退出），并构造覆盖Q/K/V/O全部已分配全局字节的有效观察域。此检查点待完整证明回归。该结果只证明Complete及合法观察域；仍需对同一个ObservedExecution证明全部22项CandidateConstraints，才能得到联合非空洞性。此前全称正确性已通过完整回归；迁移闭环仍为4。

同图事件/读取检查点：已专项证明构造候选的精确实际事件和时钟，参数、D/N循环、最终写入和提前退出均覆盖；从run推出所有事件分类和归属，未假定新的事件模型。所有原始参数/Q/K/V读取载荷由原Pre初始字节推出，整张ObservedExecution的读取分类已经连接。此检查点待完整证明回归。仍需证明程序点唯一性/顺序，构造RF/CO并满足全部22项同图约束；联合非空洞性和迁移闭环尚未完成。

FlashAttention 同一构造候选的程序点唯一性/顺序、实际写入唯一性和结果、RF/CO、内存公理、全部22项CandidateConstraints、逐Pre联合非空洞性及联合正确性定理均已专项检查。此检查点待完整证明回归；在回归通过前不增加迁移数量。公共模型、原Pre和既有异步语义未变。

FlashAttention 迁移闭环于 2026-12-03T03:47:05.196538+00:00 通过完整证明回归：实际74指令执行、两层循环、Observer/Post、同一候选的RF/CO与全部22项约束、逐Pre联合非空洞性及两类Pre实例均已检查。公共模型、原Pre和已验证异步实现未变。源码导出沿用stage95结果且全部依赖哈希不变。
