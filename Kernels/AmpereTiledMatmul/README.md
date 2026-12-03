# Ampere tiled matrix multiplication

当前状态：**实现与证明接入中，尚未完成端到端迁移**。不计入已迁移 Kernel 数量。

这是论文 §4 Ampere 应用的独立重建：f16 输入 A（行主序 M×K）、B（列主序 K×N），
f32 输出 C；每 warp 计算一个 16×8 tile，K 每次推进 16。
要求 16∣M、8∣N、16∣K，K=0 保留并应输出零。

论文报告 94 条指令；作者原始 PTX/Lean 源码尚未找到。本目录为 109 条的独立源码，
没有声称与作者源码逐条一致，也没有通过加入空指令对齐计数。
它使用相同的公开应用机制；最终仍需完成全部正确性和非空洞性证明。

## Kernel 做什么

一个一维 CTA 包含 W 个完整 warp。warp 的 tile 编号为：

    tile = blockIdx.x * W + warpRank
    tileRow = tile / (N/8)
    tileCol = tile % (N/8)

超出 (M/16)*(N/8) 的 warp 整体退出。当前 Pre 支持 1≤W≤32，
包含多个 warp/CTA 和退出的空闲 warp；没有固定成单 CTA 或单 warp。
矩阵字节地址使用 u64，不额外要求矩阵总元素数能放入 u32。

每 CTA 分配 768*W 字节动态 shared memory，每 warp 独占其中 768 字节：
前 512 字节是 16×16 的 A tile，后 256 字节是列主序 16×8 的 B tile。
每个 lane 用一次 16-byte 和一次 8-byte cp.async 覆盖这两块数据。

每轮真实 PTX 依次执行：

1. cp.async → commit_group → wait_group 0。
2. 第一次 bar.sync，使所有 warp lane 的复制结果对 tile 读取可见。
3. A 的 ldmatrix.x4、B 的 ldmatrix.x2，以及 mma.sync.m16n8k16。
4. 第二次 bar.sync，确保这一轮的读取结束后，下一轮才覆盖 shared buffers。
5. A/B 全局指针各推进 32 字节，K 索引推进 16；循环继续。

每个 lane 最后将四个 f32 累加器写回实际 C 地址。
计算按论文的精确实数抽象进行，未声明 IEEE 舍入误差性质。

## 本目录结构

| 文件 | 内容 |
| --- | --- |
| kernel.ptx | 全部独立重建源码，包括真实参数读取、分支、循环和两个 barrier |
| Ptx.lean | 固定 parser 导出的完整源码 AST |
| Kernel.lean | 109 条公共指令、启动/ABI/内存布局、Pre/Post、真实参数前缀定义 |
| Proof.lean | 源码对应、准入、Pre 可满足性、fragment 布局及已完成的实际参数读证明 |
| export_kernel.py | 生成或检查本目录源码 AST |
| test_frontend.py | 检查源码形状、目标、参数与动态 shared 声明 |

全部专用定义和证明位于本目录。解释器、事件图、内存公理和协议使用 Common.PTX，
没有专用 Consistent、简化 heap 或预设正确的 oracle。

## 证明过程与当前实际缺口

以下阶段义务于 2026-12-02T22:57:13.287130+00:00 通过隔离 Lean 专项与完整回归：

- 完整源码经公共 decoder 对应本目录 109 条 program，保留 f16 的显式 raw-half 解释。
- 公共统一准入；六个 ABI 参数的真实大小与偏移。
- 一般 K 及 K=0 的具体 Pre 可满足实例，输入实数矩阵任意。
- A/B 的 row supplier、ldmatrix fragment 与 MMA 片段逐元素对应，复制分工覆盖输入 tile。
- 任意完成线程的六次实际 ld.param、原始 oracle 回答、状态前缀与最终图中的参数读。

尚缺真实分发/循环/复制/矩阵数据轨迹、共享缓冲区复用的同图因果关系、
全称矩阵 Post，以及逐 Pre 的同图 Consistent∧Complete 见证。

实际语义审查问题：参数读取目前也受全局 noMixedSizeRace 条件保护，而证明
不同尺寸复制/矩阵访问的适用性又依赖正确参数。这一依赖必须先解决，不能把
参数 oracle 正确或 noMixedSizeRace 偷放进本例 Pre。早期仅有组件层诊断；下方“原 Pre 下的完整诊断”给出更新后的端到端结果。
公共内存保护条件未改。

参考：[论文 §3–§4](https://arxiv.org/html/2611.04447v1)。

本轮完整回归已通过；全称正确性与逐 Pre 非空洞性仍未完成，不计入迁移数。

## 实际指令前缀接入

CoordinateProof.lean 从任意完整实际运行提取真实的类型化维度字，核对PC6–17的thread/warp/tile计算；DispatchProof.lean 核对PC18–19的比较与分支，以及越界退出。TileLayoutProof.lean 证明位向量tile编号与自然数tileIndex对应且不回绕。TileAddressProof.lean 从活动分支证明列tile数非零，再核对PC20–25的转换、除法、余数、移位，得到tile行列起点与K步长。全部材料保留本目录。

这里的m、n、k是实际读取的参数字；前缀证明没有把它们预设为规约参数p.m/p.n/p.k。把两者等同仍需解决参数/noMixed依赖，现阶段不计迁移闭环。后续真实copy、ldmatrix、MMA和共享缓冲区复用循环仍缺。

Ampere实际参数后thread/warp/tile计算、比较/分支/越界退出、位向量tile编号的自然数对应、活动tile行列起点的6条真实指令已专项检查。此检查点于 2026-12-03T04:09:04.942577+00:00 通过完整证明回归；启动参数值恢复、真实copy/矩阵循环及同图非空洞性仍缺，不增加已迁移数量。公共语义、原Pre和既有异步证明未改。

CopyPointerProof.lean 核对PC26–45的20条A/B复制源地址指令；SharedInitProof.lean 核对PC46–74的共享地址、四个累加器清零及K计数器初始化。ActualPrefixProof.lean 将任意完整实际执行的六个类型化读值连到越界退出或PC75循环入口；LoopEntryProof.lean 核对真实循环入口寄存器与首次比较/分支，区分K=0写回和复制路径。这里仍是实际读值，并非预设正确的启动参数。

Ampere真实复制源地址、共享内存地址、累加器/计数器初始化和首次循环判断已专项检查；任意完整实际执行已连接到越界退出或原PTX循环入口。此检查点于 2026-12-03T04:27:37.984632+00:00 通过完整证明回归。参数/noMixed依赖、真实复制/矩阵循环及端到端闭环仍缺，迁移数量保持5；公共语义、Pre和既有异步证明未改。

## 复制、矩阵段与回跳的实际连接

FirstCopyProof.lean 从实际Complete执行推出原PTX的16/8字节复制成功，并提取真实载荷、地址、事件及查询/状态变化；CopyPublishProof.lean 连接commit、full wait和barrier的真实arrival/return。MatrixLoadProof.lean 适用于任意动态循环访问，提取两条ldmatrix的真实数据和packed-half寄存器，并证明B加载保持A寄存器。MmaOperandProof.lean 证明MMA确实读取这些加载结果；MatrixSegmentProof.lean 复用统一Consistent的同图MMA组匹配和结果约束，未预设矩阵输入值。LoopTailProof.lean 核对MMA后的barrier、两个复制指针加32、K计数器加16和原PC75回跳，保持MMA输出寄存器。

这仍不是完整GEMM闭环：还缺任意K轮的共享复用/代次/内存值不变式、最终输出和逐Pre同图见证；参数/noMixed依赖也未解决。

Ampere实际两次复制及载荷来源、commit/wait/barrier、任意动态ldmatrix/MMA寄存器段、统一Consistent同图MMA约束，以及barrier后指针/计数器更新与回跳均已专项连接。此检查点于 2026-12-03T04:46:57.527390+00:00 通过完整证明回归。全部K轮内存/共享复用、启动参数恢复和端到端闭环仍缺；已迁移数保持5，公共语义、Pre和既有异步实现未改。

## 任意动态K迭代的控制与数据流

LoopControlProof.lean 用实际读取的六参数、实际复制指针、共享地址、计数器和累加器描述循环头。LoopCopyProof.lean、LoopGuardProof.lean 将复制、条件分支、发布推广到任意动态访问；加载、MMA和回跳分别保持或更新这些实际寄存器。LoopMatrixProof.lean 使用调用方固定的同一个完整一致性见证。IterationProof.lean 串起PC75–89的完整15条指令：执行后回到PC75，复制指针加32、计数器加16，MMA确实读取入口累加器并将结果传给下一轮。没有把加载值预设为数学矩阵输入。

只因这一实际循环证明需要，Common/PTX/MatrixRegisterFrameRules.lean 补充通用的writeRegisters/ldmatrix/MMA目标集合外寄存器保持引理；Kernel特化的寄存器编号、循环状态和证明全部留在本目录。任意K轮归纳、物理字节/共享复用与矩阵值、参数恢复及端到端闭环仍缺。

Ampere同一完整一致性见证下的任意动态15指令K迭代、累加器连续性和循环寄存器保持已专项检查。只按实际需求增加通用矩阵寄存器保持证明及公共导入，不改变语义定义、Pre或22项约束。此检查点于 2026-12-03T05:24:00.041312+00:00 通过全新源码导出与完整证明回归。多轮内存/共享复用、参数恢复和端到端闭环仍缺，迁移数量保持5。

HistoryProof.lean 将同一完整见证下的实际15步迭代归纳为任意有限活动前缀，连接每轮真实MMA的累加器；指针/计数器使用精确模运算递推，活动条件针对实际读值，未新增Pre或预设正确参数。GeometryProof.lean 将实际thread/warp/lane/CTA编号对应源码坐标；SharedLayoutProof.lean 将真实共享地址对应每warp的768字节布局。已有aRowOffset/bRowOffset的单位是f16元素，字节地址必须乘2；B的x2行地址仅对lane<16的实际supplier给出区域结论，sm80+未使用supplier的地址不作额外约束。

参数恢复与全局noMixed的依赖仍是通用启动输入语义问题。后续优先审查这一核心缺口，不把已完成的条件化轨迹/布局证明当作最终GEMM正确性。

Ampere同一见证下任意有限活动K前缀、真实thread/warp/lane/CTA身份及共享字节布局已专项连接；f16元素到字节的乘2及B的x2实际supplier范围已核对。此检查点于 2026-12-03T05:47:32.820609+00:00 通过完整证明回归。后续优先审查启动参数/输入语义缺口；参数恢复、共享复用内存值、最终Post及同图联合非空洞性仍缺，迁移数保持5。


## 实际写入区域与条件化参数恢复

WriteSpacesProof.lean 对公共解释器的任意有限执行证明：写事件仅来自全局 store
或本 CTA 的 cp.async 共享写入。结合本例实际物理 layout，任何写事件都不能写到
参数分配 3；此结论不依赖 Pre、Consistent、正确参数值或无竞争假设。
ldmatrix 只生成读取，MMA、完整 CTA barrier、copy commit/wait 不增加数据写入。

ParameterValueProof.lean 从同一完整候选图的 EnabledMemoryLaws 恢复六个实际
ld.param 值及 PC6 的六个寄存器，并由原 Pre 对应到 A/B/C/M/N/K。**这里仍有显式
EnabledMemoryLaws 前提**，不能把这组结论当成 Consistent 已自动保证参数正确。
尚缺从 Ampere 原统一约束无循环地建立这一前提；原 Pre 和 22 项约束未改。
以上新增证明与全部既有证明于 2026-12-03T08:00:32.127229+00:00 通过完整隔离回归，仅依赖三条标准公理。

## 输出地址的实际指令连接

OutputAddressProof.lean 逐条核对PC90–103的14条原PTX标量指令，
包括lane到输出行/列、tile偏移、u64字节地址和第二输出行地址。
它从实际入口寄存器推导真实runState及寄存器37/38，保留原位向量运算，
不预设这些实际读取的参数已等于Pre中的规约参数。全部特化内容仍在本目录。

该模块与全部既有证明于 2026-12-03T10:52:50.910850+00:00 通过全新源码导出与完整隔离证明/公理回归；这只是输出地址段。
Ampere的全称Post、无循环参数恢复和逐Pre同图Consistent∧Complete仍未完成。

## 原 Pre 下的完整诊断

BootstrapCounterexample.lean 在相同公共解释器、原始 Pre 和全部 22 项
CandidateConstraints 下，构造并证明以下合取：

~~~lean
Pre params initial a b ∧ Consistent (observed profile) ∧
  (observed profile).execution.Complete ∧
  ¬ Post params a b (observed profile).observe
~~~

这是当前独立复现模型的失败实例，**不是 Ampere 正确性复现成功**，也不是对作者
未公开 artifact 或 NVIDIA 硬件的反例。论文 94 条指令与本目录 109 条指令的差异仍保留。

具体启动是 M=32、N=8、K=16，两个单 warp CTA，A/B 所有元素为 1；原始规格要求
C 的每个元素为 16。CTA0 的实际参数读值将 C 读成 A+512、K 读成 0；CTA1 读取
正常参数，执行一轮真实复制、两次完整 barrier、两条 ldmatrix 和 MMA，再写回。
共 64 个线程全部退出，CTA0 每线程 96 步、CTA1 每线程 111 步，未替换原 program。

CTA0 的一条 4-byte store 与 CTA1 的一条 16-byte cp.async 源读取重叠于 A 的字节
偏移 512；两者跨 CTA 无因果顺序，尺寸不一致。BootstrapMemoryAxioms.lean 使用
完整实际因果定义证明 noMixedSizeRace 不成立，因此当前公共 MemoryAxioms 的保护
条件不触发。诊断随后逐项验证其余所有协议，包含真实 32-lane MMA 结果和 ldmatrix
供应地址、两个 barrier 的全部到达/返回、复制身份、事件唯一性和准入；没有省略它们。
最后，API Observer 给出的 C[0,0]=0 与规格 16 不符。

结论是：**在当前公共定义下，原 Pre 上的全称 Post 命题为假**，不是尚缺一条自动化
引理。不能通过加强 Pre、额外假设参数正确、另造 Consistent、缩小矩阵、拆小复制
或删除 noMixed 保护来宣称闭环。需要继续核对论文 G 中启动参数的处理方式、作者
原始源码及准确的 PTX 建模边界，再决定有依据的语义实现。

文件顺序：BootstrapForward–BootstrapComplete 构造实际执行；
BootstrapEventSequence–BootstrapMemoryAxioms 连接实际图与竞争；
BootstrapOriginUniqueness–BootstrapAbsentProtocols 核对全部事件与协议；
BootstrapComponentConsistent 组合同一见证的 22 项约束并得到 Consistent；
BootstrapCounterexample 证明原 Post 失败。全部专用文件仍位于本 Kernel 目录。
Common/PTX/UniformEventLookupRules.lean 仅含一般列表等长 flatMap 的索引引理，
因实际事件定位需要才增加，不含 Kernel 参数或语义约束。

上述模块与全部既有证明于 2026-12-03T13:01:31.321854+00:00 通过同快照的构建、源码导出、全新隔离证明和标准公理回归。
已迁移 Kernel 数仍为 5；本例全称正确性和逐 Pre 联合非空洞性未完成。
