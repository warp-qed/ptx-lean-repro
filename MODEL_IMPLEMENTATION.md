# 完整论文模型重建

当前统一公共模型已闭环 **8 个实际 Kernel**：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention，以及 MoERouting、MoEExperts、MoECombine。各自具有全称正确性、逐原 Pre 的同图一致且完成执行见证和独立 Pre 可满足性。实际三阶段 MoEPipeline另有组合证书，不重复计为Kernel；论文应用完成 **5/7 类**，Ampere与Hopper尚未闭环。完整论文模型及PTX语义对应仍未认证。

当前状态：**完整论文复现仍在进行；上述8项已在统一公共模型当前准入范围内闭环，其他组件与应用状态逐项保留。**

公共 Consistent 将静态 KernelAdmitted 与原 ComponentConsistent 组合，保留同一图上的全部 22 个 CandidateConstraints 字段；未接入的指令/协议明确拒绝。基础、MMA、ldmatrix、WGMMA 和顺序组合的已开放范围见 model-status.json，不能把这些范围等同于论文全部机制已完成。Elementwise 的源码/ABI/准入/Pre 可满足性及实际轨迹已通过完整回归；全称正确性已通过完整回归，每输入非空洞性和联合定理已通过完整回归。所有专用文件保存在其独立 Kernel 目录。

下文按阶段保留实现记录；较早的“尚未迁移”“尚无 Consistent”等状态只描述当时进度，以本页当前状态和 model-status.json 为准。论文对应、ISA范围与信任边界分别见 [PAPER_MAPPING.md](PAPER_MAPPING.md)、[ISA_MAPPING.md](ISA_MAPPING.md) 和 [TRUSTED_COMPUTING_BASE.md](TRUSTED_COMPUTING_BASE.md)。

本次目标是独立实现论文的完整建模范围，尽可能贴近其公开描述。作者原始 Lean 工程未在本次检查的作者官网、论文链接和公开组织仓库中找到，因此这是依据论文和固定规范进行的独立实现，不能声称与作者源码逐行相同。

## 实现约束

1. 以论文 v1 和 PTX ISA 9.4 为基准。论文明确采用的实数浮点抽象和明确省略的规则须如实记录；不再额外删减。
2. 公共模型不固定线程数、单元数量或 kernel 的输出值。每个 kernel 的布局、Pre/Post、程序和证明仍放在自己的目录。
3. 未实现的内容标为未实现，不以 True、回调参数或更强的局部规则填充。
4. 构建通过、定理通过、语义审核通过、kernel 迁移通过分别记录。定义被 Lean 接受，不等于定义与规范一致。
5. 新模型最终必须从同一套事件与内存公理推出 observer 的结果。旧 CounterObservation 和 OutputObservation 不作为新模型的依据。
6. Lean、Mathlib 和构建继续只在 hina 的项目隔离环境中运行。

## 当前已经落下的基础代码

| 模块 | 内容 | 当前性质 |
| --- | --- | --- |
| Common/PTX/Relations.lean | 关系组合、限制、非空传递闭包、无环性 | 有限路径长度不设固定上界 |
| Common/PTX/Address.lean | 字节地址、访问范围、存储命名空间、虚实地址区分 | 不将一个地址解释为整个 u32 单元 |
| Common/PTX/Scope.lean | CTA/cluster/GPU/system 范围；语义与 proxy 标签 | 范围判断不固定两个线程 |
| Common/PTX/Value.lean | 整数字节、带格式和位置的实数片段、寄存器标量 | 沿用论文的实数抽象；尚无完整 ISA 操作 |
| Common/PTX/ByteGraph.lean | 逐字节 rf/co、读写、RMW、race/taint 基础定义 | 内存图组件，尚非完整执行图 |
| Common/PTX/MemoryLaws.lean | 读来源、值一致性、coherence、因果、两类原子规则 | 尚待与完整构图、适用性条件连接及逐条语义审核 |
| Common/PTX/Communication.lean | communication、SC-per-location、RMW 链 observation | 不能代替同步规则和因果关系构造 |
| Common/PTX/Observer.lean | 从通用读值与因果规则推导最新写/初始值 | 同步产生的 cause、无 taint 等前提仍须在执行模型中证明 |

这些代码中没有新模型的完整 Consistent 定义，也没有“在新模型下已证明 kernel”的声明。避免过早拼装一个缺少规则却能接受执行的 Consistent。

## 后续必须完成的内容

按依赖顺序推进；每一项都属于完成范围：

1. 完整事件表示、启动配置和候选执行：普通线程、异步操作、初始化、同步与 observer 事件的身份、来源和程序顺序。
2. 统一值与指令语义：保留宽度、格式、限定符、PC、谓词、oracle 和所有已支持指令的事件；维护逐项指令清单。论文仅给出形式总数，没有公开完整枚举，独立选择的具体形式必须标明。
3. 通用内存关系及合法性：逐字节 rf/co 的类型、唯一性和适用条件，完整 moral strength、race/taint、communication/observation、co/sc 结构。
4. 完整同步及因果：release/acquire 模式、fence.sc 顺序产生的同步、API 同步、base causality、proxy-preserved causality、alias/proxy fence。
5. CTA barrier、warp shuffle、cp.async、异步完成分组、mbarrier、TMA 和 WGMMA 的参与、匹配、完成和可见性条件。
6. 在所有必需规则就绪后组装一致性与完成条件；observer 作为真实逻辑读事件受同一套规则约束。
7. 顺序多 kernel 的输出/输入内存衔接。
8. 将 SimpleMegakernel 的 PTX 放入统一解释器，重新证明无相关 race/taint、ticket、分支、observer、普遍正确性和构造性存在性。
9. 迁移 TwoThreadAdd；继续复现其他应用。

## 如何验收

- 语义覆盖清单中的未实现项全部完成，且每一项能指向定义和适当的语义审核证据。
- 通用模型不引用 kernel 的 Pre/Post、固定 ticket 或目标常量。
- 修改 scope、proxy、同步或原子语义时，有对应的合法/非法执行案例用于区分，不能只检查最终常量。
- kernel 的正确性和存在性定理实际导入新模型并使用其 Consistent。
- 不接受以原子取号结果、最后一次写入可见性等本应推导的结论充当局部一致性前提。
- 无未证明占位符或自定义逻辑公理；记录最终定理依赖。
- 实机结果作为独立证据，不能替代形式化推导。

## 来源与边界

固定来源见 [References/sources.lock.json](References/sources.lock.json)。旧实例与论文的对照保留在 [SimpleMegakernel/PAPER_AUDIT.md](Kernels/SimpleMegakernel/PAPER_AUDIT.md)，它描述的是旧模型，不是本次完整模型的完成证明。

源版本固定在论文使用的 PTX 9.4。不以未固定版本的最新网页替换基准；新增语义若参考了其他版本，必须显式记录差异。NVIDIA 2019/2022 开源研究模型用于交叉核对，不能直接当作 9.4 的完整替代实现。

Mathlib 固定在 v4.35.0 对应提交。取得官方缓存失败时，从固定源代码在项目内构建；不会借用其他项目的环境或构建目录。

构建覆盖与语义覆盖分别记录在 [validation.json](validation.json) 和 [model-status.json](model-status.json)。初建阶段尚无 kernel 在新模型下通过端到端证明（历史状态，当前见页首）。Mathlib 公共缓存端点在 hina 返回 HTTP 403；已核验官方 Azure 缓存可访问，并使用其官方解包器处理对应固定源版本的产物。缓存缺失时 bootstrap 脚本仍会构建实际目标，不把缓存命令返回成功当作模型构建成功。

## 2026-12-01 第二阶段检查点

- 加入有限事件图、动态程序点、普通线程/异步/observer/boundary 来源，证明程序顺序无环。异步事件不进入普通线程程序顺序。
- 加入任意三维 grid/block/cluster 的线程枚举和 PTX 线性索引；尚未完成全部架构级 launch 合法性校验和分配布局。
- 普通 release/acquire、Fence-SC、CTA barrier 和单 launch API 同步已具有实际关系定义；异步模式、集体操作和完整协议仍待接入。
- 显式 proxy/alias fence 保留方向、scope 和覆盖字节范围。因果约束按字节实例化，以避免把部分范围的 fence 扩大到整个操作。
- full-CTA barrier 已有退出豁免、generation 顺序与参与规则，并证明未豁免线程的 arrival 与 return 同步。named-count/reduction 和 shuffle 仍缺额外规则。
- 最终观测的可见性已能从写入前的程序顺序、线程退出和 kernel 完成的 API 同步链推出。尚未组装完整 Consistent，尚未迁移 kernel。
- 本阶段继续区分类型/定理通过与语义审核完成；所有新增语义对应关系仍处于审核中。

### 必须保留的语义细节

- PTX 9.4 §8.2.4–8.2.5 将 vector/packed 访存拆为标量分量，分量顺序未指定。解释器必须保留所有允许的顺序，不能按分量编号强行固定一个顺序。
- 地址别名与普通虚拟范围重叠分开处理；数据竞争检测使用规范的访问重叠条件，rf/co 与 alias fence 还需保留别名映射。
- symbolic real 不是 IEEE 位模式；MMA/ldmatrix 的寄存器片段需要相应表示，不能把它们当作任意 BitVec，也不能无依据地支持论文明确不覆盖的浮点位重解释。
- 普通同步定义尚不包含异步 acquire/release 模式、隐式 proxy 可见性及集体操作的全部协议。普通关系组件不能单独充当完整一致性定义。

## 2026-12-01 第三阶段检查点

- Arithmetic/Instruction/Machine 接入标量算术、谓词、分支、特殊寄存器和任意有限步运行。它仍是统一解释器的标量后端，不能视为论文全部指令形式已实现。
- 整数除零/取余除零的结果明确由 oracle 提供；signed remainder 的规范允许差异通过固定 machine profile 表示；移位按规范限制到寄存器宽度。
- Addressing 明确保留 generic 窗口、所有者、地址空间宽度和转换；Memory 将标量 load/store 连接到 oracle、字节编码及实际读写事件。未初始化寄存器、错误类型、非法 PC、未分配/不对齐地址不能当作正常退出。
- Atomic 按 PTX 9.4 Table 41 检查标量类型/操作/限定符组合，并生成含实际读写字节的 RMW。目标 SM/PTX 版本校验、packed/vector 原子操作及完整 red 协议仍需完成。
- 普通向量/packed 访问尚待按规范拆成标量事件并保留分量顺序的不确定性，不能把 128 位普通 load/store 当作一个标量原子访问。
- 内存和原子后端尚待嵌入统一指令流并接通完整一致性规则。旧 kernel 仍未迁移，没有新增端到端 kernel 正确性声明。

## 2026-12-01 第四阶段：统一执行与观察构造（仍未完成完整模型）

- Unified 将标量算术、load/store/atom、fence/proxy/alias fence、CTA barrier 和 shuffle 接到同一谓词检查与 step；不满足类型/地址/已有形式检查时产生 fault，fault 不算退出。
- Execution 明确 K=(P,G,I)、每线程 oracle 和任意有限步数，合并事件列表仅分配 ID，不添加跨线程顺序。Complete 要求每个线程实际 exited。
- Observation 生成完成边界与逻辑 observer reads；覆盖域为每个已分配全局物理字节选择一个虚拟地址代表，并显式要求解析正确、无物理重复、覆盖所有全局别名。observe 直接取这些 read 的 payload。该代表选择与论文“覆盖所有已分配字节”的对应关系仍需语义复核，不能视为已经证明忠实性。
- Shuffle 实现 up/down/bfly/idx 的 lane、clamp/segment/membermask 计算，输入和 oracle 输出都记录在事件中；匹配代次检查参与者与实际伙伴输入。shfl.sync 不添加内存 sw。打包半精度寄存器表示、目标架构的收敛/UB 检查仍待完成。
- AsyncGroups 只实现 group 身份、首个后续 commit、动态 group 序号和 wait_group N 的应完成组，以及 full/read-only completion 的区分；尚无 copy/TMA/WGMMA 指令后端，不能运行这些指令或宣称异步语义完整。WGMMA 不自动继承 issuer 先前操作的顺序，bulk complete-tx 控制事件也不能获得此传递边。
- ProgramPoint 分离 event slot 身份与 phase 顺序，避免未来把枚举顺序误当成向量分量顺序。向量/packed 分解尚未实现，必须保留规范允许的分量顺序选择。
- 所有新组件的语义复核仍为 pending；完整 Consistent、mbarrier、TMA、MMA/ldmatrix、WGMMA、顺序 pipeline 与两个旧 kernel 的完整模型迁移仍未完成。

- 第四阶段补充：统一指令流已可记录 commit_group/wait_group，以及展开为 commit+wait 0 的 cp.async.wait_all 控制事件；.read 仅允许 bulkCopy。它们是控制事件，不代表尚未实现的 copy/TMA/WGMMA 数据指令已可运行。

## mbarrier 计数模块（正在构建，非完整协议）

MBarrierCounts 保留 v0/v1 的计数上界、signed tx-count、primary/conditional phase、8-bit reportValue 与 reportPredicate。expect_tx+arrive 合并更新后才检查完成；noComplete、到达下溢和 drop 后 expected=0 明确产生错误。已经检查“事务未清零不完成 phase”和 phase 前进后计数有效性；仍需对象生命周期、图上的操作顺序/phase 匹配、wait/token、report 更新来源、release/acquire 与隐式 proxy 可见性，之后才能接入指令流。

## 2026-12-01 第五阶段：mbarrier、公共内存约束和实数函数

- MBarrierTypes/Life/Protocol/Machine 已连接对象生命周期、每对象控制操作的原子序列、代次/lifetime、opaque token 来源、primary/parity wait、下一 phase 复用前的成功 wait 与实际指令事件。此原子序列只用于 mbarrier 对象，不把普通内存改为 SC 执行。
- successful_primary_wait_has_completed_phase 从实际图协议推导成功 primary wait 对应紧邻当前的已完成 phase；update_valid 证明所有成功计数更新保持规范计数有效性。
- 仍缺异步 complete-tx 与实际数据传输的来源绑定、v1 report-on 更新、完整 conditional 同步、与最终 base causality 的相容性及隐式 proxy 可见性。这些缺项不能由当前 primaryMBarrierSW 替代。
- MemoryAxioms 将 source/value agreement、coherence（含 morally strong 写的可比性与 racing 写不相关）、atomicity、SC-per-location、causality 放到共同的全局 no-mixed-size-race 条件下。它仍是公共内存规则组件，完整执行 Consistent 尚未定义。
- RealFunctions 使用固定 Mathlib 的实际 Real.exp/log/sqrt 定义；ex2 精确等于 exp(log(2)*x)，并证明其恒正及 ex2(0)=1。reciprocal/sqrt/log 的全域数学 totalization 与论文未公开实现的对应仍待复核；这些定义不构成 IEEE/NaN/Inf 数值语义声明。
- scripts/fetch_mathlib_cache.py 记录并处理官方缓存客户端已下载但未改名的 .part 文件：只处理本次已完成命令的新文件，检查 LTR3 与固定 Mathlib Git metadata 后交由官方工具解包；最终检查请求模块的 olean 实际存在。所有文件仍在当前 hina 项目的隔离目录。
- 完整解释器、完整一致性与两个旧 kernel 的迁移状态仍为未完成；语义对应检查尚未通过，不能将本次模块编译成功视为论文完整复现。

- 异步数据后端准备：Oracle 的答案区分 typed Scalar 与任意符号字节数组，普通标量读取拒绝字节数组；readOracleBytes 保留 transport 的符号实数碎片而不执行 float/bit reinterpretation。当前仍没有 cp.async 数据 opcode，复制粒度和分解顺序必须先与固定规范及论文逐项核对。

## 2026-12-01 第六阶段：cp.async 数据与组完成顺序

- AsyncCopy 接入 ca/cg、4/8/16 字节、src-size/ignore-src 和补零；cg 仅允许 size=16。source/destination 采用独立异步身份，数据事件不进入 issuer 的 po；cp.async 采用 weak generic proxy，未把整个复制声明为原子操作。
- 部分源复制仍按整个 cp-size 检查对齐，仅对实际源字节检查分配与窗口；目的补零区域不伪造源 read。零源无需 oracle 数据查询。
- CopyOrdering 给出同一复制的 read→write、issue→data 和 wait_group 应完成组的顺序，并证明 wait 后读取、CTA barrier 发布和 shared buffer 复用的因果链。不同复制/同组的效果不因事件列表排序而被强制排序。
- realBytes 将浮点零规范化为零字节，修正字节补零与后续浮点读取不兼容的问题；重新证明编码实数唯一性，并证明零填充表示实数零。非零值保留符号片段，仍不提供任意 IEEE bit reinterpretation。
- cp-size=16 的弱复制块与标量/向量内存粒度规则的对应仍需语义复核；当前不据此声称 ISA 语义包含证明已经完成。cp.async.mbarrier.arrive、bulk/TMA 及其完成事件不能被当前 copyBaseCausality 冒充。
- bulk complete-tx 与 cp.async.mbarrier 的隐式 arrive-on 不能把 issuer 所有先前普通指令经数据事件传递到其他线程的 wait。后续应将这种指令特定的完成可见性与可传递的 base causality 区分，按固定规范逐项实现。

## 2026-12-01 第七阶段：half packed registers 与 Ampere MMA

- Scalar 增加携带 exact real lanes 的 half/bfloat packed word。raw b16 可以保存一个 half/bfloat，raw b32 等可以保存相应宽度的 packed half；signed/unsigned integer 仍只接受实际 bits。该表示不暴露任意 IEEE 位。零整数 word 可作为相同宽度的浮点/packed 零使用。
- Packing 给出按 lane 排列的符号字节及 injectivity：全部打包字节相等可推出每个实数 lane 相等。
- MmaFragments 按固定 PTX 9.4 §9.7.16.5.8 实现 m16n8k16 的 A/B/C fragment 映射，并由 Lean kernel reduction 检查六个覆盖/唯一性定理。这里的 16/8/32 是 ISA 指令形状和 warp 组织，不是将某个 kernel 的 launch/layout 放进 Common。
- MmaMachine/MmaProtocol 连接半精度乘数、f32 accumulator/result、四个 oracle 结果与实际 warp 的 32 个事件。匹配检查同一静态 PC、format 和 generation；不要求各 lane 之前执行过相同步数。mma.sync 不增加内存 sw。
- mma16816Expected_is_product 证明按上述 owner 映射重建的输入片段计算标准 A×B+C；实际 kernel 输入来自内存的正确性仍需 ldmatrix/内存因果链证明。ldmatrix、Hopper WGMMA、TMA 与完整一致性尚未完成。
- 用户将正式进度报告间隔改为 60 分钟，并将构建/检查上限改为 timeout=1800 秒；长检查以日志/短轮询跟踪。

## 2026-12-01 第八阶段：m8n8.b16 ldmatrix

- LdMatrixMachine 支持 x1/x2/x4 及 trans，对接实际 16-bit shared-memory reads，输出 typed packed half/bfloat words；只使用参与线程提供的实际行地址，不假设行连续或统一 stride。
- LdMatrixProtocol 检查实际 warp 的 32 个相同静态 PC/qualifier/generation 事件，并把每个返回分量的源地址绑定到规范指定的 row supplier；普通字节 VA/causality 约束相应 read payload，不额外假设“期望矩阵读值”。
- EventOrder 是 oracle 提供的有限排列，区分程序事件身份与执行 phase，保留分量的未指定顺序；injective rank 的比较性质已经证明。没有把规范未指定的顺序固定为列表枚举顺序。
- row 地址按规范检查 16-byte alignment；当前 SM75 及更早架构要求所有 lane 地址均有效的额外 target 检查仍未加入，不能据此声称完整目标架构合法性。论文 Ampere/Hopper 使用路径仍需完整模型及端到端迁移验证。
- 完整 form/target/register/ABI 校验仍是缺项，尤其整数窄 load 对较宽寄存器的 sign/zero extension、参数和符号解析、cvta/cvt、地址窗口硬件有效性和完整 launch 限制。不能仅由当前后端编译成功认定这些已经处理。
- TMA descriptor 的 opaque 对象表示/2D 地址与 swizzle、WGMMA、bulk completion 的非传递可见性、完整 Consistent、顺序 pipeline（含 tensormap 边界例外）和已有 kernel 迁移仍未完成。

- 证明依赖审计扩为环境枚举：原始证明源文件先独立检查，再用 Lean 自身 collectAxioms 审核所有 Common/Kernels 模块及当前证明源中的 theorem declarations（包括生成的辅助定理），仅允许 propext/Classical.choice/Quot.sound。额外进行 native_decide 负向检查，确认其附加公理被拒绝。该枚举数量不是手写研究定理的数量，也不是语义忠实性证明。

## 2026-12-02 第九阶段：bulk 数据与 mbarrier 完成来源（尚非完整异步模型）

- BulkCopy 将非 tensor、非 multicast 的四种线性复制方向接到统一 step。weak 与 relaxed 的语义/scope 和 async proxy 保留；按 16-byte 元素运输实际 Oracle 字节，数据 read/write 不进入 issuer 的 po，chunk 枚举不制造彼此顺序。relaxed b128 的元素粒度来自 PTX 9.4 §9.7.10.28.4.1；weak 版本的分解粒度及与 race/taint 的对应仍须语义复核。
- incoming copy 生成与实际传输字节数一致的异步 mbarrier complete-tx，outgoing copy 使用 bulk group；两者没有共用错误的 wait family。BulkCompletionProtocol 验证 complete-tx 的来源和唯一性，MBarrierProtocol 负责其实际对象生命周期/phase/计数更新。
- BulkCompletion 区分“成功观察完成”与“acquire 发布可见性”。完成必须落在实际对象历史的同一 lifetime 和已完成 primary phase；conditional wait 还需实际 report/phase 对应。bulkRequestedBeforeRelease 是规范明确给出的充分模式，尚未声称穷尽所有异步可见性路径。
- 专用 bulkCompletionCause / bulkGroupCompletionCause 检查实际 copy effect、proxy、物理字节及 alias suffix；不把 data→complete-tx 放入可传递 BC。mbarrier_is_not_async_issue_order 已证明控制事件不能经 asyncIssueOrder 继承所有先前普通指令。
- CopyMBarrier 接入 cp.async.mbarrier.arrive：无 .noinc 时同步增加 pending（expected 不变），再由独立异步 arrive-on 抵消；.noinc 仅执行异步 arrive。CopyMBarrierProtocol 检查来源、唯一性、reservation 在同一 lifetime/phase 的 arrival 之前，以及实际 prior cp.async 的跟踪关系。
- 完成来源/隐式可见性组件尚未接入最终 Consistent；TMA tensor-map/2D 地址、swizzle、multicast、ignore_oob、cp_mask、v1 report-on 及完整目标架构合法性仍是缺项，不以默认值或回调替代。WGMMA descriptor/地址研究仍保留在后续原目标中，本次不按“终极要求”重排架构。
- Tests/MemoryModel/AsyncCopy.lean 增加 10 条局部语义回归：部分事务不能完成、全部事务完成并重置、tx 与 arrival 计数分离、wait 成功与 parity、proxy/scope 保留、默认 arrival 的零净 pending 效果、noinc 和计数溢出。它们检查组件，不能算作统一 Consistent 的端到端 litmus。
- scripts/check_proofs.py 将所有 Tests/**/*.lean 纳入独立 Lean 检查及全 theorem 依赖审计；源码占位扫描也包含 Tests。完整模型标志仍为 false，kernel 迁移仍为 0。

## 2026-12-02 第十阶段：descriptor 单位与 shared swizzle 数学

- Swizzle 将 CuTe Swizzle<B,4,3> 明确解释为 byte-address permutation，独立证明 source bits 不变、两次 swizzle 还原、单射性和每个 16-byte sector 内的字节位置不变。证明使用 Lean 普通逻辑/位向量引理，不使用 native_decide/bv_decide 的附加原生公理。
- WgmmaDescriptor 保留全部 raw 64 bits 并解析五个已定义字段，构造器仅主动置零未使用字段。已证明字段 encode/decode 往返、14-bit field 与 byte offset 的 16-byte 单位往返。base offset 的非零值不会被丢弃。
- wgmmaBaseFromPatternStart 按规范区分重复周期边界上的零值与其余位置的位提取值；32/64B 模式不能无条件套用 (start>>7)&7 代替整个条件规则。
- WgmmaLayout 按 PTX 9.4 canonical layout table 计算 8/16/32-bit 元素的 K/MN-major pre-swizzle byte offsets，并给出非 swizzle 的自然数地址（不截断溢出信息）。
- **尚未实现**：任意 raw descriptor（尤其非零 base offset）对应的完整 swizzled operand address。现有 canonical offset 与 pure XOR permutation 不能未经论证直接拼成地址解码器；也不能将 CUTLASS 辅助实现中的 base_offset=0 限制当作一般语义。WGMMA 的操作数事件、结果与同步后端仍未接入。
- SharedLayout 逐字节检查规范的三种 swizzle 表，并以官方 Figure 169/172 的 tf32/bf16 案例检查 LBO/SBO/元素单位。测试共 11 条；它们不构成 WGMMA 端到端证明。
- CUTLASS 源提交及 CUDA 13.4.2 Driver API/Programming Guide 补充资料按修订与哈希固定，PTX 9.4 仍是语义基准。后两份资料用于继续实现 TMA 的 opaque tensor-map、tile 地址、遍历与非零 swizzle 起点，不以当前未固定版本替换规范。

## 2026-12-02 第十一阶段：2D TMA tile 数据事件（范围仍不完整）

- TensorMap 定义非 interleaved、zero-fill 的 2D tiled map 属性，保留 global pitch、box extent、Y traversal stride 与 swizzle。实际 rows 按 ceil(boxHeight/stepY) 计算；传输计数按实际元素数计算，负 s32 坐标先做有符号边界判断，不转成巨大无符号地址。
- Tma2D 接到统一 step，读取 Oracle 给出的 typed opaque map，并生成实际 128-byte tensormap-proxy read。每个 in-bounds 元素生成 async-proxy source/destination 字节事件；OOB 元素不伪造 source read，也不消耗数据 Oracle，目的值为零。shared 地址使用 byte permutation 与实际 buffer 起点，因此不强制要求重复周期对齐；分配检查覆盖 swizzle 后实际地址。
- 一个 PTX tensor-copy instruction 用两个同动态指令的逻辑 agent：agent 1 的 descriptor-read 可被 bulk group 单独完成，agent 0 的 data 使用 mbarrier complete-tx。两个 issue phase 相同，没有根据事件枚举给它们加 po。async_effect_has_unique_issue 和 mbarrier_effect_not_group_completed 证明不能把 descriptor group 的完成偷换为 data 完成。
- **新增信任边界**：TensorMap2D 是 CUDA API 的 semantic opaque object，用 symbolic fragments 表示其抽象读取；没有伪造 CUDA 不公开的 128-byte 二进制编码。该表示与真实 API bytes 的对应、对象更新/混合字节行为仍待审核，不能宣称已证明完整 byte-level tensor-map 编码可靠性。
- 此后端目前仅处理上述 2D incoming tile、cta_group::1。其他 ranks、interleave/im2col、outgoing/scatter/gather/multicast、sub-byte padding、OOB-NaN、device tensor-map replace、override/report-on 与完整目标架构校验仍未实现。带额外转换的 tf32/FTZ descriptor 类型明确拒绝，避免将其静默当作原样复制。
- Tests/MemoryModel/Tma2D.lean 的 9 条组件测试检查 host 属性、ceil traversal、真实 completeCount、pitch、signed OOB、非零 swizzle 起点/分配跨度及 typed Oracle 区分。完整 Consistent、语义包含和 kernel 端到端迁移仍未完成。

## 2026-12-02 第十二阶段：复制与 primary mbarrier 的因果组件接合

- CopyAwareCausality 将现有 ordinary synchronization、异步 release/acquire 模式、primary mbarrier SW、copy issue/data 和 group-completion 顺序接到同一 base relation。
- bulk / cp.async.mbarrier 的指令特定发布关系保留在 byte/proxy preservation 层，不放进可传递 base closure；Observation 仍只能作为规范允许的前缀，整个 causality 不取任意传递闭包。
- ProxyOrdering 增加 source/destination bridge、alias leg、proxy preservation 和 cause 随 base 扩展保持成立的证明。ordinary_cause_subset_copy_aware_cause / copy_cause_subset_copy_aware_cause 证明已有普通同步、Observer/API 及 cp.async wait/barrier/reuse 因果链可进入新组件。
- 该组件仍不叫完整 Consistent，也不声称完整 async model。尤其 TMA完成→WGMMA async operand 可见性、WGMMA register fence/wait、conditional mbarrier 的全部同步路径以及其他未实现构造仍须继续接入和审核；不能把目前针对 generic destination 的充分发布模式当作全部路径。

## 2026-12-02 第十三阶段：WGMMA fragments、控制匹配与寄存器使用分析

- WgmmaFragments 覆盖 m64nNk16 的 N=8,16,...,256 scalar accumulator 布局，以及 Figure 151 的八个 A half/bfloat 片段。两个 ISA 最大域上的 inverse 定理由 Lean kernel reduction 检查，再用于任意合法 N 的覆盖/唯一性证明；没有 native_decide/bv_decide 原生公理，也没有将 launch 固定成一个 warpgroup。
- WgmmaControl 为 fence/commit/wait 保留静态 PC 和 wait pending，并检查实际 128 个同一 warpgroup、同一控制指令/限定参数/代次的事件。统一 step 已记录这些控制事件。wgmma.fence 只用于 register ordering，不产生普通 memory acquire/release/SW。
- RegisterAccess 从同一个 Opcode 的实际操作数生成寄存器读写 metadata，再以统一 run/tick 重建每个成功 prefix 的使用。false guard 只读取谓词，不假装读取/写入被跳过指令的操作数；fault 不获得完成的 register writes。该分析不重新执行一套 kernel 语义。完整 footprint 语义审核及 WGMMA 输入/输出 lifetime 协议尚待完成。
- 对 pinned CUTLASS 的 pointer_swizzle.hpp / mma_traits_sm90_gmma.hpp 联合核对：raw_pointer_cast 不施加 swizzle，指针解引用才施加；因此 descriptor start 是 raw pre-swizzle 地址，coordinate (0,0) 的物理访问不保证等于该字段。地址计算应先加 canonical byte offset，再应用 position-dependent permutation。
- WgmmaLayout 增加上述显式地址函数，保留所有 base 值，并证明 no-swizzle、base=0 与原始 byte-swizzle 的对应。**非零 base 的相对 pattern-origin 解释仍是基于规范文字的独立推导，语义审核 pending；不能把这些数学性质当成硬件包含证明。** 新测试将 base=0 的 raw-pointer 回归与非零 base 的解释测试分别标注。
- 10 条 Wgmma 组件测试检查最大/最小 N、A fragment 边界、raw pointer、TMA 非零 row phase、false guard 和 register-only fence。WGMMA operand/result 数据后端及其同步后产品约束仍未实现；当前没有新增完整 kernel 证明。

## 2026-12-02 第十四阶段：WGMMA 真实输入读取与 Oracle D 后端

- WgmmaMachine 接入 f32 accumulator/result 的 m64nNk16.f16/bf16 forms：A 可来自实际四个 packed registers 或 shared descriptor，B 来自 shared descriptor；保留 transpose、sign scale、predicate scale-d、destination tuple 和静态 PC。scale-d=0 时不读取旧 accumulator。
- 每个实际 shared 输入使用 descriptor 的字节地址生成 weak async read；不把 WGMMA 数据放入 issuer po，也不提供 automatic issue-order。WgmmaOperandMap 的 B 读取分配只是集体操作的逻辑事件身份划分，不是虚构的硬件 B register layout；已证明覆盖与唯一性。
- D 仍由 typed Oracle 提供并写入符号寄存器。WgmmaMatrices 仅重建记录的 A/B 输入并计算精确实数矩阵乘加，证明对应标准乘积；**尚未把这个函数无条件强加给 D**。同步完成后的 result rule 还需要实际 fence、寄存器 lifetime、group wait 与输入可见性条件。
- WgmmaProtocolCore 连接真实 128-lane group、同一静态 instruction/descriptor/layout 与实际每元素 byte-read payload，给出 data-read 不在 po 的定理；它不是完整 result/consistency 协议。
- RegisterAccess 区分普通 descriptor/predicate 参数使用与异步 A fragments / accumulator / result 使用，实际 scale-d 决定是否读旧 accumulator。分析继续只调用统一 run/tick 重建成功 prefix，不另建解释器或假设输入值。
- 新增 8 条 WgmmaData 组件测试，检查条件 register footprint、参数/异步寄存器角色、predicate 类型及真实输入乘加/sign/scale-d 的数学结果。它们没有通过完整 Consistent 验证 kernel。
- 仍缺完整 WGMMA register/result 及 memory visibility 协议、其他 dtype/shape families 的覆盖确认、非零 descriptor base 的规范对应认证、完整 Consistent / kernel composition / 旧 kernel 迁移。全部完成标志继续为 false。

### Stage 15: register completion and explicit proxy-fence qualifiers

`WgmmaRegisters.lean` reconstructs ordinary register uses from the unified execution and checks actual preceding WGMMA fences and completing commit/wait groups. The ISA default same-shape accumulator chain is exempted; A-fragment aliasing is not. These are computed guards for the later result rule, not assumed kernel preconditions and not a completed numerical protocol.

`ProxyFenceMachine.lean` lowers bidirectional async fences with all/global/shared::cta/shared::cluster qualifiers resolved from the actual issuing thread. Bidirectional fences have no invented scope. Tensor-map acquire fences retain their runtime generic-global 128-byte range and pointer-register use. `ProxyOrdering` checks the endpoint's actual virtual address against the qualified domain and range; a physical alias cannot turn a shared-only fence into a global fence. Existing base-inclusion lemmas still hold.

Source: pinned PTX 9.4 §§9.7.15.4, 9.7.17.7.1–3. The directional tensor-map release/acquire events are represented, but full release/acquire proxy-pattern assembly remains pending. Sync-restricted/fabric forms are not accepted by these instruction constructors. WGMMA shared-memory publication, guarded matrix result and full Consistent remain incomplete. Semantic correspondence is not certified.

### Stage 16: the copy's own release completion and an actual phase history

The old sufficient `bulkRequestedBeforeRelease` pattern must not be required for all bulk publication: it omits the valid order `arrive.expect_tx; cp.async.bulk; successful acquire wait`. `bulkAcquiringCompletion` now uses this copy's actual implicit complete-tx release, completed-phase observation and mutual synchronization scope. It does not require a later participating arrive. `bulkRequestedBeforeRelease` remains available as a separately named pattern, not an exhaustive visibility rule.

This follows pinned PTX 9.4 §§8.9.1.1, 9.7.10.28.2, 9.7.10.28.5.3 and 9.7.15.16.19: observing completion supplies the implicit generic-async fence; the complete-tx orders this copy's data, without transitively publishing arbitrary issuer predecessors. There is still no data-to-complete-tx BC edge.

`Tests/MemoryModel/BulkCompletion.lean` constructs actual issue/read/write/complete-tx/wait events and an mbarrier history. It proves all control transitions and the entire `MBarrierProtocol` predicate for that history, then derives copy-to-generic publication into the integrated copy causality. It proves that the old issue-before-arrive pattern fails for this history, while the own-completion rule succeeds. Failed/relaxed waits cannot publish the data. These 19 proofs are component regressions: no full-Consistent admission, kernel correctness or PTX-source inclusion claim is made.

### Stage 17: WGMMA memory paths and guarded numerical rule

`WgmmaOrdering.lean` binds each actual WGMMA read to its metadata and async identity. Explicit, covered async proxy fences order the WGMMA shared reads; WGMMA still receives no automatic issue-to-data edge. Completed inbound bulk copies can supply later WGMMA reads in the same CTA through the actual acquiring wait. A cp.async.mbarrier completion can cross to WGMMA through a subsequent explicit async proxy fence. Observed WGMMA group completion supplies the implicit async-to-generic bridge needed for generic buffer reuse. These publication paths remain nontransitive; only the specified ordering edges enter BC. Inclusion of the old copy causality is proved.

`WgmmaProtocol.lean` combines actual group membership, collective fence/commit/wait controls and a guarded result rule. Its guard is computed from ordinary register accesses, actual WGMMA fences, completing waits, untainted input reads and the no-mixed-size-race condition. The result rule reconstructs the real matrix product from the actual recorded fragments, with sign and scale-d handling. A kernel supplies no expected-output callback. A warpgroup/lane identity theorem establishes that the matched group includes the issuing thread.

The new 12 WGMMA event-path tests distinguish a real async proxy fence from a register fence, prove actual commit ranks, reject wait_group 1 as completion of the newest sole group, and derive generic buffer reuse ordering after wait_group 0. Three more bulk-history tests connect a two-byte WGMMA read to its containing completed 16-byte bulk transfer. The latter exercises the completion path shared by TMA, not a complete tensor-map descriptor/data execution or a 128-thread admitted WGMMA kernel.

Remaining: full Consistent assembly; source-to-step and numerical-guard correspondence; cross-CTA WGMMA operand publication; directional proxy-pattern assembly; nonzero descriptor-base review; other instruction forms outside this backend. Full-model and semantic-certification flags remain false and migrations remain zero.

### Stage 18: asynchronous agents at the API completion boundary

The paper's §3.4 orders every kernel event before synchronized observer reads, including async data events that are outside the issuer's po. `completionSW` now includes the edge from an actual async event to the matching launch's kernel-end boundary. `Completion.lean` derives its API-to-observer causality through the ordinary/copy/WGMMA cause inclusions. This relies on the logical completion boundary used for completed executions; it proves neither termination nor an assumed final value.

The completion-proxy component still excludes a tensormap destination. A new theorem proves that API synchronization alone cannot refresh that proxy, preserving the exception needed by future sequential composition.

`Tests/MemoryModel/Completion.lean` contains 12 proofs. It constructs an async global write, thread exit, kernel-end boundary and aliased logical observer read. It proves the async write is outside issuer po but ordered by API completion, inventories actual memory events, rules out races for the disjoint virtual footprints, and derives the observer payload from source/value/causality laws. That last theorem is conditional on the common MemoryAxioms predicate; no full-Consistent witness or kernel non-vacuity is asserted. Full Consistent, composition and migrations are still pending.

### Stage 19: descriptor-read completion differs from data completion

Pinned PTX 9.4 §9.7.10.28.6.2 includes reading a tensor map in both full bulk-group waits and .read waits. `bulkGroupCompletionCause` now admits a completed actual tensormap load as a source for following generic descriptor-storage reuse, in addition to async data effects. This is a read-before-overwrite relation, not a generic-to-tensormap refresh rule; the API tensormap exception is unchanged.

`Tests/MemoryModel/TensorMapCompletion.lean` provides 10 component proofs. A typed opaque tensor-map read and the data write have distinct logical agents and completion mechanisms. The fixture validates AsyncIdentityRules, computes the actual first commit/ranks and completes the descriptor read for either wait kind. It derives descriptor-read-before-generic-reuse causality and proves even a full bulk wait cannot complete the data suboperation registered with mbarrier. It does not assert a complete Tma2D execution, CUDA descriptor byte correspondence or full-Consistent kernel admission.

### Stage 20: one generated graph for all implemented constraints

`RelationWellFormed.lean` types rf/co endpoints and checks unique async origins. It proves that observation paths start at an actual write and end at an actual read, including paths through RMWs. These checks impose no global SC schedule and do not equate tainted oracle values to source values.

`ComponentConsistency.lean` collects rf/co/sc and construct matching into one witness, then checks the implemented construct protocols, serialization and MemoryAxioms on the same graph produced by the same ObservedExecution. WGMMA's computed result guard uses that graph's cause and the actual execution prefixes. No expected output, assumed observation or kernel-specific synchronization callback is supplied.

This is explicitly ComponentConsistent, not the final paper Consistent API. Named-count/reduction barriers and unimplemented directional proxy protocols are rejected by explicit form constraints. The previous directional bridge was too permissive: one release/acquire fence must not stand in for the required paired directional protocol. The ordinary bridge now requires a bidirectional fence. Directional tensor-map event lowering remains represented, but full paired release/acquire ordering is still under implementation. Full-model completion, semantic certification and kernel migrations remain false/zero.

### Stage 21: bidirectional proxy fences retain their CTA endpoint restriction

Removing the invented scope qualifier from bidirectional fences must not remove their non-generic endpoint's CTA restriction. The pinned mixed-proxy reference defines proxy-fence effect as the intersection with same-block operations: [alloy/ptx.als, lines 173–178](https://github.com/NVlabs/mixedproxy/blob/0807da29ac98d86a44179a65d430b78532e662b5/alloy/ptx.als#L173). The source bridge now requires SameCTA(source, fence), and the destination bridge requires SameCTA(fence, destination). Generic communication in the middle can still cross CTAs.

`Tests/MemoryModel/ProxyCTA.lean` constructs a genuine producer/consumer release-acquire flag relay. It proves the base path from the producer's global async fence to the consumer's async source read and proves byte coverage. Nevertheless that producer fence cannot act as the consumer's proxy switch. This five-proof regression would catch the missing CTA restriction. The prior component-build success did not certify this semantic property; the correction is included in this checked source revision.

### Stage 22: scoped directional generic-to-tensormap publication

`ProxyOrdering.lean` now keeps the bidirectional eight-path component separate from paired directional publication. A directional path checks actual release/acquire events, matching generic-to-tensormap direction, mutual scope coverage, an exact 128-byte acquire range, endpoint byte coverage, and SameCTA(acquire, reader). It requires either an existing base path between the fences or a real strong generic flag relay. The latter is a proxy-specific visibility path, not a new global BC edge. Alias-fence placement is restricted to the generic segments before the acquisition. Monotonicity/inclusion proofs retain the existing ordinary/copy/WGMMA connections.

`ProxyFence.supportedFor` and the shared component assembly now check the implemented resolved fence forms instead of rejecting all directional fences. The underlying step uses the runtime pointer for the acquire range. Single-fence publication is no longer treated as a bidirectional switch.

The pinned CUDA 13.4.2 programming guide, [§4.12.2.2.3](https://docs.nvidia.com/cuda/archive/13.4.2/cuda-programming-guide/04-special-topics/async-copies.html#usage-of-a-modified-tensor-map), explicitly requires the acquiring thread and tensor-map user to be in the same block. PTX 9.4 §9.7.15.4 supplies the directional release/acquire and range/scope rules. The existing guide snapshot/hash is already in sources.lock.json.

`Tests/MemoryModel/DirectionalProxy.lean` adds 16 component proofs: actual metadata/form checks, a strong relaxed-flag relay, positive paired descriptor publication into the integrated cause, and missing-fence, wrong-scope, wrong-range, wrong-CTA and wrong-destination-proxy rejection. This is not a complete tensor-map editing kernel or a full-Consistent source witness. Async strong-flag directional patterns, descriptor editing backends, cross-launch cache views and full semantic correspondence remain unfinished.

### Directional proxy alias-path boundary checks

`Tests/MemoryModel/DirectionalProxy.lean` adds ten aliased-descriptor component proofs. Virtual global addresses 2048 and 0 deliberately resolve to the same physical byte. An actual strong generic flag relay connects two CTAs. A producer alias fence before release or a consumer alias fence before acquire establishes the directional proxy path and the computed WGMMA-aware cause. Missing alias fences and alias fences after acquire cannot establish the tested program-order alias path. These are explicit event-graph component tests, not source-generated kernel executions or full-Consistent admission witnesses; the negative results apply to the specified base relation.

### Explicit mbarrier instruction legality versus internal completion records

`MBarrierInstruction.formValid` now separates the explicit ISA forms from internal object-control events: an explicit `mbarrier.complete_tx` is relaxed, whereas an implicit bulk-copy complete-tx remains release.cluster. Init/inval and wait retain their permitted shared::cta/generic forms; noComplete requires release.cta and cannot combine with expect_tx. Resolved shared object owners must belong to the issuer's cluster, with local-CTA ownership required for init/inval/wait/noComplete. A remote arrival cannot return an opaque state token, including through generic addressing. These checks run in the instruction backend before emitting events; the generic rejection theorems apply for arbitrary state, oracle and launch geometry. `Tests/MemoryModel/MBarrierForms.lean` supplies 28 legality, internal-versus-explicit, resolved-owner and token regressions.

Sources: pinned PTX 9.4 §§9.7.15.16.12–19, especially [complete_tx](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-mbarrier-complete-tx), [arrive](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-mbarrier-arrive), and [test_wait/try_wait](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-mbarrier-test-wait-try-wait). Target architecture availability, v1 report-on updates and full semantic correspondence remain separate unfinished obligations. These tests do not establish a full-Consistent kernel execution.

### cp.async backend event theorems and observed conditional completion

The actual `evalCpAsync` backend now calls `cpAsyncSourceCount` and `cpAsyncEvents`. The common proofs expose exactly one ordinary issue and optional source read plus destination write with async identities, retaining weak/generic data semantics. `evalCpAsync_nonempty` proves the complete successful backend result for arbitrary geometry/state/oracle when operand, footprint and oracle-byte checks succeed: one query, actual source bytes, padded destination and explicit events. `evalCpAsync_zero_source` proves the zero-source result without a source-memory access or oracle premise. `evalCpAsync_zero_oracle_independent` needs no address-validity premise and shows that even validation failures cannot make ignored-source behavior depend on the oracle. The cache-size and extent guards remain in the backend; no sequential heap or expected-output callback is introduced. Byte-decomposition/ISA correspondence remains unreviewed.

The copy-aware base now uses `mbarrierPhaseSW`: a release can synchronize with an acquiring primary or conditional wait only when the lifecycle identifies the observed completed primary phase. The old primary-only relation embeds into the new relation. This does not turn data-to-implicit-control publication into a transitive BC edge. Nine additional BulkCompletion proofs validate the zero-report conditional wait transition, the entire adjusted MBarrierProtocol control history, actual release synchronization and bulk-data acquisition, computed-base integration, and rejection of nonzero reports or the next unfinished phase. The nonzero-report guard fixture does not claim a reachable report-on kernel. Report-on production, full v1 conditional-phase correspondence, full Consistent admission and kernel migrations remain pending.

### Interpreter-generated component-consistency smoke witness

`Tests/Execution/GeneratedExit.lean` constructs an actual `ExecutionCandidate` and `ObservedExecution` for a one-instruction typed-IR exit program, for arbitrary launch geometry, machine profile and total initial memory. It runs the unified executor for one step per launched thread and proves completeness, the exact generated histories, event ownership and point uniqueness. One explicit common witness satisfies every field of `CandidateConstraints`, including all collective/async protocols and memory laws, on that generated graph. The allocation layout and global observation domain are empty; this intentionally exercises assembly satisfiability, not copy/value agreement, a parsed-PTX frontend, nonempty output memory, final paper Consistent or application-kernel migration. The initial-map frame follows from the defined empty-domain observation, not an assumed output rule.

The reusable foundation proves coordinate linearization and launched thread IDs injective, coordinate/thread enumerations duplicate-free, and event point uniqueness from a duplicate-free `filterMap`. These hold for arbitrary dimensions, not a fixed thread count. The smoke test does not claim that kernels using async or matrix features have been admitted to the full model. All full-completion and migration flags remain unchanged.

### Remote bulk completion to a WGMMA operand through an explicit local proxy fence

`bulkToWgmmaCause` now retains its same-CTA completion path and adds an explicit compound path: the copy's own acquiring mbarrier completion makes its async data visible to generic; the computed generic suffix reaches an actual fence; the destination proxy bridge belongs to the WGMMA reader's CTA, covers the actual byte, permits generic→async and precedes the actual matrix input read in the computed base. This does not add a data→implicit-complete-tx BC edge. A theorem extracts the required explicit fence when the data operation and matrix reader have different issuing CTAs; monotonicity is proved for all base relations.

`Tests/MemoryModel/RemoteBulkWgmma.lean` has 21 component proofs for a 16-byte shared-CTA→remote-shared-cluster copy and a two-byte f16 WGMMA operand. It checks all mbarrier control transitions and the entire MBarrierProtocol history, actual completion provenance, cluster-scope acquisition, explicit-fence input order and integration into computed cause. The tested descriptor points at the operand byte and its real-fragment payload agrees with the copied prefix. Missing fences and CTA-only waits cannot establish the tested remote completion path. This is a partial event fixture with one selected matrix input; it has no full 128-thread group/result proof, no parsed PTX kernel and no full-Consistent admission. The empty rf/co fixture is not asserted to satisfy all memory laws.

Source basis: pinned PTX 9.4 [§9.7.10.28.2 async-proxy completion](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#async-proxy) and [§9.7.17.4 WGMMA async proxy](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-async-proxy), together with mbarrier acquire scope and the same-CTA proxy switch. The composed path remains subject to full source/ISA semantic review; it is not a hardware-inclusion certificate.

### Reused source AST and kernel-reducible lexical/register utilities

The source frontend now reuses TxVerify's unmodified `Core/Source/Syntax.lean` (Apache-2.0, pinned revision and SHA256), alongside its already vendored parser. The stable literal and register utilities from the same revision's `Core/Source/Operand.lean` are adapted into `Frontend/Lexical.lean`: project namespace, an independent Literal datatype, unique-width lookup and duplicate/overlapping-bank rejection. The upstream memory model, assumptions, ISA 9.5 grammar and stricter instruction decoding are not imported. The resulting utilities compile in the project's isolated Lean 4.35.0 environment.

32 `rfl` regressions in `Tests/Frontend/Lexical.lean` check decimal/hex/octal/binary literals, typed unsigned negation, exact binary32 literal bits, overflow and malformed literal rejection, declaration order, widths, undeclared/noncanonical register names and overlapping declarations. They check utility evaluation, not translation correctness for complete PTX kernels. Full instruction decoding, entry ABI/directive/scoping validation and source→unified-execution correspondence remain incomplete. The source and axiom audits now include Frontend and verify the unchanged vendored syntax hash. No kernel migration is counted.

### Open semantic-review finding: hardware warp special registers

The pending ISA review found that the current pure `%warpid` / `%nwarpid` mappings are incorrect: `%warpid` may change during execution, and `%nwarpid` reports the maximum number of identifiers rather than the current CTA's warp count (PTX 9.4 §§10.4–10.5). Their geometric values must be replaced before claiming interpreter faithfulness. This finding is tracked as failed semantic review; compilation does not validate it. The geometric `ThreadId.warp` used to identify logical warp participants is a different concept and remains appropriate for grouping. Source instruction decoding will not claim these registers corrected until an oracle/placement implementation is checked. No full-model or migrated-kernel claim is made.


### Hardware warp identifier correction

The previously disclosed fixed `warpid = tid/32` and `nwarpid = ceil(blockSize/32)` mappings have been replaced. PTX 9.4 §§10.4–10.5 distinguish the hardware identifier sampled at a read from the virtual warp index computed from tid. The common machine's mov reads a u32 oracle sample, advances its query and records an ordinary placement-read event. Logical ThreadId.warp grouping is unchanged. PlacementRules constrains those records on the same candidate graph using one device identifier capacity and metadata-only placement epochs: launched-thread ownership, positive capacity, sample correspondence, bounds, uniqueness between different logical warps in the same CTA and uniformity within one warp/epoch. Epoch order follows placement reads' po; it does not interleave memory or add SW/BC edges.

Tests/Execution/Placement.lean supplies an admissible metadata fixture where a warp changes its sampled identifier from 5 to 9, while device capacity 16 exceeds the CTA's two logical warps. It also checks actual read/mov event/query/store behavior, malformed oracle responses, capacity violations and absence of a memory facet. GeneratedExit's universal common witness now discharges the added placement field from its actual event inventory. These are component checks; source cvt/target validation, full hardware inclusion, final Consistent and kernel migration remain pending.


### Partial cp.async source-to-event connection

Frontend/Operands.lean and Frontend/Async.lean add reducible source operand and nonbulk async decoding into the unified Opcode vocabulary. The accepted cp.async spellings preserve cache choice, 4/8/16-byte size, full/partial/ignored source, predication and addresses. Commit/wait/all and cp.async.mbarrier.arrive map to their actual separate completion constructors; .read is accepted only on bulk-group waits. Malformed widths, counts, addresses, ambiguous names, relocation overflows and unsupported forms are errors. Tests/Frontend/Async.lean contains 37 checks including the decoded actual data-event connection. Full source entry/ABI/target validation, bulk/TMA source lowering, final Consistent and end-to-end kernel migration remain unfinished.


### Bulk/TMA source forms and actual completion event assembly

Frontend/Bulk.lean adds partial source lowering for implemented linear bulk transfers and incoming tiled 2D TMA, with a copy-family dispatcher that keeps group-control forms distinct and does not retry malformed transfers as other instructions. Scope/type/cache/completion and tensor coordinate/ownership metadata are preserved; unimplemented modifiers/forms are errors. Common/PTX/Tma2D.lean now uses tma2DEvents as its actual shared event assembly. Eight generic theorems expose the data mbarrier issue, independent descriptor bulk-group issue, descriptor read, implicit release.cluster complete-tx with map.transferBytes, event inventory, length, distinct agent identities and completion outside po. These are interpreter/event facts, not an assumption that the candidate has completed.

Tests/Frontend/Bulk.lean adds 35 component checks, including accepted routes/control forms and rejected wrong mechanisms, strong-copy type/scope, coordinate widths/counts and unsupported features. Full source/ISA and target validation, full Consistent, sequential composition and kernel migration remain unfinished.


### Preserved per-kernel source syntax

Pinned source serialization utilities are now reused with documented import/naming/Unicode/namespace/IO adaptations. Both existing kernels own a generated Ptx.lean with the exact PTX source hash and preserved syntax; the shared audit compares regeneration, and the default library builds these ASTs. Seven cross-language preservation/rejection tests include four actual generated Lean fixtures. Python translation remains an external trust boundary. Adding an AST does not migrate the existing historical local proofs; both full-model migration counts remain zero.

A further semantic review found that ordinary generic stores do not yet reject a resolved constant destination and strong ordinary loads/stores lack the resolved global/shared space restriction. This is tracked as a failed review finding pending the isolated correction; volatile.local must remain allowed.


### Resolved ordinary load/store state-space correction

The previously disclosed ordinary-memory legality finding is corrected in the common runtime. After address resolution, ordinary stores reject constant and entry-parameter destinations. Relaxed/acquire/release/acqRel ordinary accesses require global/shared storage; volatile permits global/shared/local, while weak readonly loads remain allowed. Valid volatile.local operations are preserved. Function-parameter frame namespaces are distinguished from kernel-entry parameters; complete function ABI/call support is still unfinished.

Common/PTX/MemorySpaceRules.lean proves three actual backend rejection theorems: invalid resolved load semantics, a resolved readonly store destination, and invalid resolved store semantics. Premises cover only operand/oracle/address validation; they assume no output heap or expected result. Tests/MemoryModel/OrdinarySpaces.lean checks 23 normative allowed/forbidden/boundary cases. Full source/target/ABI/lifetime and physical-alias correspondence remain open, as do final Consistent and all kernel migrations.


### Entry integer/control/memory source decoder expansion

Frontend/Scalar.lean and Frontend/Memory.lean extend the reducible source path to basic entry integer/control/memory instructions and scalar atom. Source special registers, register widths, product destination width, comparison destinations, exact label targets, ordinary memory space/scope, atomic old-value destination/sink and CAS replacement are preserved. Entry ret is explicit context-specific termination; device calls are unfinished. Unsupported qualifiers/arity/types, integer literals used as floating constants, reduction/wide/vector forms and other missing source semantics fail explicitly. Fifty-six Lean source regression proofs check the new boundary. Whole-module declarations, ABI/target validation, remaining source families, final Consistent and kernel migrations remain unfinished.


The partial flat entry-body pass now derives register declarations, instruction-indexed labels and common instruction lists. It has proof-carrying extraction from a successful result and no default error program. Eleven source-body regression proofs check source label counting, branch decoding and rejection of unsupported/ambiguous bodies. Isolated existing-source checks yield 13 common instructions for TwoThreadAdd and 15 for SimpleMegakernel with explicit parameter-address tables. Full ABI derivation, target/header/launch checks, remaining source families, full Consistent and all proof migrations are still unfinished.

### Parameter declarations and admissible storage placement

Frontend/Parameters.lean preserves scalar/array parameter declarations, separate storage and pointee alignments, pointer space, default pointee alignment four, byte extents and declaration uniqueness. Its canonical packing constructs one possible aligned placement. ParameterLayout.validFor separately admits any matching, disjoint, aligned, bounded placement; universal proofs must not silently assume the canonical witness is the unique driver ABI. Explicit parameter symbols refer only to that selected explicit-param storage layout, not generic parameter views or the pointer values stored in the slots.

Twenty-seven Lean regression proofs check valid metadata, by-value tensor-map storage, register-bank-style names, malformed declarations and distinct legal/illegal placements. Pure parsing patterns are adapted from pinned Apache-licensed tx-verify Decode.lean, with provenance recorded. Full module/target/launch/ABI integration, semantic correspondence and all complete-model kernel migrations remain unfinished.

### TMA descriptor-read completion from the actual data mbarrier phase

Common/PTX/TmaCompletion.lean closes a descriptor-reuse omission. PTX 9.4 cp.async.bulk.tensor's completion table distinguishes completion of the entire transfer through mbarrier from optional earlier descriptor-read completion through a bulk group. The new relation pairs agent-0 mbarrier data and agent-1 tensormap reads of the same issuing thread and dynamic instruction. A successful, scoped acquiring wait that observes the data's actual complete-tx phase consequently completes that descriptor read.

This is added to copy-aware and WGMMA-aware byte/proxy causality as a nontransitive read-to-generic-reuse rule. It neither refreshes a future tensormap read after a generic write, publishes an unrelated issuer prefix, nor inserts data-to-control BC edges. Nine generic proofs include the actual tma2DEvents builder connection, successful/acquire requirements, failed/group-wait rejection and the no-refresh boundary.

Twenty fixture proofs check the real opaque-object transitions, phase observation, descriptor pairing, storage reuse and both causality assemblies, plus relaxed/failed waits, a bulk read-only group wait, no-refresh and complete-tx exclusion from issue-order. This is deliberately a partial event/control fixture, without a full TMA data-element inventory or rf/co witness. Successful whole-evaluator provenance, semantic correspondence, final Consistent and all kernel migrations remain unfinished.

### Actual successful evaluator provenance

Common/PTX/MemoryAccessRules.lean inverts the successful common constructor: its byte payload is preserved, translation agrees with the resolved address, footprint size/alignment/contiguity are checked and every byte is allocated. Common/PTX/BulkExecutionRules.lean inverts actual evalBulkCopy success in both directions. It exposes the actual chunk subcomputation, transfer size, query progression and emitted inventory: outgoing copies use a bulk group; incoming copies issue mbarrier completion with the same size and identity.

Common/PTX/TmaExecutionRules.lean similarly inverts successful evalTma2D, preserving the actual tensor-map oracle read, descriptor-read call, element subcomputation, resulting query and event assembly. Its descriptor-read inversion exposes the actual 128-byte memory-access constructor, while the last-event theorem identifies the copy's own release.cluster complete-tx with map.transferBytes. None of these six generic facts assumes an expected output heap or successful completion of the execution candidate.

These proofs strengthen the interpreter-to-event boundary. They do not establish whole-kernel consistency, a valid complete source/launch ABI, hardware inclusion or a migrated application proof. Arbitrary chunk data inventories, constructive async examples and contextual graph bridges are being developed separately.

### Arbitrary bulk-copy data inventory and contextual completion ownership

BulkCopy's actual loop now calls the extracted bulkCopyChunk, with a kernel-checked definitional decomposition of the original chunk loop. BulkDataRules proves every emitted event comes from an actual successful chunk, that n chunks emit exactly 2*n data events, and that each read/write pair carries the same sixteen symbolic bytes obtained at the actual oracle query. The shared oracle constructor and successful memory-access construction facts supply lengths and byte identity. List positions still add no inter-chunk memory ordering.

TmaEventProvenance shifts the actual data/descriptor pairing into arbitrary surrounding event inventories. AsyncCompletionProvenance similarly identifies incoming bulk and TMA complete-tx events in the surrounding graph, using actual evaluator success and emitted byte counts/identities. These prove bulkCompleteTxOf ownership; phase completion and acquiring publication still require the separate actual mbarrier lifecycle/wait rules. No data-to-control BC edge is inserted.

Tests/Execution/BulkData.lean uses finite global/shared allocations to construct an actual successful outgoing chunk and full copy instruction. It also checks wrong oracle size, nonmultiple transfer extent, destination misalignment and zero-size oracle independence. These local witnesses do not claim full Consistent or parsed-kernel admission. Full TMA element accounting, whole-kernel witnesses, semantic correspondence, final Consistent and all application migrations remain unfinished.

### TMA element provenance, zero-fill and exact accounting

The actual incoming tiled 2D loop now calls tmaElementStep. TmaDataRules proves a definitional decomposition of that loop, actual normal and OOB element inventories, preservation of the same symbolic bytes across each inbounds read/write, zero payload for each OOB store, and per-element/whole-OOB oracle independence. Every final data event is traced back to an actual successful element step. These are derived interpreter facts, not expected-result callbacks.

Let E be map.elements and R be the source-bound test count over those E elements. A successful element loop consumes R source-byte queries, in addition to the initial one reserved for the opaque tensor map, and emits E+R data events. The actual full instruction consequently advances query by 1+R and appends E+R+4 events: two issue records, one descriptor read, the element data and the implicit complete-tx. Its completion byte count remains E*element.bytes, including zero-filled destination elements. List enumeration does not introduce inter-element po.

Fifteen accounting regressions cover a 32-byte destination tile with sixteen source reads, fully OOB signed/row origins, a fully inbounds tile and row-stride-two traversal with a final OOB row. Seven further finite-allocation facts construct actual successful zero-fill element and full TMA instruction results. The latter reads a 128-byte descriptor, emits two 8-byte zero stores and its own 16-byte complete-tx, consuming only the map query. It is an interpreter witness; full control lifecycle, rf/co/Observer consistency and source/target admission are separate obligations. The generated initialized/arrived/copied/acquired/exited control sequence is being developed. Final Consistent and all application migrations remain unfinished.

### Unified generated TMA execution and actual object protocols

Tests/Execution/TmaZeroFill.lean now executes a five-instruction typed program through MachineState.run: initialize, arrive.expect_tx, TMA, acquiring parity wait and exit. It proves Complete for every thread of the concrete one-thread launch and every machine profile. Exact thread/execution event theorems derive the inventory from those real interpreter results. A reduced graph is proved equal to the generated graph; it is a normal form used for finite getter proofs, not another interpreter.

The object witness uses explicit lifecycle states, including sixteen pending transaction bytes and the completed next phase. Successful transition proofs check each state. The generated graph satisfies MBarrierProtocol and BulkCompletionProtocol, its successful wait observes this copy's actual complete-tx in the same lifetime/phase, and both zero stores plus the same TMA descriptor read obtain their respective acquiring-completion relations. The complete-tx remains outside asyncIssueOrder.

Forty added fixture proofs establish those facts. They do not provide full rf/co or Observer consistency: this graph intentionally uses false rf/co for object-protocol checks only. Source decoding, module/target/ABI admission, final Consistent and all kernel migrations remain unfinished. No full-paper application proof is claimed.

### Actual mbarrier source decoding and parsed TMA body connection

Frontend/MBarrier.lean decodes the implemented explicit init/inval, arrival/drop/expect-tx/noComplete, transaction update and token/parity wait forms into the same common MBarrierInstruction executed by MachineState.step. It preserves qualifiers and documented omitted defaults, validates common form rules, checks operand/destination widths and retains source predicates. Unsupported report/multicast forms are rejected. Runtime ownership still decides whether a shared::cluster target is local and may return a token. Thirty-eight Lean regressions cover accepted forms, malformed modifiers/operands, remote-token rejection and false-predicate skipping without an oracle/object access.

Tests/Execution/TmaZeroFill.ptx supplies actual text with one predicate-register declaration and five instructions. The pinned parser and unmodified exported source AST are compiled as their own Lean module; a separate proof module decodes that AST to exactly the existing five-instruction program. It then rechecks all forty-seven actual evaluator, run/Complete, object-lifecycle and completion proofs on that same program. The source-to-IR equality and key execution/completion proofs are included in the cross-language harness's standard-three-axiom check. Eight Python tests, including five generated Lean fixtures, exercise this boundary.

This establishes a concrete text/body-to-execution connection. It does not verify the external parser/serializer, full assembler grammar, module/header/target/version admission or host parameter/address ABI. Architecture-specific count-form admission, optional reports and multicast remain open. The literal-address fixture is an abstract finite-allocation model example, not a GPU launch claim. Full rf/co/Observer consistency, final Consistent and all application migrations remain unfinished.

### Actual TMA Observer coverage, conflict analysis and conditional global frame

The same TMA execution now has a separate ObservedExecution whose domain contains exactly one representative for every one of the 128 allocated global descriptor bytes. Coverage, address resolution and physical uniqueness are proved, without shrinking global allocation or replacing the descriptor with constant memory. The resulting event list is proved to be the existing generated execution/boundaries followed by those real synthetic observer reads. Its rf/co/sc parameters remain arbitrary.

Twenty-two added fixture proofs classify actual writes as the two computed shared zero stores, establish their distinct nonoverlapping ranges, classify reads as descriptor/global observer reads, and derive absence of conflicts and mixed-size races for any selected relations. These are event/footprint facts rather than assumptions of the expected result. Source existence, Value Agreement and the absence of a write to each observed global byte imply its initialization value. The resulting global frame follows from common MemoryAxioms, with their applicability obligation discharged, and hence from ComponentConsistent if such a witness is supplied. An observer assigning bits 99 to the descriptor cannot satisfy those common memory axioms.

This is a conditional frame result, not a complete consistency-existence witness. The all-OOB transfer writes shared memory; the observed global frame concerns its descriptor allocation, while bytes outside the global domain are framed by the existing Observer definition. The original false-rf/co graph remains solely the object-protocol fixture; no claim is made that it is consistent. Full CandidateConstraints construction for the observed graph, final Consistent, full source/launch admission and all kernel migrations remain open. The cross-language source harness rechecks all sixty-nine fixture proofs on the exact decoded program.

### Explicit TMA memory relation witness under computed causality

Forty-three added fixture proofs construct rf/co from actual endpoints: every actual descriptor/observer read selects initialization; co relates initialization to each actual shared store, with no invented executed initialization event or write/write ordering. The descriptor payload is proved to equal the 128 initialized symbolic tensor-map fragments, and the singleton observer accesses are proved to recover their actual initialized physical bytes. Endpoint typing, source existence/uniqueness, Value Agreement and coherence structure are proved for these concrete relations.

The chosen graph has no communication/Observation edge, since it reads global bytes and only writes distinct shared ranges. Program-order, API completion, actual mbarrier phase SW and permitted async issue edges are proved forward in this finite witness. The computed copy-aware and WGMMA-aware base closures preserve that strict ranking. This is a witness-specific proof, not a new global SC or acyclicity requirement. All proxy-cause branches are then checked to exclude a self cause on either actual async store; API optional prefixes/suffixes use the same real base relation. This discharges the explicit noSelfWriteCause premise of an intermediate memory lemma.

The final actual_memory_axioms theorem covers every implemented EnabledMemoryLaws field using the actual computed wgmmaAwareCause, rather than an empty or supplied expected-result relation. The no-mixed-size applicability proof is independently available. The cross-language fixture now rechecks all 112 proofs on the exact decoded program. This checkpoint does not yet assemble the other CandidateConstraints fields into one complete witness; final Consistent, semantic correspondence, full source/launch admission and all application migrations remain unfinished.

### One observed generated TMA execution satisfying all component constraints

Forty-one further TMA fixture proofs assemble the same concrete rf/co/sc and mbarrier lifetime witness with the actual generated execution plus its complete 128-byte global Observer domain. Ownership, program-point identity, async origin uniqueness and issue/effect identities are checked. Appending observers is proved to preserve the actual control views. MBarrierProtocol, full-base mbarrier serialization and BulkCompletionProtocol hold on this observed graph. The absence of other constructs is proved from the actual event inventory and discharges their protocol fields. No missing component field is assumed.

actual_all_candidate_constraints constructs the entire CandidateConstraints record. generated_tma_complete_component_execution consequently constructs an ObservedExecution satisfying Complete and ComponentConsistent for every profile of this concrete launch. Both zero data stores and the descriptor read also have their actual acquiring-completion proofs on this SAME observed graph. The global frame follows through the generic component-to-memory reasoning. The cross-language source fixture now rechecks all 153 TMA proofs on the exact decoded five-instruction program.

This is a constructive assembly result for the implemented foundation. ComponentConsistent retains its existing limited meaning; it has not been renamed to final paper Consistent. The fixture is an all-OOB incoming 2D copy with shared data writes and globally observed descriptor storage. Full source-module/version/target/ABI admission, PTX/hardware correspondence, final model completion and all application migrations remain unfinished.

### Ordinary incoming bulk data and own completion

Eight additional BulkData facts exercise actual global-to-CTA instruction execution for EVERY Fin 16 -> SymbolicByte payload. Checked source/global and destination/shared accesses produce the actual read and write inventory with precisely those same input bytes, including symbolic fragments and nonzero values. The full instruction consumes one byte-payload query and emits its own 16-byte release.cluster complete-tx. That completion is bound to its own issue through the actual successful-evaluator/context provenance theorem. Missing mbarrier and wrong oracle-byte-size paths are rejected.

These ordinary bulk facts are local interpreter/provenance witnesses. Their local graph deliberately uses false rf/co and is not a complete consistency witness or initialized mbarrier lifecycle. In particular, emitting complete-tx alone does not establish publication to an acquiring consumer. The fully assembled observed TMA fixture above is the separate constructive component-consistency result.

### Actual parsed polling consumer and async-write-to-load causality

A consumer variant in the same TMA fixture family retains the full 128-byte global descriptor allocation and adds a separate 8-byte global output allocation. Its source initializes/arrives, issues TMA, polls try_wait through a predicated backward branch, then performs a genuine shared u64 load and writes that register to global output. A failed wait returns to polling; the load is not placed after an unchecked try_wait.

Forty added proofs check every new finite-footprint constructor, execute the real load/store interpreter, and construct an eight-step first-success candidate family for every bits64 load result. Register payloads and emitted store bytes come from that actual oracle load. The complete Observer domain has all 136 global bytes, with coverage, resolution and uniqueness proofs. Its actual graph is the same generated program plus these observers. Exact complete-tx, phase observation, scope and acquiring data completion on that graph imply computed wgmmaAwareCause from every byte of the first TMA zero store to the actual generic shared read. No expected read/output value is a hypothesis of that causality theorem.

The second real PTX body, including both register declarations, label/backedge and negated guard, decodes to exactly this eight-instruction consumer. Nine Python tests now cover six generated Lean fixtures and both actual source/body-to-program connections; generated source modules are still left unchanged. The full combined fixture contains 193 theorem declarations.

This checkpoint proves a first-success candidate family and actual byte-causality consequences. It does NOT yet prove the load result/output is zero, assemble this consumer's full CandidateConstraints witness, or quantify correctness over arbitrary execution oracles and finite polling lengths. Deriving the reached-load successful-wait invariant and excluding incorrect scalar/output values remain separate work. The earlier TMA-only observed joint witness remains the completed component assembly example. Final paper Consistent, semantic correspondence, full launch admission and all application migrations remain unfinished.

### First-success consumer values from actual memory rules

Forty-three further consumer proofs classify every actual write/read and its physical range on the SAME generated 136-byte observed graph. The shared load has exactly the first TMA zero store as a possible executed writer. Its acquiring copy-completion cause holds for every overlapping byte. The actual global store is ordered to its corresponding synthetic observer through its program-order exit and API completion, using the generic memory rules. Different shared ranges, descriptor storage and output storage are proved disjoint. Every actual write/read conflict is causally ordered; distinct writes cannot overlap. Thus noDataRace and noMixedSizeRace are derived for every selected rf/co/sc, rather than assumed to enable the axioms.

Common source existence, coherence initialization, Causality and Value Agreement force every shared-read byte to the actual TMA zero-store byte. Integer-byte injectivity then forces the real bits64 oracle load to zero. The computed global store and API-synchronized observer give first_success_observed_output_zero for each of the eight allocated output bytes. first_success_descriptor_frame preserves all 128 descriptor bytes. A nonzero load answer cannot satisfy these computed MemoryAxioms. No expected read, output payload, last-writer rule or synchronization callback is introduced into consistency.

Control-view/physical-layout facts also prove the actual consumer MBarrierProtocol and BulkCompletionProtocol, including initialized object states and its own 16-byte complete-tx. These use the real graph; appending the output load/store and observers does not substitute the old object-only graph.

The resulting value/frame theorems quantify over the first-success candidate family's scalar load result, observed payloads and relations. They still fix its tensor-map answer and successful first wait. They are not yet a universal theorem over arbitrary execution oracles/polling lengths. A constructive consumer memory-law/full CandidateConstraints witness is still a separate outstanding obligation at this checkpoint. The shared TMA fixture now contains 236 checked theorem declarations; both real source-body connections remain covered by the nine cross-language tests. Final model correspondence, paper Consistent, full launch admission and all application migrations remain unfinished.

### First-success consumer constructive joint witness

Eighty-eight further facts construct one actual complete first-success consumer execution together with all CandidateConstraints fields on its full 136-byte global Observer domain. The scalar load and emitted output store come from the interpreter, and the observed output bytes are zero. The descriptor frame preserves all 128 descriptor bytes. consumer_complete_component_execution assembles Complete, ComponentConsistent and that concrete output in one theorem.

The witness reads the shared bytes from actual TMA write 7 and the output bytes from actual global store 12; descriptor reads use initial storage. Each chosen source's actual value is proved by event/read inventory, not introduced as a consistency callback. Explicit rf/co endpoint laws, coherence structure, SC-per-location, single-copy atomicity, Causality and all other MemoryAxioms are checked under the actual computed wgmmaAwareCause. The noMixedSizeRace guard is discharged. In particular, this is not a vacuous memory-law witness.

The proof also constructs ownership, program/async identities and slots, mbarrier state protocol and serialization, own bulk completion, and every remaining CandidateConstraints field. Actual event-inventory absence proofs discharge unused constructs. Finite forward ranks validate this selected witness only; they do not strengthen the shared weak-memory model to global sequential consistency or add the paper-omitted no-thin-air axiom.

The combined fixture now has 324 theorem declarations, and both real PTX body connections are rechecked through the existing cross-language tests. This closes the earlier outstanding first-success consumer witness obligation. It still fixes the tensor-map answer and first wait success. Universal reasoning over arbitrary execution oracles, matching choices and finite polling lengths remains unfinished, as do final paper Consistent, full source/launch ABI admission, semantic correspondence and all application migrations.

### Unbounded polling control and actual delayed completion

The same source consumer now has interpreter proofs parameterized by every natural-number count n of failed waits. Each failed try_wait is followed by the real predicated backward branch. A true try_wait falls through that branch, executes the shared register load and global register store, and exits after 8+2*n instructions. No fixed loop bound is imposed.

Beyond constructing these oracle families, arbitrary_oracle_control_shape classifies every finite interpreter prefix for ANY oracle whose query-zero tensor-map answer is the fixture's initialized map. Wrong wait/load answer types lead to persistent faults. complete_run_has_polled_exit and complete_candidate_event_normal_form therefore derive, from actual exit/Complete, an n and scalar value together with the complete real event normal form. arbitrary_complete_run_has_success_event derives the actual true wait; it is not an extra premise or a first-iteration assumption.

The resulting pollingGraph comes from the actual polling execution and unchanged full 136-byte Observer domain. Its own async issue and complete-tx retain their exact provenance. delayedMatching uses the object history init, arrive.expect_tx, n failed waits, own complete-tx, true wait. This intentionally places failed waits BEFORE complete-tx in object history despite the smaller numeric ID of the async complete event. Separate proofs establish history uniqueness and coverage, all count transitions, program-order compatibility, token rules and primary-reuse rules, yielding polling_delayed_mbarrier_protocol on the same graph.

polling_zero0_to_load derives the actual byte-sensitive wgmmaAwareCause from each byte of the TMA zero write to the real generic load, for every n and arbitrary selected rf/co/sc and observed values. Completion observation, release/acquire scope, real shared address resolution and wait-to-load program order are proved dependencies. The matching used here is checked by the complete mbarrier protocol above. Failed waits cannot serve as observesBulkCompletion or bulkAcquiringCompletion endpoints under ANY matching.

The complete-run normal-form theorem still assumes the correct map answer, rather than deriving it from descriptor reads. Arbitrary-matching value correctness and full rf/co/MemoryAxioms/CandidateConstraints construction for arbitrary polling lengths remain unfinished. These additions do not turn ComponentConsistent into final paper Consistent and do not complete any application migration.

### Polled values and control without a map assumption

The fixture now has 472 theorem declarations. PollingValues proves the real read/write inventory, noDataRace, noMixedSizeRace, scalar load zero, observed output zero and the 128-byte descriptor frame for every natural-number polling length. These value theorems use the actual computed MemoryAxioms and the independently checked delayedMatching. They quantify over scalar answers, observed payloads and rf/co/sc rather than assuming the expected output.

A separate UnknownMap proof removes the map-answer premise from CONTROL reasoning. The actual successful TMA evaluator is proved to preserve registers/status and advance pc/instruction. Every subsequent finite prefix has the polling/load/store/exit shape of that real result state. complete_candidate_events_without_map_assumption therefore derives, from Complete alone and for ANY oracle, an actual successful TMA seed and the exact event normal form with some finite number of failed waits, a real successful wait, a real scalar load, its register-fed store and exit. Incorrectly typed or rejected answers fault and remain faulted. No map, load value or wait-success answer is supplied as a premise of this theorem.

The control theorem does not yet prove the unknown map equals initialized descriptor storage, nor establish universal value correctness for every legal matching. Full CandidateConstraints assembly for arbitrary polling lengths also remains unfinished. The earlier first-success complete joint witness remains the constructive assembly result. No application is counted as migrated.

### Generic TMA input and access-shape inversions

evalTma2D_checked_inputs extracts actual successful map reads, supported transport formats, valid host metadata, typed x/y operands and the real origin-alignment check. evalTma2D_control_frame establishes the unchanged registers/status and advanced control counters. The element-step and full element-loop access-shape theorems use actual successful readOracleBytes/makeMemoryAccess provenance: in-bounds reads/writes and OOB zero writes have exactly the map element byte width and natural alignment. They do not assume destination payloads or a completed copy.

Generic well-formed memory-facet and aligned-overlap lemmas show when overlapping equal-size naturally aligned virtual accesses cover the same interval. They introduce no alias equivalence, global order or new memory constraint. The fixture's signed -2 coordinate is separately proved, from the actual origin check, to require eight-byte elements on successful execution. This is a kernel-specific consequence, not a shared-ISA restriction and not an assumption of the u64 map type. These facts support the still-unfinished descriptor-memory bootstrap needed to remove the map assumption from value correctness.

### Source checking and exhaustive audit without repeated dependency scans

Each run freshly compiles Common/PTX/Verify, Frontend/Verify, every Tests source and every kernel Proof to a new isolated module tree. It links the current Lake-built dependency objects read-only so Lean can resolve complete project namespaces. A checked source's object and companion links are removed before compilation; the result must be a fresh regular file. All resulting checked modules are imported into one environment, where the UNCHANGED Lean dependency collector audits every project-owned theorem, including private/generated declarations, against the same three permitted standard axioms.

On baseline bc96c4d the new workflow checked sources and audited dependencies in 332 seconds. The old 4,948-name ledger and new 4,994-name ledger have identical public coverage and no missing canonical private declaration. The 182 missing literal old names were stdin-generated private names; the combined import audit reports their real project-module owners and distinguishes copies that the old stdin ledger merged. This count difference does not represent new model proofs. The coverage comparison is recorded in validation.json. Final semantic correspondence and model/migration completion flags remain false.

### Correlated unknown-map execution and arbitrary Observer domains

The common evalTma2D_inputs_and_data_provenance theorem now extracts the map answer, typed coordinate operands, destination pointer, actual resolved mbarrier, actual descriptor read, successful element loop, resulting query and emitted events from ONE evaluator success. These witnesses are related by the actual call rather than independently supplied existential assumptions.

Five further fixture facts use it without assuming map=tile. The 128-byte descriptor access/read is checked for any opaque map payload. unknown_seed_tma_inventory returns that actual map, its descriptor event and the actual element-loop effects on the real successful UnknownMap seed. The fixed signed coordinate requirement derives eight-byte elements, and every actual data facet has eight-byte size and natural alignment by the common access-shape theorem. Descriptor identity still has to be derived from common memory laws.

Four more fixture proofs cover ANY valid GlobalObservationDomain of this allocation layout. They derive its allowed global physical ranges and prove global virtual-address injectivity for this concrete layout. Domain coverage then yields every output site and every descriptor site regardless of enumeration order. This avoids treating the explicit existence-witness domain's order as a requirement of universal observation reasoning. The shared model retains arbitrary layout/alias behavior.

The combined fixture has 488 theorem declarations. These additions do not yet prove the unknown-map noMixedSizeRace/descriptor-identity bootstrap, arbitrary-matching output correctness or a complete polled joint consistency witness.

### General wait inversion and both mbarrier update orders

MBarrierLife.apply_wait_state extracts the active state and actual checkWait success from a successful object wait transition and proves it leaves object state unchanged. primary_wait_check_result gives both the successful previous-primary-phase case and unsuccessful current-primary-phase case, with checked parity validity.

The fixture separately models the four first-phase states before/after arrival and completion. Actual apply proofs allow arrive.expect_tx16 followed by complete_tx16 AND complete_tx16 followed by arrive.expect_tx16. The early-completion path has transaction count -16 while one arrival remains, then advances only after the expected bytes and arrival are accounted for. No Nat-only transaction model or forced issue/complete base edge is added.

For that proved state family, a valid true parity-zero wait requires both updates and selected phase zero; a false wait cannot follow their completed phase. The family still needs to be derived by induction over ANY legal matching history. These accounting lemmas therefore do not yet claim arbitrary-matching kernel correctness or complete the model.

### Unknown-map graph inventory and descriptor identity from enabled laws

Three new common TMA facts recover the actual data memory form from every successful element step/loop. Each memory operation is either the actual global source load or actual shared destination store, with its checked makeMemoryAccess call and original byte payload. OOB stores have the constructed zero payload. These actual operations are proved well formed. This adds no data-event ordering or completion shortcut.

Seventeen fixture facts reason on an arbitrary ObservedExecution with ANY legal Observer domain, using the actual unknown-map complete-run shape and successful TMA loop. observed_events_from_seed retains the real descriptor prefix, arbitrary data-effect length, own implicit complete-tx, failed waits, successful wait, load/store/exit, API end and all observers. The descriptor event is always position6; later event positions depend on the actual data-effect length rather than assuming the initialized map.

The actual memory-event inventory covers every memory operation in that graph. output_to_any_observer derives output-store-to-observer causality through exit and API completion for arbitrary barrier/mbarrier matching fields. Actual checked shared writes resolve only to shared allocation1; the only global store is the actual register-fed output store in allocation2. Consequently allocation0 has no executed writes for ANY map answer. Its descriptor read is untainted independently of mixed races elsewhere.

descriptor_map_from_enabled_memory then applies the COMMON ReadSourceLaw and ValueAgreement, via observer_value_of_no_write, to the actual symbolic descriptor byte. Initial storage contains the initialized tile fragment; constructor injectivity forces the actually read map to equal tile. This is a derived map identity, not an expected-map oracle premise, Post assertion or extra consistency callback.

The theorem currently takes EnabledMemoryLaws. The independent whole-graph noMixedSizeRace argument needed to enable those laws for every accepted unknown-map candidate remains unfinished. Arbitrary-matching phase-history reasoning and universal output/full joint witness assembly also remain unfinished. The fixture now has 505 theorem declarations; no full-model or migration flag changes.

### Independent unknown-map no-mixed-race bootstrap

Three general proof lemmas support this step. A read-only operation cannot race if every actual writer to its read bytes is causally before it; untouched read bytes give the corresponding special case. A synthetic singleton observer read has exactly its resolved physical byte and payload. These facts follow the existing definitions and add no synchronization rule, alias restriction or consistency premise.

Fifteen fixture proofs classify EVERY actual memory operation of the unknown-map graph as the descriptor read, a well-formed naturally aligned eight-byte data/load/store operation, or an actual observer in an arbitrary legal domain. ByteGraph.uniformSize_of_aligned_overlap derives uniform intervals for overlapping word-operation pairs. Such uniform data races are permitted; the proof does not assume noDataRace.

Descriptor reads cannot race because allocation0 has no actual writes. Observers read only allocated global bytes, and any actual writer to an observed byte must be the register-fed output store. Its real program point is identified using the existing CandidateConstraints.programPoints field and the actual store event. The proved store/exit/API/observer path gives incoming causality for arbitrary selected matching fields. Hence observer races are excluded independently of any acquiring-copy argument.

unknown_map_no_mixed_size_race consequently establishes the WHOLE graph's MemoryAxioms applicability condition before assuming the map is correct. map_from_common_memory enables those axioms and derives map=tile from the actual untouched descriptor read. complete_constraints_no_mixed and complete_constraints_oracle_map connect this reasoning to every actual Complete candidate satisfying CandidateConstraints.

complete_component_oracle_map therefore derives the real query-zero map answer from Complete and ComponentConsistent ALONE, with any execution oracle and any legal Observer domain. complete_component_polled_event_normal_form then obtains its real finite-poll/load/store/exit trace without assuming map identity, first-iteration success or an expected scalar result.

The fixture now has 520 theorem declarations. This closes the earlier descriptor-map/bootstrap premise for the implemented component assembly. It does not yet prove universal observed output under every legal mbarrier history: arbitrary-matching phase-state induction and acquiring-completion still remain. ComponentConsistent retains its provisional scope; final paper Consistent, semantic correspondence, source/ABI admission, sequential composition and application migrations remain unfinished.

### Arbitrary mbarrier histories and actual-domain acquire visibility

Thirty additional fixture theorems close the selected-matching premise for the copying-to-load causal path. AnyHistory proves the phase-state invariant by induction over every valid matching history. The actual init, arrival, implicit complete-tx and waits determine the state; history uniqueness excludes replayed updates. Both arrival/completion orders remain allowed, including the checked intermediate negative transaction count. A successful parity-zero wait requires both updates in the same initialized lifetime. No event-ID ordering, scheduler or extra consistency constraint is imposed.

ObservedMatching transfers the existing protocol from the actual ObservedExecution to the reference control-event views. Every legal Observer domain is allowed: observers have neither program points nor mbarrier effects, so their enumeration does not change po or protocol matching. The actual implicit complete-tx is identified as the completion of this copy issue. Its existing release.cluster and the successful CTA acquire wait establish the acquiring-completion relation. The existing computed cause then relates each zero-filled byte at the first data store to the actual subsequent shared load.

complete_constraints_data_visible assembles this path for every Complete candidate satisfying the current CandidateConstraints, with no fixed map answer, polling bound, selected matching or Observer enumeration premise. This theorem proves data visibility causality, not yet the load-value or observed-output conclusion. The fixture now has 550 public theorem declarations. ComponentConsistent remains provisional; final paper Consistent, semantic review, source/ABI admission, sequential composition and application migrations remain unfinished.

### Complete-candidate TMA output and descriptor preservation

Twenty-five additional fixture theorems connect the previous arbitrary-history acquire result to COMMON memory laws. Prefix memory operations are transferred from the actual polled execution without changing its Observer domain; synthetic observers cannot write. The actual first shared word has exactly one data writer, with zero payload. The acquiring-completion path makes that actual load untainted. Read-source, value-agreement, coherence and write-before-read then determine every byte of the real load, and integerBytes injectivity gives its scalar value zero.

The actual register-fed output store is the only writer to its output allocation. Its real exit/API/observer path orders it before every relevant observer, independently of observer enumeration. complete_component_observed_output_zero proves all eight observed output bytes are zero for EVERY Complete ComponentConsistent candidate. complete_component_descriptor_frame proves all 128 descriptor bytes remain at their initial values. Neither theorem assumes the expected map, expected scalar, successful first wait, a selected mbarrier matching, or a finite polling bound. The existing first-success joint witness supplies a nonempty instance; construction of a joint witness for every polling count and weak relaxed-wait regressions remain separate unfinished work.

This is still a foundation fixture for the provisional component assembly, not a migrated paper application or the final paper Consistent predicate. The fixture now has 575 public theorem declarations; full-model and migration flags remain false.

### Actual ordinary cp.async data and full-group completion provenance

Common/PTX/CpAsyncDataRules.lean adds nine generic theorems. Every successful evaluator execution yields correlated actual source/destination operands, checked source extent, optional source read, actual destination write and exact query count. Positive extent preserves the original oracle bytes and zero-pads the remaining destination. Zero extent emits no source read and consumes no query. The theorem includes the actual makeMemoryAccess checks and the unchanged register/status/control frame.

The actual instruction events are embedded in arbitrary graph contexts. Their issue and write identities and read/write order follow the emitted origins, rather than list ordering of async effects. A full copy-family wait completes the actual write only if the existing requiredGroup calculation includes that issue. This adds no implicit completion event to cp.async and does not complete uncommitted or pending groups by assertion. These are derived lemmas over the current execution and group rules, not new Consistent constraints. The byte-granularity and remaining PTX semantic correspondence review is still pending.

### Ordinary cp.async actual-program boundary and completion regressions

Tests/Execution/CpAsyncData.lean adds 35 foundation theorems using separately allocated finite sixteen-byte global/shared regions and symbolic arbitrary source bytes. The actual interpreter runs cp.async.cg(16), commit_group, wait_group(0), ret. A checked exported PTX body decodes to the same program. The source bridge remains an external parser/export boundary; full module/launch ABI admission and hardware correspondence remain unfinished.

The tests cover full data transport, seven-byte source transport with nine-byte zero tail, zero source extent without a source read/query even for an unallocated unaligned source address, invalid source extent and invalid cg size. A generic checked execution also covers ca sizes4,8,16. Both data effects are outside po; their own-copy read/write ordering and issue identity use the common contextual lemmas.

Real committed group ranks are computed from actual dynamic events. wait_group(0) includes the copy and completes its actual write. A separate checked program with wait_group(1) permits the sole committed group to remain pending. Another actual program omits commit: no group can be required and no copy write gains group completion. These are derived positive and forbidden completion-edge regressions, not strengthened scheduling rules.

The local fixture graphs deliberately use placeholder rf/co and claim neither joint ComponentConsistent nor end-to-end output correctness. They test actual instruction/data/completion provenance. A memory-consistent weak stale-value witness remains unfinished. The Python exporter suite now contains ten tests, of which seven execute exported-source/Lean boundary checks; previous validation metadata undercounted those fixtures. All full-model and migration flags remain false.

### cp.async empty groups, wait_all, and absence of uncommitted base paths

Twenty-one additional fixture theorems cover two further actual programs and a negative causality check. A second commit with no intervening copy is an empty recent group. The real commit ranks become0/1/2; wait_group(1) therefore completes the older nonempty group, rather than leaving its copy pending. A cp.async.wait_all program emits its own commit then full wait within one dynamic instruction; the generated phase0/phase1 program points order those two control events, and its real write is proved complete.

The uncommitted program has no strong write, barrier arrival, API boundary or ordinary synchronizes-with generator. Its copy write is outside po, cannot be an issue or source read, and belongs to no required completed group. Induction over arbitrary finite paths proves uncommitted_write_no_copy_base: the write has no outgoing copyBaseCausality path to any event, for any barrier matching. Enumeration order alone cannot complete it. This is explicitly a copy-base component result, not a full proxy-aware negative cause theorem or a memory-consistent stale-value witness.

The PTX source fixture now contains five entry bodies checked against the corresponding actual programs: wait0, wait1, no commit, empty recent group and wait_all. References/reviews/cp-async-data-and-groups.md records the targeted PTX9.4 correspondence and remaining review gaps. The fixture has56 public theorem declarations. Local graph placeholders and all full-model/migration limitations remain unchanged.

### Exact per-byte cp.async transport from actual evaluator success

A generic MemoryAccess helper applies a heterogeneous payload equality at a checked corresponding Fin index. Four further CpAsyncDataRules theorems recover the actual source/destination footprint sizes and payloads from their successful memory-access constructors. For every positive source extent, each destination byte below that extent equals the actual source byte at the same relative index; every remaining destination byte is zero. For zero extent, no source read or query is consumed and the whole actual destination payload is zero.

evalCpAsync_byte_transport assembles these results directly from one actual successful evalCpAsync call, including its actual operands, checked source count, emitted issue/data events and query state. It takes no expected value or completion callback. This proves payload correspondence for the existing ordinary copy evaluator; it neither forces a weak read to see a particular write nor replaces RF/co/taint reasoning. The separate common/helper files remain kernel independent. Byte-granularity interaction, full weak-memory witnesses, final Consistent and migrations remain unfinished.

### Physical-byte indexing and absence of unexecuted completion paths

One generic MemoryAccess theorem characterizes an actual physical-byte access by an existing payload index and that index's actual layout resolution. It permits virtual aliases and multiple indices mapping to a byte; no injectivity assumption or new layout constraint is introduced.

Two generic CausalityAbsenceRules theorems prove an equivalence when an actual graph contains neither mbarrier events nor async group wait events. Every instruction-specific completion alternative is then impossible by its existing event premises. wgmmaAwareCause equals causeForBase over the SAME complete computed wgmmaAwareBaseCausality. Explicit scoped/ranged proxy paths, API completion, observation and all base generators are retained. This is a derived equivalence, not a replacement Consistent predicate, model switch, omitted protocol rule or callback.

These helpers support the developing weak unsynchronized-copy witness. That witness has not yet discharged all memory and CandidateConstraints obligations, so no admitted weak execution or application migration is claimed by this checkpoint. Full model and migration flags remain false.

### Constructive unsynchronized ordinary-copy stale execution

Tests/Execution/CpAsyncWeak.lean adds156 fixture theorems. Its exported four-instruction PTX body issues an eight-byte ca copy from global input0 to shared storage initially holding u64(99), immediately loads shared, stores that register value to another global allocation and exits. The source, shared and output allocations are distinct finite regions; their literal addresses are logical fixture coordinates, not a completed driver/launch ABI claim. The source/export check decodes the body to the SAME actual program whose step/run execution is proved.

The same actual observed graph receives concrete bytewise RF and partial CO. The copy source reads initialization0 and its data store carries0; the unsynchronized shared load reads initialization99. The output store therefore carries99, and its actual exit/API path supplies every output Observer. The computed full wgmmaAwareCause has no copy-write4 to load5 path: completion alternatives are ruled out by actual absent events, all full base/proxy/API/observation paths remain, and an unbounded path invariant excludes retroactive API synchronization of the earlier load.

The source/value, coherence, single-copy, RMW, SC-per-location and both causality clauses are proved. SC-per-location retains its morally-strong filter: the shared load/copy from-read edge is not silently promoted into a globally sequential order. noMixedSizeRace is proved from actual aligned eight-byte operations and API-ordered observers, rather than vacuously assuming a mixed-size exception. A real uniform race and tainted load are constructed at every shared byte.

all_candidate_constraints verifies ALL current CandidateConstraints fields on this SAME graph and witness, including fault freedom, event/async identity, endpoints, placement, empty absent construct protocols and common memory laws. complete_joint_uniform_race_stale_output_exists combines Complete, those joint constraints, explicit noMixedSizeRace, the actual uniform race and observed stale99 different from copied0. Expected output has not been introduced into the common consistency definition; this is a concrete candidate subsequently checked by every existing rule.

This closes one ordinary-copy weak joint-witness regression. It does NOT exhibit an outcome impossible under every SC interleaving of asynchronous agents and is not claimed as a classical non-SC litmus. The final paper Consistent, full source/ABI/target admission, UB/hardware correspondence, TMA relaxed-wait weak examples, sequential composition and paper application migrations remain unfinished. The new file is a foundation regression, not an application migration; all full-model and migration flags remain false. Explanation and memory/event layout are in Tests/Execution/CpAsyncWeak.md.


## cp.async 等待后拒绝旧值（实际执行对照）

Common/PTX/CpAsyncVisibility.lean 从一次真实 evalCpAsync 成功提取相关联的数据见证，连接实际 requiredGroup、full wait、后续访问和完整计算因果关系，逐字节给出完成可见性。

Tests/Execution/CpAsyncWait.lean/.ptx 与弱例使用相同输入0及shared初值99，加入commit_group和wait_group0。旧值oracle的实际run可退出，但对任意rf/co，计算组完成、完整cause、独立noMixedSizeRace、未污染读取和共同内存公理共同排除该轨迹。源码body解码与同一program相等。本项仅为原始线程事件图上的内存约束否定测试；完整Observer同步存在性、最终Consistent、source/ABI/target准入与应用迁移尚未完成。


## cp.async.mbarrier.arrive 实际控制及数据发布

Common/PTX/CopyMBarrierDataRules.lean 提供11条通用定理：从真实eval推导默认预留/异步arrival及状态框架，检查.noinc无预留和arrival不在po，再连接实际copy、追踪arrival、同phase成功acquire wait及逐字节完整cause。relaxed wait不能提供该acquire发布路径；没有加入data→control的全局可传递BC边。

Tests/Execution/CpAsyncMBarrier.lean/.ptx 构造.noinc的真实初始化、复制、追踪、等待、读取和退出，以及同一图的MBarrierProtocol和CopyMBarrierProtocol历史。acquire逐字节发布与relaxed路径排除均经证明。默认形式也检查真实eval事件生成。原始图rf/co占位，尚非完整ObservedExecution联合一致性见证或应用迁移。


## Outgoing bulk copy 的逐字节数据与完成边界

Common/PTX/BulkByteTransport.lean 的4条通用定理从同一次实际chunk求值提取源/目标访问、事件、16字节大小和逐字节传输，并连接实际outgoing evaluator的数据事件、同图issue和computed required bulk-group wait。read-only完成必须检查该事件含源读。

Tests/Execution/BulkGroup.lean/.ptx 的22条定理检查真实复制、提交、等待与退出；.read完成源读而不完成纯目标写，full完成两者。两份PTX body经decoder与同一program相等。rf/co占位，未声称完整Observer联合一致性或应用迁移。


## cp.async 完整同步消费者的同一联合见证

Tests/Execution/CpAsyncSynchronized.lean/.ptx 从实际copy/commit/wait/load/store/exit生成完整ObservedExecution，并构造同一rf/co/匹配见证满足所有当前CandidateConstraints。独立noMixedSizeRace、实际load从copy write读取、computed required group/full wait造成的逐字节cause，以及Observer输出0区别于shared初值99，在一个最终存在性定理中同时成立。源码body对照同一program，非预设output进入Common约束。

Common/PTX/CopyWaitCausalityRules.lean 的2条通用等价引理保留普通copy group wait的全部实际base completion边，仅从实际getter/family事实排除不可能的mbarrier/bulk/WGMMA publication分支。

这只是具体输入上的联合组件存在性见证；任意输入正确性、最终论文Consistent及其语义复核、source/ABI/target准入、顺序组合与全部应用迁移仍未完成。


## 普通读写求值来源及 bulk.read 源 buffer 重用

Common/PTX/MemoryDataRules.lean 的8条通用定理从真实load/store成功求值提取原始地址、实际typed oracle/operand值、编码、经过验证的访问、完整next state与逐字节数据事件。load只更新目标寄存器并查询一次，store保持寄存器和query；状态及eventID均由求值推导。Common/PTX/RunRules.lean的3条定理用故障吸收性证明：最终退出的run中，实际running且fetch到的无条件指令必须成功求值；并提供load特化。它们不证明终止或期望输出。

Tests/Execution/BulkReadReuse.lean/.ptx 验证.read等待源读后重用8字节shared buffer，逐字节计算完整async→generic cause及非raceAt，同时不宣称目标写完成。PTX显式mov到寄存器再st，前端新增拒绝立即数store的ISA约束及正负回归。原始图rf/co仍占位；最终Consistent、联合buffer-reuse见证、通用正确性、source/ABI/target准入和应用迁移仍未完成。


## 同步 cp.async 任意 oracle 的完成执行正确性

Tests/Execution/CpAsyncSynchronizedCorrectness.lean 复用同一PTX/program/有限布局，不增加Common规则或特化一致性定义。实际退出反推成功copy/load，未知payload/值的正规形覆盖任意oracle、任意有限步数和任意合法Observer域。实际事件分类独立排除mixed-size race；输入无写入加共同来源/值规则强制copy payload为输入0，computed requiredGroup/full wait cause加未污染读取和共同因果规则强制load值为0；任意覆盖域的输出Observer从实际store得到0，并导出输入frame。component_correct_and_nonvacuous同时连接全称正确性与同图联合存在性。

本回归仍固定输入/初值；不证明终止或任意输入参数化。最终Consistent、语义对应、完整source/ABI/target/UB准入、顺序组合和全部应用迁移仍未完成，所有full-model/migration标志保持false/空。


## 优先级调整：统一基础入口及两个旧Kernel

Common/PTX/Admission.lean和Consistency.lean保留全部CandidateConstraints，加入整个程序的明确能力准入；不可达的未支持指令也拒绝。Consistent与ComponentConsistent的关系已通过Lean检查，原异步实现和证明不变。公共模块逐项审查见References/reviews/public-model-integration.md。

后续优先实际字节参数与公共图上的TwoThreadAdd/SimpleMegakernel全称正确性、联合非空见证和Pre实例；当前迁移仍0。复杂机制按后续实际依赖接入，不继续非必要异步专题扩展，不降低完整论文范围要求。


## TwoThreadAdd公共模型迁移：源码与真实参数读取

本Kernel目录新增UnifiedKernel.lean和UnifiedProof.lean，复用原kernel.ptx/Ptx.lean。源码经公共decoder对应同一13条指令，三次ld.param.u64保留为8字节真实读取；参数槽位由源声明的canonical布局导出，Pre约束其初始化字节。任意u32输入都可构造具体合法布局和初始内存，输出/其他初值仍自由。

从实际完成run反推前三次typed load成功，未知指针仍为变量，未预设正确oracle；每次读取的实际事件及字节读进入同一ObservedExecution图。地址计算也由公共标量后台逐步导出。Common/PTX/RunEventRules.lean仅因该实际事件成员关系需求增加基础指令的事件前缀保持引理。尚未证明全称输出或联合非空见证，迁移数仍0。

检查器现逐份检查各Kernel目录所有*Proof.lean，包含历史与迁移证明，并统一执行公理审计。


### 统一迁移：完成轨迹与参数值约束

TwoThreadAdd 的 UnifiedKernel/UnifiedProof 保留同一 PTX、真实 ld.param 字节读取和任意总初始内存。
已从任意 oracle、任意有限步数的完成执行提取完整 13 条指令轨迹；
输入读值仍由 oracle 产生，未预先设成期望值。实际生成的事件只有参数读取、普通 4 字节访存和线程起止。
证明参数区不存在执行写入；参数读取不受 taint 影响；
任意完成执行的普通访存均为对齐 4 字节区间，参数区与全局地址空间不同，
Observer 通过真实退出/API 同步收到所有实际写入，因此统一完整 cause 下不存在混合大小竞争。
随后用 SAME CandidateConstraints 的启用内存公理、初始参数字节和编码单射性，
推出任意统一 Consistent 且 Complete 执行的三个参数读取值符合 Pre。
参数正确性不是新定义、读值回调或执行候选的前置假设。

此阶段仍没有输入值/最终 Post 的全称定理，也没有逐 Pre 的共同一致性存在见证。
迁移完成数量保持 0；SimpleMegakernel 尚未迁移。异步实现和验证均保留，未新增异步程序。


### TwoThreadAdd 全称正确性（统一模型）

UnifiedProof.universal_correctness 量化任意 a、b、初始总内存、满足 Pre 的参数、
公共 MachineProfile、任意有限步数/oracle 的 ObservedExecution、任意合法观察域及共同一致性见证：

    Pre p initial a b →
      ∀ e : ObservedExecution (kernel p profile initial),
        Consistent e → e.execution.Complete → Post a b e.observe

从真实参数字节约束推出指针后，使用实际访存构造器及 Pre 的互不相交布局确定访问对象。
所有实际写入仅落在输出分配；输入读取无写源和 taint，故其 payload 必为 Pre 中的初值。
每个输出字节只有对应线程的一次写入；用程序点唯一性确定事件身份。
退出/API 完成边和完整公共 cause 给出该写入对 Observer 的可见性，
再由普通源/值/因果公理推出观察结果。没有将正确读值、最终状态或 Post 放进一致性定义。

Pre 可满足性已证明；此阶段共同一致性非空洞性仍在构造，迁移完成数保持 0。
Common/PTX/PlainEventRules.lean 是当前见证和随后 SimpleMegakernel 实际需要的共享引理：
从实际事件清单证明无扩展事件时原协议成立，不删除协议字段，也不改写原因果语义。


### TwoThreadAdd 迁移闭环（统一基础模型）

Kernels/TwoThreadAdd/UnifiedProof.lean 现包含三项独立义务：
universal_correctness（任意一致且完成执行满足 Post）、
joint_nonvacuity（每个满足 Pre 的启动均存在同图 Consistent 且 Complete 执行）、
pre_satisfiable（任意输入均有满足 Pre 的参数和初始内存）。
correctness_and_nonvacuity 将前两项在相同 Pre 下合并。

见证从真实公共求值器构造 13 条指令的执行与覆盖全部已分配全局字节的观测域；
读源只根据实际读取端点和物理字节所选写源构造。
co 是初始化到唯一实际字节写入的部分序，并非全局 SC 调度。
源/值、co 结构、原子性、SC-per-location 和因果规则均在同一完整图上证明；
硬件放置、事件身份、所有同步/集体/异步协议字段均保留。
未使用的扩展协议从实际无对应事件推得，未用 True 替换或跳过验证。

上述闭环采用当前统一基础准入范围，不等于论文完整 PTX 覆盖或硬件语义认证；
全部论文复现目标及尚缺复杂机制保持不变。完整回归通过前不更新正式迁移名单。


完整回归已于 2026-12-02T11:06:43.350675+00:00 通过，TwoThreadAdd 已计入统一基础模型迁移名单，当前完成数为 1。全论文覆盖与硬件语义对应仍未完成；SimpleMegakernel 继续迁移。


### SimpleMegakernel：实际原子事件与所有完成分支

Common/PTX/AtomicDataRules.lean 从成功 evalAtomic 提取实际旧值、操作数、替换值、newValue、
读写编码、实际 makeMemoryAccess 结果、状态空间与属性守卫、RMW 形状和下一状态；
反向定理证明这些事实重建同一次公共求值。它不假定原子读源、ticket 数值或跨线程顺序。

SimpleMegakernel/UnifiedProof.lean 据此证明任意完成执行的参数 + RMW 前缀。
完整轨迹归约逐一处理 ticket=0 的 JOB_X、ticket=1 的 JOB_Y 和其他 ticket 的无任务退出路径。
每条写入均来自真实成功的公共 store 构造；失败访存不能在 Complete 执行中被跳过。
steps 仍量化任意 Nat，10/11 条指令的路径只用于证明完成状态后的吸收性质，
并未将执行候选限制在固定步数集合。

目前尚未由统一内存公理排除非法 ticket 组合，也未证明 SimpleMegakernel 的 Post 或共同非空洞性。
这些是接下来的实际依赖；TwoThreadAdd 已完成的闭环与全部异步实现/验证保持不变。


### RMW 通信修正与 Megakernel 内存约束（待本轮完整回归）

任意完成执行的全部读写事件已从真实轨迹分类，参数读取和值恢复、对齐访存的
noMixedSizeRace 以及 Observer 的退出/API 因果路径均接入统一公共图。
tickets_of_co 根据共同 CandidateConstraints 推出：若两个实际 RMW 在 byte 0 上按
co 排序，其旧值依次为 0、1；尚未用它完成最终 Post 和共同非空洞性，迁移数量仍为 1。

构造合法 RMW 见证时发现公共通信关系中的表示错误：当前一个原子操作含读、写两个 facet，
raw fr = rf⁻¹;co 因此含合法的内部 read→write 边。将它折叠为操作身份的自环会错误拒绝
读取初始化的 RMW。Common/PTX/Communication.lean 保留 raw fr，以 facetCommunication
记录原关系，在操作级 communication 中仅排除内部 FR；自身 RF 和自身 CO 不排除。
communication_iff_facets_of_separate 证明对读写分离、关系端点合法的图新旧关系完全相同。
已有异步协议和求值定义不变；其回归仅调整 FR 假设的解包形式，所有原定理保留。
Tests/MemoryModel/RMWCommunication.lean 使用真实 4 字节 GPU relaxed 原子访存形状，
检查合法内部 FR 保留、SC 可满足，以及自身写 RF 仍被禁止。

此处是针对合并 RMW 表示的语义修正，不是论文级语义对应认证；
一般 split-facet 模型精化和其他公共机制复核仍待完成。
依据：
[NVIDIA PTX 9.4 §8.9.7/§8.10.3/§8.10.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#communication-order)
及 [Lustig 等 ASPLOS 2019 §3.5.3](https://d1qx31qr3h6wln.cloudfront.net/publications/ASPLOS_2019_PTXMemoryModel.pdf)。


本轮完整隔离检查于 2026-12-02T12:03:33Z 通过：保留的全部异步回归、RMW 通信回归、统一模型和四份历史/迁移证明文件均重新检查。TwoThreadAdd 闭环在修正模型下保持成立，迁移名单仍只有该 Kernel。SimpleMegakernel 的 Post 与非空洞性尚未纳入本轮检查。


### SimpleMegakernel 统一基础模型闭环（完整回归待确认）

UnifiedProof.universal_correctness 量化任意满足 Pre 的参数与总初始内存、任意公共
MachineProfile、任意有限步数/oracle 的完成执行、任意合法观察域和统一 Consistent：
首先从真实 ld.param 与字节公理恢复指针，从全部完成路径提取 RMW 和实际任务写入；
再由共用 RF/CO、SC-per-location、RMW Atomicity 推出票号恰为 (0,1) 或 (1,0)。
counter 的所有字节采用同一 CO 方向，最终 Observer 通过退出/API 同步和普通因果/值规则
读取最后的 2；x/y 则由票号唯一性与实际程序点唯一性分别得到唯一写入 1、2。

joint_nonvacuity 对每个满足 Pre 的启动构造真实的参数读取、RMW、分支和写回执行，
两个线程都运行 11 步（较早退出的路径由退出吸收性延长）。它在同一个 ObservedExecution
和同一个 relationWitness 上证明全部 CandidateConstraints，包括所有协议字段；
非空洞性不依赖最终 Post 作为假设。co 仅按同一物理字节的实际修改构造部分序，
没有使用全局 SC 执行调度来替代 PTX 允许执行。

pre_satisfiable 继续提供独立的合法参数/初始内存实例。原 Kernel.lean/Proof.lean
保留为历史局部模型，本次闭环使用 UnifiedKernel.lean/UnifiedProof.lean 与公共模型。
此时局部检查已通过，正式迁移名单在完整隔离回归通过后才更新；
完整论文机制覆盖和 PTX 语义对应认证仍未完成。


完整隔离回归于 2026-12-02T12:35:40.185764+00:00 通过。TwoThreadAdd 与 SimpleMegakernel 在当前统一基础模型下均已完成全称正确性、逐 Pre 的共同非空洞性及 Pre 可满足性，正式迁移数量现为 2。此结论不等于完成论文全部 PTX 指令/协议、应用及语义对应认证。


### 同步 MMA 接入及矩阵源码解码（本轮完整回归待确认）

Common/PTX/MmaDataRules.lean 连接实际成功求值、逐片段 operand/oracle 查询、
完整下一状态、真正发出的 MMA 事件和目标寄存器结果。共享 32-lane Mma16816Protocol
给出的矩阵乘加结果约束直接连接到该事件的真实寄存器结果；未加入正确矩阵/输出回调。
FiniteRules 与 MatrixRegisterRules 仅提供这次数据连接实际需要的通用有限遍历和寄存器更新事实。

统一准入现接受后台支持的 sync.aligned.m16n8k16.row.col.f32.{f16,bf16}.{f16,bf16}.f32
寄存器形式，仍保留 CandidateConstraints.mma 的全部参与、匹配和结果约束。
RunEventRules 对真实 MMA 求值证明事件前缀保持，因此扩展准入没有破坏事件来源链。
这不是完整矩阵 ISA 或整体 PTX 语义认证。

Frontend/Matrix.lean 解码精确 MMA 形式，保留 D/A/B/C 片段寄存器与 f16/bf16 格式，
拒绝错误形状、缺失 tuple、重复 D、字面数和未支持限定符。公共 entry 解码已连接 MMA。
ldmatrix 的 m8n8.b16 x1/x2/x4 解码器也已准备，泛型/shared::cta 及 transpose 保留；
由于 b16 本身不说明浮点格式，其符号 half 解释必须由显式模型元数据提供，缺失则报错。
ldmatrix 的统一准入暂未开放，等待其真实读取/寄存器数据连接完成。
WGMMA、其他尚未接入协议和顺序组合仍未完成；既有异步语义与回归全部保留。


同步 MMA 的真实数据/寄存器/协议连接、固定形式准入和 entry 源码解码，以及原有全部组件与两个 Kernel 的闭环，已于 2026-12-02T13:02:25.784572+00:00 通过完整隔离回归。ldmatrix 仍未开放准入：在接入前须修正其对 sm_80+ 非供地址线程的额外地址检查；相关规范见 NVIDIA PTX 9.4 §9.7.16.5.15。完整论文覆盖及语义对应认证仍未完成。


### ldmatrix 实际数据连接及 sm_80+ 未用行地址修正（待完整回归）

按 NVIDIA PTX 9.4 §9.7.16.5.15，x1/x2 只有低位供行线程提供矩阵行地址；
要求全部线程持有有效地址的附加说明针对 sm_75 及以下。当前论文 Ampere/Hopper 范围按
sm_80+ 处理：LdMatrixRecord 保留真实的 Option ByteAddress 解析结果，后台只在供行线程
检查解析、shared::cta 归属和 16 字节对齐。供应者协议使用 Option 映射，将真实读取地址
绑定到实际供行事件；不会把未使用地址重解释成伪造的 shared 地址。
这不是 sm_75 ISA UB 前提的证明，完整目标/源码/UB 对应层仍需复核。

Common/PTX/LdMatrixDataRules.lean 从实际 evalLdMatrix 提取全部头部检查、真实 event-order
查询、逐个 packed-half 查询、逐个地址/内存构造、完整读事件和写回寄存器，并有反向求值证明。
MmaExecutionRules 将任意完成执行的实际 MMA 前缀连到同一 Consistent 见证中的 32-lane 协议。
RunEventRules 已对真实 ldmatrix 成功求值证明事件前缀保持。统一准入保留全部
CandidateConstraints.ldMatrix，接受后台支持的 m8n8.b16 x1/x2/x4、generic/shared::cta、
f16/bf16 符号解释形式，拒绝其他尚未支持的形式。

Frontend/MatrixContext.lean 的 decodeFlatEntryBodyWithModel 显式接收符号 half 解释。
该元数据只有 FloatFormat，不能传入内存值、矩阵或期望输出；缺失解释会报错。
Tests/Execution/LdMatrixUnusedRow.lean 构造一次真实 x1 成功求值：lane 31 的未用行指针落在
global 空间，实际读取仍分别解析到已分配 shared 字节；lane 7 的相同非法供行指针继续被拒绝。
这是发现的核心语义错误所需回归，没有新增异步程序、Observer 证明或异步存在性专题。

完整论文模型、WGMMA 接入、多 Kernel 顺序组合、其余论文应用和整体语义对应认证仍未完成。

### WGMMA 与顺序组合接入中

新增公共 WgmmaDataRules 从原求值器提取实际 A/B/累加器/Oracle D、事件和寄存器结果，
保留原 WgmmaProtocol 的实际同步保护；未同步时没有新增矩阵结果约束。
统一准入接入 dense m64nNk16 half/bfloat 到 f32、wgmma fence/commit/full-wait；
其余未完成协议仍拒绝，候选约束字段不减少。源码解码明确区分 7/8 操作数形式。

Sequential 的公开执行对象携带静态 stream plan：同设备、不同启动 ID、稳定全局布局；
每个阶段使用原 Consistent/Complete，下一阶段从实际 observe 接收全部已分配全局字节，
参数及私有存储另行初始化。全称正确性和每输入非空洞性按阶段契约组合。
跨启动 tensormap 协议尚未实现，所有 TMA 指令在此接口明确拒绝。
这是当前能力边界，不降低最终完整论文复现要求；MoE 等应用尚未迁移。

以上新增接入正在完整回归中，不能据此宣称 Hopper 或 MoE 端到端证明完成。

上述 WGMMA/顺序组合接入已于 2026-12-02T15:31:09.756666+00:00 通过完整构建、源码对应、全部测试/四份 Kernel 证明文件及所有定理公理依赖回归；两个旧 Kernel 再次验证。完整论文覆盖/语义对应和其余应用仍未完成，TMA 跨启动协议仍明确拒绝。

### 标量实数源指令接入中

复用原 exact-real 求值器与字节规则，连接普通 f32/f64 访存、move 和带显式 rn/rz/rm/rp 标签的非 FTZ/非饱和 FMA。
其他浮点形式仍明确拒绝。普通浮点访存的准入与原 integer/raw atomic gate 分开，未意外开放浮点原子。
新增有限 0f/0d 字面量的精确有理值解码，NaN/Inf 和尚未实现的十进制/混合宽度字面量明确拒绝；
再映射到论文的符号实数，保留浮点格式，原 f32-to-b32 位重解释边界不变。
整数 mad 的宽加数按目的宽度检查；源码前端统一入口已连接这些形式。
以上接入已通过定向构建和源码/准入测试，待完整回归；Elementwise 的 18 条指令源码、Lean 模型、证明和导出脚本均位于 Kernels/Elementwise/。源码对应、参数布局、准入及 Pre 可满足性已单独检查；全称正确性和每输入非空洞性尚未完成，不计入已闭环迁移数。

上述标量接入与 Elementwise 源码/ABI/准入/Pre 可满足性已于 2026-12-02T16:39:09.991549+00:00 通过完整隔离构建、源码对应、全部测试、五份 Kernel 证明文件及全项目定理依赖审计。两个旧 Kernel 再次验证；Elementwise 的端到端全称正确性和每个 Pre 输入的非空洞性仍未完成，迁移闭环数保持为 2。

### Elementwise 实际运行轨迹连接（待完整回归）

在本例目录内加入五个实际参数 load 的求值/逆向分解、完整运行的参数前缀与同一图参数读事件、u32 索引/覆盖/唯一性，以及两条真实完成轨迹。活动轨迹保留实际全局输入 load 的 oracle 回答和访问、实际 FMA、实际 store 的访问与字节、真实退出；非活动轨迹保留实际分支和退出。没有以 Pre 的参数值替代 oracle 回答；这些值与初始内存的相等性仍待从统一 Consistent 推出。尚未完成 Elementwise 全称正确性和逐输入非空洞性，已闭环迁移数仍为 2。所有新增定义和证明均留在 Kernels/Elementwise/，没有扩张异步专题。

上述 Elementwise 实际运行轨迹接入已于 2026-12-02T17:14:36.771241+00:00 通过完整构建、源码对应、全部测试/五份 Kernel 证明文件和全项目公理依赖审计。早先源码审计因一个名为 admit 的准入证明变量触发保守文本规则而失败，已改名为 admission；失败日志保留在隔离记录，审计规则未放宽。全称正确性及非空洞性本检查点尚未完成，已闭环迁移数仍为 2。

### Elementwise 全称正确性（已单独检查，待完整回归）

CorrectnessProof.lean 在同一公共执行图上完成：真实内存事件分类、参数区无写入/无污染、无混合大小竞争、从原内存公理确定 ABI 参数、恢复实际 x/y 访问、以只读初值确定输入 load、由实际 FMA 得到结果、用索引及程序点唯一性确定唯一输出写入、通过真实退出/API 完成因果链确定任意合法 Observer 的字节。universal_correctness 覆盖任意 Pre 输入和任意统一 Consistent 且 Complete 的候选执行。逐 Pre 非空洞性仍需共同关系见证，迁移闭环数保持为 2；完整论文覆盖及语义对应认证仍未完成。

上述 Elementwise 全称正确性已于 2026-12-02T17:44:40.969903+00:00 通过完整隔离构建、源码对应、全部测试/六份 Kernel 证明文件和全项目定理公理依赖审计。覆盖任意 Pre 输入、实际完成的统一 Consistent 执行及任意合法观察域。逐 Pre 非空洞性尚未接入该检查点，迁移闭环数仍为 2；论文整体覆盖/语义对应仍未认证。

字段计数修正：直接枚举 ComponentConsistency.lean，CandidateConstraints 实际共有 22 个字段。此前进度文字中的 23 为计数错误；模型字段没有删除或削弱，完整字段名记录在 model-status.json 的 unified_entry。

### Elementwise 逐 Pre 非空洞性与联合闭环（已单独检查，待完整回归）

NonvacuityProof.lean 构造每个 Pre 输入对应的实际 oracle、完成运行、全局观察域、实际写来源的 rf、逐字节 initial→唯一实际 store 的 co、空 sc 及所有构造匹配。逐项验证全部 22 个原 CandidateConstraints 字段、完整内存公理及同一图的因果关系；没有增设 kernel 特化 Consistent。joint_nonvacuity 与 correctness_and_nonvacuity 已单独通过 Lean 检查；待完整回归后再将迁移闭环数从 2 更新为 3。论文整体覆盖及语义对应认证仍未完成。

### Elementwise：统一基础模型迁移闭环

完整隔离回归于 2026-12-02T18:13:10.733181+00:00 通过，包含全部保留测试、七份 Kernel 证明文件及全项目公理依赖审计。Elementwise.universal_correctness、joint_nonvacuity 与 correctness_and_nonvacuity 均在同一公共模型下通过；见证满足完整 22 个 CandidateConstraints 字段，且对每个满足 Pre 的启动构造实际完整执行。Pre 的独立可满足性实例继续成立。

当前正式迁移为 3 个 Kernel：自定义入门例 TwoThreadAdd，以及论文应用 SimpleMegakernel、Elementwise。论文七类应用中闭环 2 类，不把自定义例计为论文应用。全论文机制覆盖/语义对应标记仍为 false。后续实际依赖为 ScalarMatmul 的整数转换指令、实际循环与累积不变式；没有继续新增异步专题测试或见证。

### ScalarMatmul 依赖与整数转换接入（完整回归待确认）

Common/PTX/IntegerConversion.lean 保留源/目标符号与宽度，定义 plain integer cvt 的源符号扩展、零扩展与低位截断。实际 evalScalar 经 readMoveOperand 读取，保留 volatile placement oracle 和事件；寄存器访问足迹、事件前缀与统一准入同步接入。Frontend/IntegerConversion.lean 仅开放 exact physical width 的 16/32/64 位整数转换，其他类型和修饰符显式拒绝。原 22 个约束和所有异步语义不变。

Kernels/ScalarMatmul 同目录保存 42 条源码、AST、真实公共指令列表、二维布局、Pre/Post 与专用证明。源码/参数布局/准入、普通 K 与 K=0 的 Pre 实例、二维覆盖/唯一性、数学累积不变式已单独检查；实际有限循环、全称正确性和每输入共同非空洞性仍缺失，正式闭环数保持 3。矩阵偏移使用 u64，没有额外施加矩阵总元素数小于 2^32 的限制。

上述整数转换接入与 ScalarMatmul 源码/ABI/准入/Pre/数学不变式已于 2026-12-02T18:54:58.826434+00:00 通过完整隔离回归，包含既有全部异步测试、三项已闭环 Kernel、八份 Kernel 证明文件及全项目公理依赖审计。ScalarMatmul 的实际循环和端到端定理仍未完成，不计入正式迁移数量；数量仍为 3，其中论文应用 2 类。

### ScalarMatmul：实际参数、分支和循环前缀（完整回归待确认）

本例实际六次 ld.param 的类型、编码、查询和读事件已由任意完成执行提取并连接到公共图；实际坐标、两层越界分支及退出、初始化、循环入口和循环守卫均已通过专项 Lean 检查。真实 A/B load 的双向数据来源及实际 FMA 累加也已接入本例证明；仍未完成整段原始循环轨迹、同一 Consistent 读值与 Post、每输入合法完成见证，不计正式迁移闭环。

同时修正本例 Pre 对未用空缓冲区的额外限制：只要求非空缓冲区对齐，空区间无需与其他指针作端点排序。K=0 时 A/B 不读，故未用指针可以未对齐或落入 C 的地址范围。公共求值和全部 22 个一致性字段未改动，已验证异步成果未删除或削弱。证明仍采用 u64 地址运算与原始 oracle，未注入初始参数或正确输入结果。

上述 ScalarMatmul 参数/坐标/分支/初始化/循环守卫、真实 load/FMA 数据来源与空缓冲区 Pre 扩充已于 2026-12-02T19:30:27.733950+00:00 通过完整隔离回归，包含全部保留测试、八份 Kernel 证明文件及全项目公理依赖审计。当前正式迁移仍为 3，其中论文应用 2 类。完整原始循环轨迹、同一 Consistent 下的读值/Post 和每个 Pre 的合法执行见证仍在后续工作中；本轮没有修改公共执行或一致性规则，也未削弱异步语义。

### ScalarMatmul：全部完成运行的原始轨迹（完整回归已通过）

实际九步循环迭代已用公共 run、真实 load 数据来源及 FMA/指针/计数器/回边证明；complete_loop_prefix 将其推广到任意 j≤K。最终地址计算、真实 store、ret 与退出吸收性连接后，complete_run_normal_form 对任意有限完成执行提取实际参数以及行越界、列越界、活动计算三条路径。所有读取值、访问与最终线程事件都来自公共求值。

此标准形没有假设参数或 A/B 读取等于初始内存，下一步从同一 22 项 Consistent 约束证明它们；最终矩阵乘 Post、共同非空洞性及完整论文机制覆盖仍未完成。全部专用定义与证明继续保存在 Kernels/ScalarMatmul，公共模型及已验证异步实现没有改动。

上述原始完整轨迹于 2026-12-02T20:11:16.168139+00:00 通过全量隔离构建、源码导出、八份 Kernel 证明文件与公理审计。本例的统一内存读值、Post 和逐 Pre 非空洞性尚未完成；正式迁移仍为三个 Kernel，其中论文应用两类。

### ScalarMatmul：实际事件、内存公理适用性与六参数恢复（完整回归已通过）

所有本例专用内容合并在 Kernels/ScalarMatmul/CorrectnessProof.lean。证明先从实际完整轨迹排除参数写入，再用实际输出→线程退出→kernelEnd→Observer 因果排除观察竞争，结合实际四字节对齐访问证明 noMixedSizeRace。随后从原始统一 Consistent 提取内存公理，以初始参数字节恢复 A/B/C/M/N/K。未修改公共执行、Consistent 或其 22 个必要约束；未扩展异步测试。A/B 实际读值、完整矩阵 Post 和逐 Pre 非空洞性仍未完成。

实际事件、无混合大小竞争和统一内存六参数恢复于 2026-12-02T20:41:31.666608+00:00 通过全部构建、源码导出、九份 Kernel 证明文件与公理审计；本例最终矩阵 Post 和逐 Pre 非空洞性尚未在本次正式检查中闭合。

### ScalarMatmul：完整全称矩阵 Post 与正向完成候选（完整回归已通过）

公共语义与全部 22 项约束保持不变。专用 CorrectnessProof 通过真实 A/B 初始字节、任意长度 FMA 历史和输出单元唯一线程/实际 store，证明统一 Consistent 的全称矩阵 Post。专用 NonvacuityProof 从 Pre 输入正向生成 oracle、读取历史、存储和完成线程状态，已专项验证。最终候选图的 program-point 唯一性、RF/CO/因果与全约束见证仍未完成，不把完成执行候选单独算作共同非空洞性或迁移闭环。

完整全称矩阵 Post 与逐 Pre 正向完成执行于 2026-12-02T21:07:20.666112+00:00 通过隔离构建、全部源码导出、十份 Kernel 证明文件和全项目公理依赖审计；最终一致性见证与共同非空洞性将在下一次正式检查中接入。

### ScalarMatmul：同图共同非空洞性闭环（完整回归已通过）

同一候选图的真实读取来源、初始到唯一实际写入的部分 CO、空 SC、程序点唯一性与 API 因果已建立，并逐项验证全部 22 项 CandidateConstraints。joint_nonvacuity 对每个 Pre 输入和 profile 构造统一 Consistent 且 Complete 的执行；组合定理连同独立 Pre 实例已专项检查。正式全量回归完成前仍维持迁移数量 3。没有修改公共模型或任何已验证的异步语义。

ScalarMatmul 完整同图闭环于 2026-12-02T21:31:52.534670+00:00 通过全部隔离构建、源码导出、十份 Kernel 证明文件及全项目公理依赖审计。全称正确性、逐 Pre 共同非空洞性、普通 K 和 K=0 的独立 Pre 可满足实例均成立。正式迁移 4 个 Kernel，其中论文应用 3 类；完整论文模型和剩余应用仍未完成。公共语义、22 项约束与所有已验证异步代码保持不变。

### full-CTA sync：实际调用配对与统一接入（完整回归已通过）

bar.sync/barrier.sync 的受支持 full-CTA 源码形式、u32 资源、对齐标签、真实 arrival/return 事件对、事件保留和全程序准入已连接。同次调用的 arrival 与 return 必须具有同一 generation；保留原有所有 bounds、ownArrival、uniqueArrival、generationOrder、readiness/退出豁免。错误旧代次匹配被公共协议拒绝，正常两代匹配仍通过。CandidateConstraints 保持 22 字段。

构建与必要源代码/准入/实际执行/代次专项检查均通过。原无 barrier 事件的通用和异步测试只显式展开新条件以证明空事件情形，未改其陈述、程序或数据/完成语义。全部四个 Kernel 闭环及所有保留测试正在完整回归；完整模型和其余机制/应用仍未完成。

full-CTA sync 同次调用代次约束与统一准入于 2026-12-02T22:00:21.723851+00:00 通过完整隔离回归。4 个已迁移 Kernel 的全称正确性、逐 Pre 同图非空洞性及 Pre 可满足性全部重新检查通过；完整论文模型仍未完成。

普通 cp.async 与 copy-family commit/full-wait/wait_all 已连接统一准入及实际事件保持。复用已有异步数据、分组完成、因果关系和组件证明，不新增 Observer 或存在性见证；copy 的 .read 及 bulk/TMA/mbarrier 仍明确拒绝。此接入服务于论文 Ampere 应用；完整回归已通过，完整论文模型仍未完成。

普通 copy-family 准入、真实事件保持、保留组件证明提升及必要 bit/shift 源码连接于 2026-12-02T22:29:58.493594+00:00 通过完整隔离构建、源码边界、全部 Kernel 证明及标准公理审计。未新增异步程序、Observer 或存在性见证；迁移数量仍为 4，完整论文模型仍未完成。

AmpereTiledMatmul 的独立109指令源码、规约/准入、Pre 可满足性、片段布局及任意完成线程的真实参数前缀于 2026-12-02T22:57:13.287130+00:00 通过完整隔离回归。它尚无全称 Post 或逐 Pre 同图非空洞性，不计入迁移数；正式闭环仍为4个，论文应用3/7类。参数/noMixed 审查仍未解决，公共 Consistent、全部22项约束及异步语义没有因此更改。

论文 FlashAttention 所需的普通 f32/f64 二元算术、显式舍入 div 和 ex2.approx.f32 已接通公共前端与统一准入，沿用既有精确实数后台；完整回归于 2026-12-02T23:24:53.138750+00:00 通过。未接通修饰符显式拒绝，未改变内存保护条件、参数绑定或异步语义。应用尚未迁移，数量仍为4。

标量实数扩展于 2026-12-02T23:24:53.138750+00:00 通过完整隔离回归。原有4个闭环 Kernel 及 Ampere 的既有源码/Pre/参数前缀阶段均重新检查通过。全部22项同图约束、全局混合尺寸竞争保护、参数规则和异步实现保持不变；完整论文模型及其他应用仍未完成。

[FlashAttention](Kernels/FlashAttention/README.md) 已加入工作树：独立74指令源码、公共模型、48字节 ABI、Pre/数学在线不变式、真实8参数前缀及任意有限实际运行的访存宽度/对齐不变式，均在本 Kernel 目录。noMixed、真实循环全称 Post 和逐 Pre 同图非空洞性尚未完成，不计入迁移数；当前仍为4个闭环、论文应用3/7类。此源码/组件检查点于 2026-12-03T00:00:49.848109+00:00 通过完整隔离回归。

FlashAttention 实际内存事件已接到线程退出与公共 API 完成因果；先证明任意完整运行的 noMixed，再从原有统一 Consistent 恢复全部8参数及寄存器，实际坐标前缀也已专项检查。未新增约束、未改变 Pre 或解释器、未预设期望读值；此检查点于 2026-12-03T00:27:28.649053+00:00 通过完整隔离回归。两层循环全称输出和逐 Pre 同图非空洞性仍未完成，迁移数仍为4。

FlashAttention 实际分发、13条初始化、任意动态入口/D次点积及首key前缀已专项检查。此证明检查点完整回归待确认；外层在线更新、真实矩阵读值、全称 Post 和逐 Pre 同图非空洞性仍未完成，迁移数仍为4。

FlashAttention 实际score/V读取、首项/一般项在线更新与数学寄存器不变式、下一key指针/计数器均已专项检查。此证明检查点完整回归待确认；完整N-key历史、读写分离和最终端到端结果仍未完成，迁移数仍为4。

FlashAttention 实际写入线程/地址范围、仅写O物理分配、输入无写/无taint及同图初始字节恢复已专项检查；只按实际依赖添加通用寄存器保持引理，解释器与22项约束保持不变。此检查点于 2026-12-03T01:32:24.469449+00:00 通过完整隔离回归。实数输入、完整N-key历史和最终端到端结果仍未完成，迁移数仍为4。

FlashAttention 实际Q/K/V实数读取、D循环数学点积及任意有效key的score/V操作数已专项接通；仍使用原解释器、Pre和全部22项同图约束。此检查点于 2026-12-03T02:00:11.831108+00:00 通过完整证明回归；源码导出保留stage95的已验证结果并检查全部旧依赖哈希未变。完整N层历史、最终Post与同图非空洞性尚未完成，迁移数仍为4。

FlashAttention 启动到任意N层在线循环、最终真实除法/store/exit及正确值写事件已专项接通。此检查点于 2026-12-03T02:18:13.340700+00:00 通过完整证明回归；源码导出保留stage95且旧依赖哈希不变。Observer/Post与逐Pre同图非空洞性尚未闭合，迁移数仍为4；公共解释器、Pre、22项约束和既有异步语义均未变。

FlashAttention 实际输出唯一性、Observer字节及全称Post已专项证明，适用于所有原Pre、有限Complete且Consistent的候选及有效观察域；此检查点待完整证明回归。逐Pre同图非空洞性仍缺，迁移数仍为4。存在性所用Oracle和参数正向前缀已开始构造，不作为全称证明前提；公共模型和既有异步语义均未变。

FlashAttention 全称正确性已通过完整回归；进一步对每个原Pre构造有限Complete执行和覆盖Q/K/V/O全部全局分配的有效Observer候选，已专项检查。此检查点待完整证明回归。该候选的全部22项同图一致性约束仍待证明，联合非空洞性及迁移闭环尚未完成，迁移数仍为4。

FlashAttention 构造执行的精确实际事件/时钟、整图事件分类/归属和全部原始读取的Pre初始字节对应已专项证明；此检查点待完整证明回归。原模型、Pre和22项约束不变。RF/CO、程序点唯一性/顺序及同图约束组装仍缺，联合非空洞性未完成，迁移数仍为4。

FlashAttention 同一构造候选的程序点唯一性/顺序、实际写入唯一性和结果、RF/CO、内存公理、全部22项CandidateConstraints、逐Pre联合非空洞性及联合正确性定理均已专项检查。此检查点待完整证明回归；在回归通过前不增加迁移数量。公共模型、原Pre和既有异步语义未变。

FlashAttention 迁移闭环于 2026-12-03T03:47:05.196538+00:00 通过完整证明回归：实际74指令执行、两层循环、Observer/Post、同一候选的RF/CO与全部22项约束、逐Pre联合非空洞性及两类Pre实例均已检查。公共模型、原Pre和已验证异步实现未变。源码导出沿用stage95结果且全部依赖哈希不变。

Ampere实际参数后thread/warp/tile计算、比较/分支/越界退出、位向量tile编号的自然数对应、活动tile行列起点的6条真实指令已专项检查。此检查点于 2026-12-03T04:09:04.942577+00:00 通过完整证明回归；启动参数值恢复、真实copy/矩阵循环及同图非空洞性仍缺，不增加已迁移数量。公共语义、原Pre和既有异步证明未改。

Ampere真实复制源地址、共享内存地址、累加器/计数器初始化和首次循环判断已专项检查；任意完整实际执行已连接到越界退出或原PTX循环入口。此检查点于 2026-12-03T04:27:37.984632+00:00 通过完整证明回归。参数/noMixed依赖、真实复制/矩阵循环及端到端闭环仍缺，迁移数量保持5；公共语义、Pre和既有异步证明未改。

Ampere实际两次复制及载荷来源、commit/wait/barrier、任意动态ldmatrix/MMA寄存器段、统一Consistent同图MMA约束，以及barrier后指针/计数器更新与回跳均已专项连接。此检查点于 2026-12-03T04:46:57.527390+00:00 通过完整证明回归。全部K轮内存/共享复用、启动参数恢复和端到端闭环仍缺；已迁移数保持5，公共语义、Pre和既有异步实现未改。

Ampere同一完整一致性见证下的任意动态15指令K迭代、累加器连续性和循环寄存器保持已专项检查。只按实际需求增加通用矩阵寄存器保持证明及公共导入，不改变语义定义、Pre或22项约束。此检查点于 2026-12-03T05:24:00.041312+00:00 通过全新源码导出与完整证明回归。多轮内存/共享复用、参数恢复和端到端闭环仍缺，迁移数量保持5。

Ampere同一见证下任意有限活动K前缀、真实thread/warp/lane/CTA身份及共享字节布局已专项连接；f16元素到字节的乘2及B的x2实际supplier范围已核对。此检查点于 2026-12-03T05:47:32.820609+00:00 通过完整证明回归。后续优先审查启动参数/输入语义缺口；参数恢复、共享复用内存值、最终Post及同图联合非空洞性仍缺，迁移数保持5。


### 公共 fence 必要机制接入（完整回归通过）

已有普通 acq_rel/SC fence、alias fence 及带实际字节域的双向 async-proxy fence 连接源码译码、统一准入和事件前缀保持。实际求值器、顺序/内存定义及所有异步完成规则未改；22 项共同约束全部保留。单向/受限制/tensormap/fabric/旧式 membar 形式仍明确拒绝，完整 target/ABI 及语义对应仍未认证。[接入审查](References/reviews/fence-integration.md)。完整隔离回归已于 2026-12-03T06:22:09.071031+00:00 通过，5 个闭环保持成立；Ampere 参数绑定阻碍仍存在。


### 启动参数依赖的实际统一诊断（完整回归通过）

实际公共解释器生成的最小混合尺寸竞争程序，已在隔离检查中证明同图、同见证的
Consistent 与 Complete，并证明未被写入的参数字节仍可偏离初值。
这是证明依赖的诊断，尚无论文应用 Pre 下的同类反例；5 个迁移闭环数量不变。
公共求值器、22 项约束和参数准入语义均未修改。
详见 [参数审查](References/reviews/parameter-bootstrap.md)。

该诊断检查点完整隔离回归于 2026-12-03T07:10:18.088453+00:00 通过；公共语义及 5 个既有闭环保持成立。


## 显式 mbarrier 与 warp shuffle 的统一接入

在保留全部 22 项同图约束的前提下，准入候选开放现有 formValid 的显式 mbarrier
控制和四类 shfl.sync.b32。新证明将两类实际成功求值接到统一 step/run 事件保持。
mbarrier 仍必须满足原生命周期、阶段匹配和因果序兼容；shuffle 仍必须满足原成员、
代次、就绪和伙伴输入/输出约束，不新增内存同步边。

Frontend/Shuffle.lean 保留 up/down/bfly/idx 模式、成员掩码、clamp、源 lane 偏移、
32 位数据目的寄存器和可选谓词。固定上游 parser 的真实 PTX 导出已通过专项检查。
旧式 shfl、错误位宽/操作数、未知/重复限定符均明确拒绝。mbarrier 的准入检查复用
既有形式合法性证明，没有新增异步程序、Observer 或存在性见证。

此项于 2026-12-03T08:36:04.341004+00:00 通过全新源码导出、全部旧证明与公理依赖回归。bulk/TMA/copy-mbarrier 和 bulk group 尚未开放；5 个既有
Kernel 闭环、Ampere 参数/noMixed 缺口和完整论文复现未完成的状态均保持。


## 实数谓词与既有 TMA 证书复用

Frontend/Predicate.lean 接入六种有序比较、可选 and/or/xor 组合及 selp。
复用现有实数比较和 typed select 求值器，没有改写算术语义；比较的第二个输出是
“先补比较结果，再与额外谓词组合”。f32/f64 源码中的常数、谓词取反和双目的地经
固定 parser 导出专项核查。FTZ、unordered/half 比较等未连接形式仍明确拒绝。
这里仍采用论文的精确实数抽象，不宣称 IEEE 比较/NaN/舍入性质。

incoming tile2D TMA 通过原有空间检查和实际事件来源接入统一 step/run。
Tests/Admission/TmaIntegration.lean 复用原 TMA 数据及 polling consumer 的同一执行、
同一见证、全部 22 项约束，并直接复用原通用输出证明。未新增异步程序、Observer、
存在性见证或传输/完成语义。bulkCopy、copyMBarrier 和 bulk group 指令仍未开放。

此项于 2026-12-03T09:25:11.361653+00:00 通过全新源码导出、全部旧证明与公理依赖回归。已迁移 Kernel 仍为 5，Ampere 参数/noMixed 依赖及论文其余
应用闭环仍未完成。


## MoE shared-arena component checkpoint

See [the component review](References/reviews/moe-pipeline-components.md). Routing and combine each have universal correctness, per-Pre joint nonvacuity, a Pre instance and frame in the same nine-buffer arena. Expert whole-loop closure and actual three-stage observed-memory handoff remain pending. Full public regression passed at 2026-12-03T17:27:08.886282+00:00 for this checkpoint; the five existing target closures and4/7 paper application families are unchanged.


## MoE 实际三阶段证明闭环

MoE 三个实际 Kernel 的完整证明及实际三阶段组合于 2026-12-03T19:46:32.517778+00:00 通过公开工作树完整隔离回归。实际交接使用前一阶段 observe，并逐阶段初始化私有 ABI；公共语义、原 Pre 和全部 22 项约束均未改变。详见 [MoEPipeline](Kernels/MoEPipeline/README.md) 与 [顺序闭环审查](References/reviews/moe-sequential-closure.md)。

详细审查见 [MoE 顺序闭环](References/reviews/moe-sequential-closure.md)。完整论文范围及语义对应仍未完成。


## generic→tensormap proxy fence 统一接入

已表示的 release/acquire 构造使用原有求值器与方向性关系；新增源码精确译码、统一准入、实际事件/寄存器/时钟保持证明，以及与此前bulk准入的保留关系。acquire 地址通过真实 memoryPointer 与 generic-global128B footprint 检查；没有从证明回调提供范围或结果。release无操作数，acquire要求字面量128；未知限定符、受限/fabric/反向拼写不会被忽略。

Common/PTX/AdmissionCompatibility.lean 分别保留早期准入和9a9578b的bulk集成准入，证明旧程序及同一图、关系、匹配上的组件证书可以迁移。ComponentConsistent不自动推出Consistent：仍须满足KernelAdmitted；最终Consistent仍为二者合取。原22项约束、已有Kernel源/Pre、求值器和所有异步完成规则保持原哈希。

此接入没有新增异步数据程序、Observer或存在性见证。已有控制fixture增加release/acquire两条指令并继续检查拒绝边界；当前所有项目源码和既有跨语言fixtures接受同一冻结快照检查。后续原始矩阵Post、参数语义、Hopper阶段与数据绑定、逐Pre共同非空洞性及完整规范对应仍属未完成。
