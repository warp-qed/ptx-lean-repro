# Kernel 目录约定

每个 kernel 在 `Kernels/<KernelName>/` 下拥有一个完整目录。先读该目录的 `README.md` 理解计算和证明，再按链接查看 PTX、Lean 规约与证明。

当前统一公共模型已闭环 **8 个实际 Kernel**：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention，以及 MoERouting、MoEExperts、MoECombine。各自均有全称正确性、逐 Pre 同图一致且完成执行的非空洞性和独立 Pre 可满足性。实际三阶段 MoE 另有组合证书，不重复计入 Kernel 数；论文应用完成 **5/7 类**。剩余为 Ampere、Hopper；完整论文模型及 PTX 语义对应仍未认证。

[HopperMatmul](HopperMatmul/README.md) 是尚未闭环的独立PTX重建。它保留本目录的源码、规约、导出器及全部专用证明；当前实际轨迹/寄存器安全/条件点积/成功acquire阶段证明不等于原始矩阵Post或逐Pre非空洞性，不计入8个迁移结果。详见本目录README中的逐步证明与限制。

MoE 三个实际 Kernel 的完整证明及实际三阶段组合于 2026-12-03T19:46:32.517778+00:00 通过公开工作树完整隔离回归。实际交接使用前一阶段 observe，并逐阶段初始化私有 ABI；公共语义、原 Pre 和全部 22 项约束均未改变。详见 [MoEPipeline](MoEPipeline/README.md) 与 [顺序闭环审查](../References/reviews/moe-sequential-closure.md)。

## 一般性结构

```text
Kernels/
├── README.md
└── <KernelName>/
    ├── README.md          # 这个 kernel 算什么、约束是什么、证明怎样完成
    ├── kernel.ptx         # 被证明的 PTX 源码
    ├── Ptx.lean           # 可选：本目录 PTX 原样语法树及源码哈希；不等于已完成语义解码
    ├── Kernel.lean        # 程序、Pre/Post，以及本例特化定义
    ├── Proof.lean         # 本例证明入口与线程语义等引理
    ├── CorrectnessProof.lean # 可选：同目录的完整正确性证明
    ├── NonvacuityProof.lean # 可选：同目录的合法执行及一致性见证
    ├── export_kernel.py   # 可选：本例专用解码/生成适配器
    ├── audit.py           # 可选：本例的论文对照、独立执行或反例核验
    └── test_frontend.py   # 可选：本例适配器的接受/拒绝测试
```

SimpleMegakernel 另有 PAPER_AUDIT.md、paper_reference.json 和 paper_audit.json，分别保存论文对照说明、固定参考和核验结果；这些专用材料留在该 kernel 目录内。

四个核心文件是 `README.md`、`kernel.ptx`、`Kernel.lean`、`Proof.lean`。专用适配器、测试及其他必要材料也归本目录；是否需要它们取决于具体 kernel，不要求为所有 kernel 创建空文件。

MoEPipeline 是三个实际 Kernel 的应用组合目录，保存共享 arena、阶段配置、交接合同及组合证明，没有第四条 PTX。三个阶段各自的 PTX、模型和专用证明仍完整保存在 MoERouting、MoEExperts、MoECombine 目录内。

## 各文件的职责

| 文件 | 应包含的内容 |
| --- | --- |
| `kernel.ptx` | 实际对应于证明的指令序列、参数声明和启动相关声明。 |
| `Ptx.lean`（可选） | 通用导出器生成的 PTX 语法树，保留声明、作用域、谓词、指令与操作数原始拼写，并记录源文件 SHA-256；它与本例其他材料放在一起。 |
| `Kernel.lean` | 本例的程序表示与 `Pre/Post`；依赖的启动配置、数据布局和证明用轨迹标准形也集中于此；当前统一证明使用公共执行和一致性语义。程序由工具生成时，生成区与手写规约用标记分隔。 |
| `Proof.lean` | 线程轨迹、读值来源、同步或写入约束等本例需要的引理，以及最终正确性和合法完成执行存在性定理。较长证明可按下文约定在同目录拆为 CorrectnessProof.lean、NonvacuityProof.lean；不拆到公共目录。 |
| `README.md` | 从该 kernel 的计算出发，解释代码与证明如何对应；给出真实引理名称和源码链接。 |
| `export_kernel.py`（可选） | 只处理本例需要的 PTX 形式，生成或核对本目录 `Kernel.lean` 的程序区。无法支持的形式应报错。 |
| `test_frontend.py`（可选） | 检查该适配器支持哪些输入、拒绝哪些输入。 |

当前公共检查入口会调用已有的 `export_kernel.py --check` 和 `test_frontend.py`，如目录中有 audit.py，也会执行 audit.py --check。随后通过 Lake 构建模型模块，再逐文件交给 Lean 检查全部 Proof.lean。证明检查覆盖全部文件，原生代码导出是独立构建任务。添加其他检查形式时，应相应更新检查入口。

## 具体 kernel 的 README 怎样组织

默认读者已掌握论文中的语义与证明框架。文档按以下顺序说明该 kernel：

1. **计算与线程映射**：计算公式、输入输出类型、线程/块负责的数据，以及相关内存布局。
2. **PTX 实现**：按计算阶段解释实际指令，指出地址、读写、同步或分支的关键位置。
3. **规约与适用范围**：列明 `Pre/Post`，区分 Lean 中编码的条件与调用侧仍需保证的条件。
4. **证明过程**：从具体线程行为出发，说明每一步已知什么、用哪个引理、得到什么，直到最终输出；保留关键公式和实际 Lean 片段。
5. **存在性与附加结论**：说明如何构造合法完成执行，前置条件如何可满足；列出本例实际证明的内存保持等性质。
6. **验证记录与边界**：检查命令、已检查定理，以及该实现尚未覆盖的行为。

证明步骤应对应本例的实际依赖。例如，独立逐元素加法需要论证“输入地址无人写入”和“输出地址的写值唯一”；其他 kernel 应按自身的同步、归约或数据流来组织，不照搬这个证明顺序。

## 公共代码的边界

只有与所有 kernel 的特化选择无关的实现才进入 `Common/`。固定线程数、数组名称与布局、启动假设、仅适用于某个片段的语义/内存约束，以及专用解码器，都留在本 kernel 目录。

`Frontend/vendor/` 中的通用 parser 可以供各目录适配器调用。仅仅预计未来会复用，不足以把本例特化实现移入公共目录。

## 新增一个 kernel 时

新建对应目录并填写四个核心文件，在 Kernels.lean 中导入相应模型，并在仓库根 README 中登记计算和验证状态。若使用本例专用的转换或测试工具，将其放在同一目录。所有 Lean 安装、构建与检查继续在 hina 的项目隔离环境内进行。

尚未完成或尚未验证的部分应明确标注；最终定理必须对应本目录实际保存的 PTX、模型和规约。

## 完整模型迁移状态

TwoThreadAdd 与 SimpleMegakernel 已在当前统一公共模型下完成全称正确性、逐 Pre 共同非空洞性和 Pre 可满足性，并通过完整回归。旧 Kernel.lean/Proof.lean 保留作历史对照，实际统一证明位于各自 UnifiedKernel.lean/UnifiedProof.lean。完整论文范围的模型/应用及语义对应仍未完成。

Elementwise 从一开始使用公共模型，所有 PTX、语法树、专用规约和证明同目录保存；源码/准入/Pre 和实际轨迹已通过完整回归，全称正确性已通过完整回归；逐 Pre 非空洞性和联合定理已通过完整回归，已计入迁移闭环。只有全称正确性、每个 Pre 的合法完成执行和 Pre 实例全部通过，才更新完成数量。

各目录的 Ptx.lean 均由固定通用 parser 导出并检查源码哈希；语法绑定和实际执行/一致性证明是不同义务。更改 kernel.ptx 后使用本目录导出脚本更新；--check 仅核对不写入。

## 旧模型迁移期间

同一Kernel可暂存UnifiedKernel.lean与UnifiedProof.lean，分别承载公共模型下的本例规约/布局与证明，
与该目录同一PTX/源码AST一起审查；历史Kernel.lean/Proof.lean保留供对照。
检查入口匹配各Kernel目录下所有*Proof.lean并逐份从源码检查，不能仅因新文件命名而遗漏。
只有公共Consistent下全称正确性、每个Pre启动的联合非空见证、具体Pre实例全部通过后才计迁移完成。


迁移期间每个已有 Kernel 同目录保留两组文件：Kernel.lean/Proof.lean 是历史局部模型；
UnifiedKernel.lean/UnifiedProof.lean 是接入 Common.PTX 统一执行、Consistent、Observer 的模型和证明。
kernel.ptx/Ptx.lean 由两组文件共同引用，源程序不拆分。共同一致性见证也放在该 Kernel 自己的 UnifiedProof.lean 中。
只有通用且被实际证明需要的引理才放 Common；模型覆盖和完成状态见各目录 README 与 model-status.json。

同一个 Kernel 的证明较长时，可以在其目录中分别保留 Proof.lean、CorrectnessProof.lean、NonvacuityProof.lean；PTX、模型、专用布局与所有证明仍同目录，不按证明阶段拆到 Common。

## 历史阶段检查记录

下列段落记述当时状态；当前闭环数量以本页顶部和 model-status.json 为准。

[ScalarMatmul](ScalarMatmul/README.md) 的 42 条实际 PTX、二维线程映射、任意 K 循环和 K=0 路径已在统一模型下完成闭环，并通过完整回归。正式迁移共 4 个 Kernel，其中论文应用 3 类；完整论文模型和剩余应用仍未完成。

[AmpereTiledMatmul](AmpereTiledMatmul/README.md) 接入中。它的 PTX、Ptx.lean、Kernel.lean、Proof.lean、导出/检查脚本和说明全部位于该目录；源码/准入/Pre/布局及实际参数事件的阶段检查不等于端到端闭环。正式迁移仍为4个。

[FlashAttention](FlashAttention/README.md) 已加入工作树：独立74指令源码、公共模型、48字节 ABI、Pre/数学在线不变式、真实8参数前缀及任意有限实际运行的访存宽度/对齐不变式，均在本 Kernel 目录。noMixed、真实循环全称 Post 和逐 Pre 同图非空洞性尚未完成，不计入迁移数；当前仍为4个闭环、论文应用3/7类。此源码/组件检查点于 2026-12-03T00:00:49.848109+00:00 通过完整隔离回归。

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
