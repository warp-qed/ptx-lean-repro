# PTXLean 复现

**完整论文模型仍在复现中。** 当前统一公共模型已闭环 **8 个实际 Kernel**：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention，以及 MoERouting、MoEExperts、MoECombine。各自均有全称正确性、逐 Pre 同图一致且完成执行的非空洞性和独立 Pre 可满足性。实际三阶段 MoE 另有组合证书，不重复计入 Kernel 数；论文应用完成 **5/7 类**。剩余为 Ampere、Hopper；完整论文模型及 PTX 语义对应仍未认证。

实施范围、模块状态和后续验收见 [MODEL_IMPLEMENTATION.md](MODEL_IMPLEMENTATION.md)。论文对应见 [PAPER_MAPPING.md](PAPER_MAPPING.md)，指令范围见 [ISA_MAPPING.md](ISA_MAPPING.md)，信任与外部假设见 [TRUSTED_COMPUTING_BASE.md](TRUSTED_COMPUTING_BASE.md)。

基础统一 Consistent 与两个旧 Kernel 的迁移闭环已通过完整回归，当前推进必要机制与其余论文应用；见[公共模型接入审查](References/reviews/public-model-integration.md)。新增的公共模块逐项接入范围见[统一模型接入审查](References/reviews/unified-model-connection.md)，模块导入可达性单列于[模块清单](References/reviews/public-model-module-audit.json)。

以 [Formalizing PTX in Lean to Prove GPU Kernel Correctness](https://arxiv.org/abs/2611.04447) 为方法背景，逐个实现 PTX kernel 的 Lean 证明。各 kernel 的说明围绕具体计算、程序约束和证明步骤展开。

## Kernel 与验证状态

| Kernel | 计算 | 启动范围与数据类型 | 已验证结果 |
| --- | --- | --- | --- |
| [TwoThreadAdd](Kernels/TwoThreadAdd/README.md) | `C[t] = A[t] + B[t]`，`t ∈ {0,1}` | 一个 CTA、两个线程；u32 模加法 | 当前统一模型下全称正确性、逐 Pre 非空洞性、Pre 可满足性；历史附加证明保留 |
| [SimpleMegakernel](Kernels/SimpleMegakernel/README.md) | 原子领取两个任务，得到 `(x,y,counter)=(1,2,2)` | 两个 CTA、各一个线程；u32 原子加法与数据相关分支 | 当前统一模型下全称正确性、逐 Pre 非空洞性、Pre 可满足性；ticket 唯一性来自公共 RMW/CO 约束 |
| [Elementwise](Kernels/Elementwise/README.md) | `y[i] = alpha*x[i]+beta` | 一维 grid/CTA，带越界退出；exact-real f32 | 源码/参数槽位、统一准入、Pre 与实际轨迹已通过完整回归；全称正确性已通过完整回归；逐 Pre 非空洞性与联合定理已通过完整回归 |
| [ScalarMatmul](Kernels/ScalarMatmul/README.md) | row-major f32 矩阵乘 C=AB | 二维 grid/CTA，每线程一输出，任意 K 的真实 FMA 循环，K=0 合法 | 当前统一模型下的全称矩阵 Post、逐 Pre 同图非空洞性、普通 K/K=0 的独立 Pre 实例均通过完整回归；全部 22 项约束保留 |
| [FlashAttention](Kernels/FlashAttention/README.md) | O=softmax(alpha QKᵀ)V | 二维grid/CTA，每线程一输出，D/N两层真实循环；exact-real f32 | 全称Post、逐Pre同图Consistent且Complete见证、一般/空输出Pre实例均通过完整回归；独立74指令源码及Scale ABI见目录说明 |
| [MoERouting](Kernels/MoERouting/README.md) | 两个预计算分数的 top-1 路由，平局选专家 0 | 一维 grid/CTA；u32 路由、exact-real 分数 | 20 条实际 PTX；统一模型三项闭环及全局 frame |
| [MoEExperts](Kernels/MoEExperts/README.md) | 被选中专家的 D 次点积，另一个专家写零 | 两个专家、二维输出、实际越界退出；exact-real f32 | 54 条实际 PTX；统一模型三项闭环及全局 frame |
| [MoECombine](Kernels/MoECombine/README.md) | 相加两个专家输出 | 二维输出及越界退出；exact-real f32 | 29 条实际 PTX；统一模型三项闭环及全局 frame |

两个已迁移目录的 UnifiedKernel/UnifiedProof 使用公共 step、Consistent 和 Observer；旧局部文件保留供对照。MMA、ldmatrix、受保护 WGMMA 与顺序组合已接入；普通 f32/f64 访存、move、普通 FMA、二元算术及 ex2.approx.f32 已接通并通过完整回归。其他必要协议/应用及完整语义对应仍未完成。未进行 ptxas 汇编或 GPU 实机运行。

AmpereTiledMatmul 的原 Pre 诊断仍阻止全称正确性闭环，Hopper 应用也尚未完成；两者均未计入迁移数量。

[HopperMatmul](Kernels/HopperMatmul/README.md) 已保存独立68指令PTX及其同目录的规约、实际轨迹和部分证明。当前得到所有实际WGMMA事件的寄存器安全、描述符/操作数绑定、带明确内存前提的点积更新，以及成功acquire wait对应已完成mbarrier阶段，以及实际控制历史的初始化/到达来源、无invalidate、固定epoch和到达数—primary—pending守恒；新增证明已连接实际producer源码到达序列与同对象控制历史：二者逐项相等，primary等于源码到达序号；对加载到的T满足2≤T≤2^27的实际轨迹，tile g的producer arrive阶段等于⌊g/2⌋。现还证明128线程的实际WGMMA generation序列在源码顺序下逐项相同，实际迭代数相同；只要某个实际加载T≥2，其余线程加载T必与它相同。现还从实际源码屏障清单及原有readiness规则推出各线程CTA generation序列逐项相同，并将同一源码屏障序号连接到原barrierSW。现已在生产者实际加载T满足2≤T≤2^27的明确局部前提下，证明每个实际循环counter g对应的成功wait选择floor(g/2)，包含最后两块；该局部前提尚未由原Pre推出。现还证明任意实际完成路径不写ABI参数区，并在同一见证图的EnabledMemoryLaws明确前提下恢复四个参数，使原Pre条件接入wait phase定理；全局noMixed guard尚未从原条件推出。加载参数与原Pre的绑定、consumer wait对tile的匹配、数据可见性、原矩阵Post及逐Pre非空洞性仍未完成。源码与论文报告98条指令不同，未宣称作者源码身份相同。

MoE 三个实际 Kernel 的完整证明及实际三阶段组合于 2026-12-03T19:46:32.517778+00:00 通过公开工作树完整隔离回归。实际交接使用前一阶段 observe，并逐阶段初始化私有 ABI；公共语义、原 Pre 和全部 22 项约束均未改变。详见 [MoEPipeline](Kernels/MoEPipeline/README.md) 与 [顺序闭环审查](References/reviews/moe-sequential-closure.md)。

本次接入已有 generic→tensormap 的 release/acquire proxy fence：源码保留方向和scope，acquire 的128B范围由实际地址求值得出。统一入口仍使用同一22项约束；普通单向/受限/fabric形式继续明确拒绝。完整检查时间见 validation.json；这不建立 descriptor 编辑、跨launch刷新或 Hopper 原矩阵 Post。

## 阅读入口

- [Kernels/README.md](Kernels/README.md)：每个 kernel 文件夹的一般结构、各文件职责和说明文档的写法。
- [TwoThreadAdd/README.md](Kernels/TwoThreadAdd/README.md)：当前 kernel 的线程/地址映射、PTX 执行过程，以及从读值约束到最终定理的完整证明过程。
- [SimpleMegakernel/README.md](Kernels/SimpleMegakernel/README.md)：论文应用实例的原子 ticket 推导、分支控制流与完成观测证明。
- [SimpleMegakernel/PAPER_AUDIT.md](Kernels/SimpleMegakernel/PAPER_AUDIT.md)：与论文逐项对照、独立交错执行检查、约束消融反例及尚缺的语义包含证明。
- [Elementwise/README.md](Kernels/Elementwise/README.md)：18 条指令的仿射映射、实际参数字节与当前证明进度。
- [validation.json](validation.json)：最近一次 Lean 检查对应的源码哈希和定理依赖。

## 在 hina 上检查

```bash
ssh hina
cd ~/GPU_Kernel_形式化验证/PTXLean_复现
bash scripts/check.sh
```

检查入口会审核源码、检查各 kernel 的 PTX 与 Lean 生成区是否一致、运行已有前端测试和各实例的 audit.py 核验，再用 Lake 构建模型依赖，并逐文件交给 Lean 检查全部证明和 Tests/**/*.lean 的组件语义测试；组件测试不算完整模型的端到端验证。

修改当前 kernel 的 PTX 后，先更新其 Lean 生成区：

```bash
bash scripts/run.sh python -I Kernels/TwoThreadAdd/export_kernel.py
bash scripts/check.sh
```

环境采用项目级隔离：Lean 位于 `.toolchain/`，Python 虚拟环境位于 `.venv/`，缓存和临时文件位于 `.isolation/`，构建产物位于 `.lake/`。运行脚本只为子进程设置环境变量；工具链固定为 Lean 4.35.0；新模型的 Mathlib 固定为 v4.35.0 对应提交，具体修订见 lakefile.toml 和 lake-manifest.json，发布包地址及 SHA256 见 [toolchain.lock.json](toolchain.lock.json)。[bootstrap.sh](scripts/bootstrap.sh) 用于在 hina 重建项目内环境。统一检查使用单工作线程并关闭构建进程的标准输入。Python 使用远端系统解释器，虚拟环境不继承系统包；该隔离方式不是容器安全沙箱。

## 代码归属

`Common/` 仅容纳不依赖任何 kernel 特化选择的实现，目前包括通用函数更新操作 `put` 和正在重建的 `Common/PTX/` 基础模块。固定线程数、缓冲区布局、本例语义及约束、专用翻译器和测试均放入相应 kernel 文件夹。

`Frontend/` 保留通用语法 parser 和源码审计工具，`scripts/` 提供公共环境与检查入口。具体布局见 [Kernels/README.md](Kernels/README.md)。

## 开源组件

PTX 语法 parser 复用 [mlc-ai/tx-verify](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Tools/parse_ptx.py)，固定提交 `399dad554150824bb6e3784d8479808ff0c10e7b`。许可证、来源和哈希保存在 [Frontend/vendor/tx_verify/](Frontend/vendor/tx_verify/)。它是相关工作的开源组件；当前 Lean 模型与证明是本仓库的独立实现。

统一检查核验每个 Proof.lean，不导出证明文件的原生 C 代码；如需单独导出该原生产物，可显式调用相应模块的 Lake 构建目标。

项目子进程设置 MIMALLOC_ARENA_EAGER_COMMIT=0，以避免 hina 上观察到的 Lean 启动卡顿；不改动全局环境。

新模型的构建入口为 Common.PTX，基础定理依赖由 Common/PTX/Verify.lean 审核，并由统一检查执行。首次准备 Mathlib 时，在 hina 先运行 bash scripts/bootstrap_mathlib.sh；脚本使用项目内的固定版本依赖。机器可读的覆盖状态见 [model-status.json](model-status.json)。其中所有未实现项都仍属于目标范围，不代表允许执行时可省略的规则。


## 历史检查记录

以下为各检查点当时的状态。当前迁移数量与能力以顶部表格及 model-status.json 为准。

统一基础模型迁移已完成 1 个 Kernel：TwoThreadAdd 的全称正确性、逐 Pre 的共同一致性非空洞性和 Pre 可满足性均已通过完整隔离回归。SimpleMegakernel 已接入源码、启动及参数前缀，尚未完成迁移。论文完整 PTX 模型仍未完成；所有已验证异步成果保留。


完整隔离回归于 2026-12-02T12:35:40.185764+00:00 通过。TwoThreadAdd 与 SimpleMegakernel 在当前统一基础模型下均已完成全称正确性、逐 Pre 的共同非空洞性及 Pre 可满足性，正式迁移数量现为 2。此结论不等于完成论文全部 PTX 指令/协议、应用及语义对应认证。


同步 MMA 的真实数据/寄存器/协议连接、固定形式准入和 entry 源码解码，以及原有全部组件与两个 Kernel 的闭环，已于 2026-12-02T13:02:25.784572+00:00 通过完整隔离回归。ldmatrix 仍未开放准入：在接入前须修正其对 sm_80+ 非供地址线程的额外地址检查；相关规范见 NVIDIA PTX 9.4 §9.7.16.5.15。完整论文覆盖及语义对应认证仍未完成。

ScalarMatmul 同图闭环于 2026-12-02T21:31:52.534670+00:00 通过全量检查；当前正式迁移为 4 个 Kernel，其中论文应用 3 类。完整论文范围仍未完成。

全 CTA sync 的源码、实际事件与同次调用代次约束现已接入统一入口；必要专项检查通过，完整回归待确认。named-count/arrive/reduction、shuffle、fence/proxy 及普通异步复制的统一准入仍按当前能力显式拒绝，已验证组件继续保留。

full-CTA sync 同次调用代次约束与统一准入于 2026-12-02T22:00:21.723851+00:00 通过完整隔离回归。4 个已迁移 Kernel 的全称正确性、逐 Pre 同图非空洞性及 Pre 可满足性全部重新检查通过；完整论文模型仍未完成。

普通 cp.async 与 copy-family commit/full-wait/wait_all 已连接统一准入及实际事件保持。复用已有异步数据、分组完成、因果关系和组件证明，不新增 Observer 或存在性见证；copy 的 .read 及 bulk/TMA/mbarrier 仍明确拒绝。此接入服务于论文 Ampere 应用；完整回归已通过，完整论文模型仍未完成。

普通 copy-family 准入、真实事件保持、保留组件证明提升及必要 bit/shift 源码连接于 2026-12-02T22:29:58.493594+00:00 通过完整隔离构建、源码边界、全部 Kernel 证明及标准公理审计。未新增异步程序、Observer 或存在性见证；迁移数量仍为 4，完整论文模型仍未完成。

[AmpereTiledMatmul](Kernels/AmpereTiledMatmul/README.md) 已加入本地工作树：独立109指令 PTX、公共模型、源码对应、Pre 和真实参数前缀均在其目录中。尚无全称正确性或逐 Pre 非空洞性，不计入迁移数。实际参数/noMixed 证明依赖见[审查](References/reviews/parameter-bootstrap.md)。本轮完整回归已通过；完整论文模型仍未完成。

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


## 线性 bulk 与既有组件的统一复用

原有四条线性bulk路线、copy-mbarrier和bulk-group commit/full-wait/read-wait已接入统一准入与实际运行事件保持。准入检查保留路线、作用域、完成方式及cache组合限制，求值器继续检查动态大小、对齐、范围和所属对象；缺失barrier、错误完成方式或未支持的限定符不会退化成普通copy。

AdmissionCompatibility.lean证明旧准入程序仍可准入，已有ComponentConsistent证书保留同一执行图、关系与匹配见证。Consistent仍为KernelAdmitted与ComponentConsistent的合取，原22项约束及既有异步语义未删减。此接入没有新增异步测试程序、Observer或存在性见证；原有仅组件级的bulk fixture仍只计组件证据。

本批冻结检查状态以validation.json为准；完整论文/PTX语义对应尚未认证。上文历史检查点中的“尚未开放”仅描述该检查时刻，当前范围以本节及model-status.json为准。

Hopper新增实际输出写入来源、原Pre下逐byte缓冲区分离及条件化输入/map恢复。原始全局noMixed guard保持不变；仅在同一图EnabledMemoryLaws明确前提下恢复C指针与TMA descriptor，未完成原矩阵Post或逐Pre非空洞性。详见[Hopper证明过程](Kernels/HopperMatmul/README.md)与[输出及输入只读边界](References/reviews/hopper-output-and-input-readonly.md)。

Hopper的条件化map恢复现已传播到同一实际控制日志的全部循环项及启用的refill调用；原始全局noMixed guard仍未闭合，矩阵Post/逐Pre非空洞性未完成。

Hopper在显式同图EnabledMemoryLaws下已连接实际TMA传输的矩阵字节：覆盖四次prefill及同一实际联合日志的全部启用refill，保留真实source坐标、stage地址和shared-write事件。消费者数据可见性、完成phase、矩阵Post与逐Pre非空洞性仍未完成。详见[TMA矩阵数据证明](References/reviews/hopper-tma-matrix-data.md)。

Hopper实际TMA调用及其自身complete-tx已接到同图身份、source stage对象、2048/256字节计数和原控制历史；所有启用refill的矩阵写入与完成端点来自同一对调用。完成phase与消费者wait的对应仍未证明，未增加Pre或Consistent条件。见[完成事件与phase边界](References/reviews/hopper-completion-endpoint-and-phase.md)。

公共模型150模块的当前接入、拒绝边界、8个Kernel闭环及实际阻碍见[2026-12-04审查](References/reviews/current-model-integration-20261204.md)。旧快照仅保留为历史记录。
