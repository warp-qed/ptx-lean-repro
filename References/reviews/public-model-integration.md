# 当前公共模型接入与证明闭环

最新源码结构与接入审查：2026-12-04，代码基准ce75e5a。完整150模块分类、当前准入及实际闭环障碍以[当前审查](current-model-integration-20261204.md)为准。下方早期逐模块表仅为历史记录，不能用其中旧的“尚未准入”描述覆盖当前Admission。

最近空缓存完整模型回归：2026-12-04T02:22:03.519337+00:00；22项源码fixtures结束于02:33:33.488302+00:00。最新证明增量为763，并非新空缓存全量重建。目前闭环 8 个实际 Kernel：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention、MoERouting、MoEExperts、MoECombine；各自具备当前统一模型内的全称输出证明、逐 Pre 的 Consistent∧Complete 见证和独立 Pre 可满足实例。实际三阶段 MoE 另有顺序组合证书，不重复计入 Kernel 数。对应论文 5/7 类应用；TwoThreadAdd 是基础练习，Ampere、Hopper 尚未闭环。

公共入口仍为 Consistent = KernelAdmitted ∧ ComponentConsistent，全部 22 项约束作用于同一个实际图及见证。有 KernelAdmitted 时，已有 ComponentConsistent 证明可直接提升为 Consistent；不替换执行或 Observer。所有未支持形式仍明确拒绝。

完整模块清单见 [机器清单](../public-model-inventory.json)，精确机制状态及剩余义务见 [当前接入审查](integration-coverage-20261203.md)。Kernel 专用 PTX、布局和证明继续保留各自目录。

## 模块接入范围

| 模块族 | 当前接入 | 尚未完成或明确拒绝 |
| --- | --- | --- |
| 指令、寄存器、有限执行 | Instruction、Machine、Unified、Execution 以实际 oracle 和步数生成线程状态与事件；RunRules/RunEventRules 连接实际执行和图 | 支持形式的完整 PTX 对应、全部 qualifier/target/ABI 检查未认证；未支持形式拒绝 |
| 标量实数与谓词 | 既有精确实数算术、fma、已支持 div/exp2，以及有序比较和选择已从源码接入统一步进与准入 | IEEE 舍入、NaN、任意浮点位重解释等不在抽象中；其他未连接形式不能按名称推定支持 |
| 普通内存与参数 | 字节 footprint、地址空间、类型化载荷、初始字节与读写事件；真实 ld.param 保留 | 不能仅由参数只读推出无条件参数值正确；Ampere 的参数/noMixed 问题有完整执行证据 |
| 内存图与公理 | rf/co/sc 及竞争、taint、proxy/cause、API Observer 在同一图上组装 | 无 mixed-size race 时启用内存公理的结构必须保留；当前组装不构成论文或 ISA 的完整语义认证 |
| 完整 CTA barrier | sync 的 arrival/return、同调用配对、代次唯一/顺序、全 CTA 到达/退出豁免已接入 | named-count、arrive/reduction 等额外协议仍拒绝 |
| shuffle | shfl.sync.b32 的 up/down/bfly/idx 已从 parser/decoder 接入准入、真实事件和成员/partner 约束 | 不能仍标为“源码/准入未接入”；不额外产生内存 barrier 边 |
| 普通 cp.async | 实际数据读写、issue 身份、commit/wait、完成规则与完整因果组装已接入 | 不把 bulkCopy 或 copyMBarrier 的组件实现自动算作公共准入完成 |
| mbarrier | 已实现形式的 init/inval/arrive/expect_tx/complete_tx/wait 及 primary/conditional phase 组件，通过原 formValid 准入、真实事件、生命周期及因果兼容约束 | 全部 ISA 形式和版本的对应仍待复核；保留已通过的异步证明 |
| TMA | 已有 incoming tiled 2D、非 interleaved 传输形式，从源码到 evalTma2D 与准入、descriptor/data 身份、字节数据及 mbarrier 完成约束已接入 | 其他维度/模式/qualifier 不能静默降低；这不等于 Hopper 应用已完成 |
| bulkCopy / copyMBarrier | 支持的non-tensor/non-multicast bulk路线、generic/sharedCTA copy-mbarrier与bulk full/read组已准入，保留原事件/协议 | 动态范围/对齐/owner与静态route/scope/barrier/cache组合仍检查；未实现的模式无fallback，不代表完整异步语义对应已认证 |
| MMA 与 ldmatrix | m16n8k16 的 f16/bf16→f32、m8n8.b16 的支持形式已接入源码、实际 packed fragments、scalar read 事件与真实供应线程匹配；Ampere 诊断图上完整协议已检查 | 不等于任意 MMA/ldmatrix 形状或浮点位模式均支持；一般 K 的 Ampere 内存值/输出证明尚未闭环 |
| WGMMA | 已有 dense m64nNk16 half/BF16-to-f32、descriptor/swizzle/数据片段、组和寄存器完成协议、实际执行连接及准入 | 完整 Hopper TMA 双缓冲应用尚无端到端证明；完整语义对应未认证 |
| fence / proxy | acq_rel/sc、alias、支持域双向async及已表示的generic/tensormap release/acquire已准入，真实128B acquire与scope/方向/范围检查保留 | 单向普通fence、restricted/fabric等形式仍拒绝；跨launch tensormap缓存协议仍未实现 |
| 多 Kernel 顺序组合 | SequentialStage.input 从上一阶段实际 observe 传递全局字节，逐阶段继续用同一 Consistent/Complete；API 顺序计划与一般正确性/非空洞性组合已实现 | 当前 SequentialStage.protocolSupported 明确拒绝 TMA；不能宣称已实现跨 launch tensormap cache 刷新；三 Kernel MoE 已闭环；完整 ISA/模型语义对应仍未认证 |


## 历史审计与实现证据

以下保留旧快照，包含后来已完成的接入义务；当前状态请读取上方链接及当前Admission。

# 公共 PTX 模型接入审查与迁移优先级

范围：全部 Common/**/*.lean，逐项见下表和[机器清单](../public-model-inventory.json)。
检查了公共导入闭包、Unified.evalOpcode分派、CandidateConstraints字段及主要协议定义。
“参与构建”“接入组件”“开放统一准入”“完成论文语义对应”是不同状态。

## 统一入口及与组件的关系

Common/PTX/Consistency.lean 定义：

    def Consistent (e : ObservedExecution kernel) : Prop :=
      KernelAdmitted kernel ∧ ComponentConsistent e

KernelAdmitted要求各启动维度为正且几何结构有效、整个程序通过能力准入、地址窗口一致。
程序检查包括不可达分支；失败给出PC/原因，不用空程序或默认语义替代。
基础准入开放已实现的16/32/64位整数/谓词控制、普通标量访存及integer atomic；
普通访存也支持合法8位类型。宽乘法不接受64位源，128位/向量访存仍拒绝。

Consistent保留CandidateConstraints全部字段：放置、FaultFree、事件所有权/身份/唯一性、
RF/CO端点、SC结构、proxy形式、CTA barrier、mbarrier及序列化、bulk/copy-mbarrier完成、
shuffle、MMA、ldmatrix、WGMMA和MemoryAxioms。仍使用同一w.graph e及完整w.cause e。
没有为两个Kernel另建一致性或Observer定义。

已证明Consistent⇒ComponentConsistent；有KernelAdmitted时，ComponentConsistent⇒Consistent。
旧组件证明及同图见证因而可以复用。浮点和未接入扩展暂被准入拒绝，
原后台/因果规则/全部组件约束与异步验证保持不变。
基础入口不是完整论文覆盖或PTX/硬件语义认证。

## 已实现、未接入与缺失

| 机制 | 已有实现 | 实际缺口/处理 |
| --- | --- | --- |
| oracle、任意有限step/run、谓词/数据相关分支 | 公共Machine/Unified/Execution | 基础准入连接；旧Kernel尚未迁移 |
| 字节RF/部分CO/atomicity/SC-per-location/cause、Observer | 同图组件装配 | 每个Kernel需独立证明noMixed/无taint及输出，不得预设正确读取 |
| 参数区 | kernelParam地址空间、参数声明/槽位解码、ld.param后台 | 旧Kernel仍直接注入参数值，需实际字节读取和Pre初始化约束 |
| 源码前端 | 固定parser/AST导出、flat-body decoder、参数布局 | 综合module/target/ABI准入缺失；各Kernel源/launch对应需明确证明 |
| 普通整数/标量atom | 实际后台与前端检查 | 新入口已开放实现范围；优先两个旧Kernel |
| CTA/shuffle | 后台/匹配/组件约束 | 准入暂拒绝，后续按应用依赖接入 |
| TMA/mbarrier/cp.async/bulk | 数据/完成/协议与代表性验证 | 保留；暂停非必要专题新增，基础准入暂拒绝 |
| MMA/ldmatrix | 后台、fragment/供应者与32线程协议 | decoder和统一准入未接入，应用未迁移；并非完全没有实现 |
| WGMMA | 描述符/布局、数据、128线程协议与寄存器保护 | 语义对应和准入未闭环，两个基础Kernel后推进 |
| 多Kernel顺序组合 | Observer输出表示 | 联合history/顺序launch及tensormap例外尚无实现，不能仅I₂=observe(e₁)宣称完成 |
| wide/vector普通访存 | >8字节明确拒绝 | 标量分解/oracle/event粒度实现缺失 |
| NTA、Fence-SC、终止性、ld.global.nc、并发host/多GPU | 论文明确省略或列未来工作 | 保持论文边界，不把它们当成新增验收要求 |

依据：[论文§3.3–3.5及§5](https://arxiv.org/html/2611.04447v1#S3.SS3)。
本表是实现接入审查，未完成所有规范对应的语义认证。

## 两个旧Kernel闭环

当前公共模型迁移数0。历史私有ReadSource/ObserverOK及Earlier/NoSkipped/
CounterObservation不能代替公共PTX约束。历史证明保留供核对。
新证明必须接通实际PTX→公共decoder/step→真实参数与数据字节→同图约束/Observer→Consistent。

先完成TwoThreadAdd任意合法输入/初值的全称正确性、每个Pre启动的联合非空见证、
具体Pre可满足实例；再以公共RMW/CO推导SimpleMegakernel的ticket，
以公共API/cause推导counter最终值，完成相同三项闭环。
实际证明需要公共引理时再补，全部Kernel特化内容留在各自目录。

后续汇报以统一接入、论文机制覆盖、迁移数、全称/非空/Pre状态和实际阻碍为主；
不以新增定理或专题测试数量代替端到端进度。

## 全部公共模块

“根导入”指Common.PTX传递依赖；Verify由脚本独立检查。

| 模块 | 根导入 | 归类 | 判断 |
| --- | --- | --- | --- |
| [Common.Functions](../../Common/Functions.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Address](../../Common/PTX/Address.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Addressing](../../Common/PTX/Addressing.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Admission](../../Common/PTX/Admission.lean) | 是 | 统一基础准入 | 基础标量、普通复制、矩阵及指定 fence/alias/双向 async-proxy fence 准入；未接入协议明确拒绝；本轮完整回归通过 |
| [Common.PTX.Arithmetic](../../Common/PTX/Arithmetic.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.AsyncCompletionProvenance](../../Common/PTX/AsyncCompletionProvenance.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.AsyncCopy](../../Common/PTX/AsyncCopy.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.AsyncGroups](../../Common/PTX/AsyncGroups.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.AsyncTypes](../../Common/PTX/AsyncTypes.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.Atomic](../../Common/PTX/Atomic.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Barrier](../../Common/PTX/Barrier.lean) | 是 | 同步通信 | full-CTA sync 实际事件、ready、同次调用代次约束已接通并经全量回归；其他 barrier 形式仍拒绝 |
| [Common.PTX.BulkByteTransport](../../Common/PTX/BulkByteTransport.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.BulkCompletion](../../Common/PTX/BulkCompletion.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.BulkCopy](../../Common/PTX/BulkCopy.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.BulkDataRules](../../Common/PTX/BulkDataRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.BulkExecutionRules](../../Common/PTX/BulkExecutionRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.ByteGraph](../../Common/PTX/ByteGraph.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.CausalityAbsenceRules](../../Common/PTX/CausalityAbsenceRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.Codec](../../Common/PTX/Codec.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Communication](../../Common/PTX/Communication.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Completion](../../Common/PTX/Completion.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.ComponentConsistency](../../Common/PTX/ComponentConsistency.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Consistency](../../Common/PTX/Consistency.lean) | 是 | 统一基础准入 | 统一准入保留全部同图组件约束；当前支持整数/谓词、普通 f32/f64 及 FMA、整数原子、full-CTA sync、MMA/ldmatrix、受保护 WGMMA；普通 cp.async 接入完整回归已通过；其他未接通协议显式拒绝；普通 f32/f64 二元算术、显式舍入 div 与 ex2.approx.f32 源码及准入完整回归已通过 |
| [Common.PTX.CopyAwareCausality](../../Common/PTX/CopyAwareCausality.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.CopyMBarrier](../../Common/PTX/CopyMBarrier.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.CopyMBarrierDataRules](../../Common/PTX/CopyMBarrierDataRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.CopyMBarrierProtocol](../../Common/PTX/CopyMBarrierProtocol.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.CopyOrdering](../../Common/PTX/CopyOrdering.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.CopyWaitCausalityRules](../../Common/PTX/CopyWaitCausalityRules.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.CpAsyncDataRules](../../Common/PTX/CpAsyncDataRules.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.CpAsyncVisibility](../../Common/PTX/CpAsyncVisibility.lean) | 是 | 保留异步扩展 | 普通 cp.async 实际数据/完成/cause 组件保留；copy-family 准入已接通并通过完整回归；共享 bulk/WGMMA 后台不因此获得额外准入 |
| [Common.PTX.Event](../../Common/PTX/Event.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Execution](../../Common/PTX/Execution.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Finite](../../Common/PTX/Finite.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Instruction](../../Common/PTX/Instruction.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Launch](../../Common/PTX/Launch.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.LdMatrixMachine](../../Common/PTX/LdMatrixMachine.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.LdMatrixProtocol](../../Common/PTX/LdMatrixProtocol.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.LdMatrixTypes](../../Common/PTX/LdMatrixTypes.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MBarrierCounts](../../Common/PTX/MBarrierCounts.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.MBarrierLife](../../Common/PTX/MBarrierLife.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.MBarrierMachine](../../Common/PTX/MBarrierMachine.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.MBarrierProtocol](../../Common/PTX/MBarrierProtocol.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.MBarrierTypes](../../Common/PTX/MBarrierTypes.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.Machine](../../Common/PTX/Machine.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Memory](../../Common/PTX/Memory.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.MemoryAccessRules](../../Common/PTX/MemoryAccessRules.lean) | 是 | 来源引理 | 从实际求值提取数据与状态，迁移按需复用 |
| [Common.PTX.MemoryAxioms](../../Common/PTX/MemoryAxioms.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.MemoryDataRules](../../Common/PTX/MemoryDataRules.lean) | 是 | 来源引理 | 从实际求值提取数据与状态，迁移按需复用 |
| [Common.PTX.MemoryLaws](../../Common/PTX/MemoryLaws.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.MemorySpaceRules](../../Common/PTX/MemorySpaceRules.lean) | 是 | 来源引理 | 从实际求值提取数据与状态，迁移按需复用 |
| [Common.PTX.MmaFragments](../../Common/PTX/MmaFragments.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MmaMachine](../../Common/PTX/MmaMachine.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MmaProtocol](../../Common/PTX/MmaProtocol.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MmaTypes](../../Common/PTX/MmaTypes.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.Observation](../../Common/PTX/Observation.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Observer](../../Common/PTX/Observer.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Ordering](../../Common/PTX/Ordering.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Packing](../../Common/PTX/Packing.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.ProxyFenceMachine](../../Common/PTX/ProxyFenceMachine.lean) | 是 | 同步通信 | 双向 async proxy fence 已接入源码、公共求值和统一准入，保留 all/global/shared CTA/cluster 字节域；单向 tensormap/restricted/fabric 形式仍未准入 |
| [Common.PTX.ProxyOrdering](../../Common/PTX/ProxyOrdering.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.RealFunctions](../../Common/PTX/RealFunctions.lean) | 是 | 统一执行 | exp2 的既有精确实数后台已接通 ex2.approx.f32 源码和准入；其他 unary 形式仍需按论文必要范围接入，未声称 IEEE 数值性质 |
| [Common.PTX.RegisterAccess](../../Common/PTX/RegisterAccess.lean) | 是 | 寄存器依赖 | 真实寄存器访问描述，WGMMA保护使用；不生成同步 |
| [Common.PTX.RelationWellFormed](../../Common/PTX/RelationWellFormed.lean) | 是 | 同图内存/一致性 | CandidateConstraints/Observer/完整cause已装配；新入口保留所有字段 |
| [Common.PTX.Relations](../../Common/PTX/Relations.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.RunEventRules](../../Common/PTX/RunEventRules.lean) | 是 | 来源引理 | 已准入实际 step/run 的事件前缀保持，包括新开放 fence/alias/双向 async-proxy 控制；不生成跨线程执行调度 |
| [Common.PTX.RunRules](../../Common/PTX/RunRules.lean) | 是 | 来源引理 | 从实际求值提取数据与状态，迁移按需复用 |
| [Common.PTX.Scope](../../Common/PTX/Scope.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Shuffle](../../Common/PTX/Shuffle.lean) | 是 | 同步通信 | 执行及匹配规则已入组件；基础准入暂拒绝 |
| [Common.PTX.ShuffleTypes](../../Common/PTX/ShuffleTypes.lean) | 是 | 同步通信 | 执行及匹配规则已入组件；基础准入暂拒绝 |
| [Common.PTX.SpecialRegisterTypes](../../Common/PTX/SpecialRegisterTypes.lean) | 是 | 硬件放置 | 几何/采样放置规则已入组件；完整target校验仍分离 |
| [Common.PTX.SpecialRegisters](../../Common/PTX/SpecialRegisters.lean) | 是 | 硬件放置 | 几何/采样放置规则已入组件；完整target校验仍分离 |
| [Common.PTX.Swizzle](../../Common/PTX/Swizzle.lean) | 是 | WGMMA | shared-memory swizzle/描述符后台供已准入的受保护dense half/BF16 m64nNk16 WGMMA使用；其他形式不因此获得准入，完整布局/ISA对应仍未认证。 |
| [Common.PTX.TensorMap](../../Common/PTX/TensorMap.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.Tma2D](../../Common/PTX/Tma2D.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.TmaCompletion](../../Common/PTX/TmaCompletion.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.TmaDataRules](../../Common/PTX/TmaDataRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.TmaEventProvenance](../../Common/PTX/TmaEventProvenance.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.TmaExecutionRules](../../Common/PTX/TmaExecutionRules.lean) | 是 | 保留异步扩展 | 已有执行/数据/协议/完成规则和验证保留。准入须区分具体指令形式：普通cp.async已接入，bulk/TMA/mbarrier/copy-mbarrier仍未统一准入；后台存在或被组件约束引用不等于对应指令已获支持。非必要专题扩展暂停。 |
| [Common.PTX.Unified](../../Common/PTX/Unified.lean) | 是 | 统一执行 | 公共step/run已分派；未开放形式仍保留 |
| [Common.PTX.Value](../../Common/PTX/Value.lean) | 是 | 基础结构 | 被执行/字节模型使用；浮点按论文精确实数抽象 |
| [Common.PTX.Verify](../../Common/PTX/Verify.lean) | 独立检查 | 审计 | 脚本独立检查，不是运行语义 |
| [Common.PTX.WgmmaControl](../../Common/PTX/WgmmaControl.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaDescriptor](../../Common/PTX/WgmmaDescriptor.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaFragments](../../Common/PTX/WgmmaFragments.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaLayout](../../Common/PTX/WgmmaLayout.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaMachine](../../Common/PTX/WgmmaMachine.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaMatrices](../../Common/PTX/WgmmaMatrices.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaOperandMap](../../Common/PTX/WgmmaOperandMap.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaOrdering](../../Common/PTX/WgmmaOrdering.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaProtocol](../../Common/PTX/WgmmaProtocol.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaProtocolCore](../../Common/PTX/WgmmaProtocolCore.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaRegisters](../../Common/PTX/WgmmaRegisters.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaTypes](../../Common/PTX/WgmmaTypes.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.AtomicDataRules](../../Common/PTX/AtomicDataRules.lean) | 是 | 来源引理 | SimpleMegakernel 实际依赖：任意成功公共原子求值的原始地址、oracle 旧值/类型、实际参数/替换操作数、newValue 计算、字节编码、RMW 读写构造器、空间/属性/形状守卫及下一状态；并证明这些条件重建同一次求值。未新增语义假设。 |
| [Common.PTX.AtomicOrderingRules](../../Common/PTX/AtomicOrderingRules.lean) | 是 | 需求驱动共享证明 | 当前具体 Kernel 原子证明所需通用顺序引理 |
| [Common.PTX.FiniteRules](../../Common/PTX/FiniteRules.lean) | 是 | 矩阵求值数据连接 | 有限遍历的实际数据/成功执行连接引理已通过既有完整回归；供矩阵等指令的真实求值证明复用，不增加语义假设。 |
| [Common.PTX.LdMatrixDataRules](../../Common/PTX/LdMatrixDataRules.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MatrixRegisterRules](../../Common/PTX/MatrixRegisterRules.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MmaDataRules](../../Common/PTX/MmaDataRules.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.MmaExecutionRules](../../Common/PTX/MmaExecutionRules.lean) | 是 | 统一矩阵机制 | 支持的 m16n8k16 MMA 或 m8n8.b16 ldmatrix 已接入实际求值、事件及统一协议；ldmatrix 的 half 解释为显式元数据；已准入的受保护 WGMMA 范围另见对应模块 |
| [Common.PTX.PlainEventRules](../../Common/PTX/PlainEventRules.lean) | 是 | 按需共享引理 | 基础 Kernel 共同见证所需：从实际事件类别证明未使用扩展的全部协议，保留完整 cause 并在实际 PO/API/RF 界条件下证明方向界；未修改或省略任何一致性字段 |
| [Common.PTX.Sequential](../../Common/PTX/Sequential.lean) | 是 | 顺序组合 | 同一统一 Consistent/Complete 的顺序 history、实际 Observer 全局交接、独立 ABI 初始化与契约组合；TMA 明确拒绝，完整回归已通过 |
| [Common.PTX.WgmmaDataRules](../../Common/PTX/WgmmaDataRules.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX.WgmmaExecutionRules](../../Common/PTX/WgmmaExecutionRules.lean) | 是 | 统一矩阵机制 | dense half/BF16-to-f32 m64nNk16、原保护结果规则与实际执行/图已接入；fence/commit/full-wait 统一控制；完整回归已通过；语义对应仍未认证 |
| [Common.PTX](../../Common/PTX.lean) | 是 | 公共入口 | 导入模型；不等于完成支持范围 |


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

### 当前闭环补充：Elementwise

截至 2026-12-02T18:13:10.733181+00:00，TwoThreadAdd、SimpleMegakernel、Elementwise 已在同一准入公共模型下通过完整隔离回归及三项义务：任意 Consistent 且 Complete 执行的全称正确性、逐 Pre 的共同非空洞性、Pre 可满足性。Elementwise 的专用代码和三份证明均位于 Kernels/Elementwise；全部 22 项约束仍使用同一观察执行图和关系见证。正式迁移 3 个，其中论文应用 2 个。以上各节的待验收说明为当时检查点历史；当前准入及未完成范围以 model-status.json 为准，完整论文对应尚未认证。

当前公共模块清单已加入 IntegerConversion，完整路径及可达性见 References/public-model-inventory.json。当前共有 107 个清单模块；整数转换固定范围接入及三个已迁移 Kernel 已于 2026-12-02T18:54:58.826434+00:00 通过完整回归。此数量仅为审计清单大小，不能视为论文机制覆盖率。

必要 CTA sync 接入见 [cta-barrier-generation.md](cta-barrier-generation.md)。全部 22 项 CandidateConstraints 保留，barriers 字段增加同次调用 arrival/return 代次条件；普通异步组件和测试陈述不变。完整回归已通过。

full-CTA sync 同次调用代次约束与统一准入于 2026-12-02T22:00:21.723851+00:00 通过完整隔离回归。4 个已迁移 Kernel 的全称正确性、逐 Pre 同图非空洞性及 Pre 可满足性全部重新检查通过；完整论文模型仍未完成。

普通 cp.async 与 copy-family commit/full-wait/wait_all 已连接统一准入及实际事件保持。复用已有异步数据、分组完成、因果关系和组件证明，不新增 Observer 或存在性见证；copy 的 .read 及 bulk/TMA/mbarrier 仍明确拒绝。此接入服务于论文 Ampere 应用；完整回归已通过，完整论文模型仍未完成。

普通 copy-family 准入、真实事件保持、保留组件证明提升及必要 bit/shift 源码连接于 2026-12-02T22:29:58.493594+00:00 通过完整隔离构建、源码边界、全部 Kernel 证明及标准公理审计。未新增异步程序、Observer 或存在性见证；迁移数量仍为 4，完整论文模型仍未完成。

Ampere 独立源码及实际参数前缀接入中，尚未迁移；参数初值/noMixed 依赖见[专门审查](parameter-bootstrap.md)。没有取消全局内存保护条件或预设正确的 oracle 参数。

AmpereTiledMatmul 的独立109指令源码、规约/准入、Pre 可满足性、片段布局及任意完成线程的真实参数前缀于 2026-12-02T22:57:13.287130+00:00 通过完整隔离回归。它尚无全称 Post 或逐 Pre 同图非空洞性，不计入迁移数；正式闭环仍为4个，论文应用3/7类。参数/noMixed 审查仍未解决，公共 Consistent、全部22项约束及异步语义没有因此更改。

论文 FlashAttention 所需的普通 f32/f64 二元算术、显式舍入 div 和 ex2.approx.f32 已接通公共前端与统一准入，沿用既有精确实数后台；完整回归于 2026-12-02T23:24:53.138750+00:00 通过。未接通修饰符显式拒绝，未改变内存保护条件、参数绑定或异步语义。应用尚未迁移，数量仍为4。

标量实数扩展于 2026-12-02T23:24:53.138750+00:00 通过完整隔离回归。原有4个闭环 Kernel 及 Ampere 的既有源码/Pre/参数前缀阶段均重新检查通过。全部22项同图约束、全局混合尺寸竞争保护、参数规则和异步实现保持不变；完整论文模型及其他应用仍未完成。

[FlashAttention](../../Kernels/FlashAttention/README.md) 已加入工作树：独立74指令源码、公共模型、48字节 ABI、Pre/数学在线不变式、真实8参数前缀及任意有限实际运行的访存宽度/对齐不变式，均在本 Kernel 目录。noMixed、真实循环全称 Post 和逐 Pre 同图非空洞性尚未完成，不计入迁移数；当前仍为4个闭环、论文应用3/7类。完整回归待确认。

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

已有普通 acq_rel/SC fence、alias fence 及带实际字节域的双向 async-proxy fence 连接源码译码、统一准入和事件前缀保持。实际求值器、顺序/内存定义及所有异步完成规则未改；22 项共同约束全部保留。单向/受限制/tensormap/fabric/旧式 membar 形式仍明确拒绝，完整 target/ABI 及语义对应仍未认证。[接入审查](fence-integration.md)。完整隔离回归已于 2026-12-03T06:22:09.071031+00:00 通过，5 个闭环保持成立；Ampere 参数绑定阻碍仍存在。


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
