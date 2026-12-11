# CTA barrier：当前接口与证明边界

本页说明同一公共模型中 CTA barrier 的实际接入，不将局部协议证明当作完整 ISA 行为包含关系。规范固定为 [PTX ISA 9.4 §9.7.15.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-bar)；完整检查状态见 [validation.json](../validation.json)。

## 文件和数据流

| 文件 | 作用 |
| --- | --- |
| [Frontend/CTABarrier](../Frontend/CTABarrier.lean) | 将支持的 sync 拼写、资源和可选计数解码为同一 BarrierInstruction；区分 bar 的 aligned 别名。 |
| [Frontend/ProtocolRegisterTypes](../Frontend/ProtocolRegisterTypes.lean) | 检查资源及计数的实际声明寄存器类型。 |
| [Frontend/ModuleFeatures](../Frontend/ModuleFeatures.lean) | 按实际源码拼写、操作数及模块 header 检查版本/目标；完整 body 含不可达指令。 |
| [Admission](../Common/PTX/Syntax/Admission.lean) | 统一程序准入：sync、资源形式、可选计数形式；arrive/reduction 不因此获得支持。 |
| [Unified](../Common/PTX/Execution/Unified.lean) | evalBarrier 读取真实操作数，检查资源及计数，在公共线程执行中产生 arrival/return。 |
| [Barrier](../Common/PTX/MemoryModel/Protocols/Barrier.lean) | 实际 generation 匹配、同一调用的 arrival/return、无计数及显式计数的就绪条件。 |
| [BarrierDataRules](../Common/Proof/Execution/Collectives/BarrierDataRules.lean) | 从真实成功执行恢复操作数和事件对；不假设 barrier 已由全图证明合法完成。 |
| [BarrierSourceOrdinalRules](../Common/Proof/Witness/BarrierSourceOrdinalRules.lean) | 从实际指令前缀和事件恢复每线程到达次序，用于构造真实匹配。 |
| [CTABarrier 前端回归](../Tests/Frontend/CTABarrier.lean) | 解码、整个模块的版本边界及不可达形式检查。 |
| [BarrierInvocation](../Tests/MemoryModel/BarrierInvocation.lean) | 排除将返回匹配到另一次调用的 generation；检查实际同调用配对规则。 |

## 支持形式与分层检查

支持 `bar.sync`、`bar.cta.sync`、`barrier.sync`、`barrier.cta.sync` 及后两者的 `.aligned` 形式。`bar.sync` 族保留其 aligned 含义。资源为 u32 立即数或寄存器，实际资源号必须在 0 到 15 之间。

可省略计数，也可给出 u32 立即数或寄存器计数。静态立即数必须为正的 32 倍数；寄存器的实际值还由公共执行器检查。当前执行器拒绝零值、非 32 倍数及大于本 CTA 线程总数的值。这是当前明确的支持边界，不是对所有 PTX barrier 行为的完整认证。

计数进入实际 `BarrierUse`。同一 `CandidateConstraints` 的两个计数字段检查 `validCount`，原 barrier 协议仍负责就绪及 generation；不能只通过形式检查就宣称同步发生。`FullCTABarrierRules` 是当前结构名，其字段同时表示无显式计数和已接入的显式计数就绪义务。

版本/目标条件区分实际拼写：原始立即资源、无计数 `bar.sync` 的指令门限为 PTX1.0/sm10；寄存器资源或显式计数需要 PTX2.0/sm20；`barrier` 拼写需要 PTX6.0/sm30；显式 `.cta` 需要 PTX7.8。连接后的完整源码接口仍保留已有 PTX6.0/sm70 下限，逐指令检查不会开放旧架构源码接口。`bar.sync` 和 `barrier.sync` 不受 `.cta` 的新版本门限误伤。

## 从实际事件到同步

设返回事件为 r，其资源及 generation 为 b、g。无显式计数时，当前规则要求本 CTA 每个实际线程 t 满足：

```text
Arrived(t, b, g) ∨ ExitedBeforeGeneration(t, b, g)
```

显式计数 n 的当前就绪字段要求存在真实参与线程列表 T：

```text
Nodup(T) ∧ |T| = n ∧
∀ t ∈ T, t 是本 CTA 的启动线程 ∧
  (Arrived(t, b, g) ∨ ExitedBeforeGeneration(t, b, g))
```

同一 CTA、资源及 generation 的实际 arrival 还必须属于 T，并使用相同的有效计数；省略计数的有效值为本 CTA 线程数，因此与显式写出的同值不冲突。返回线程所在 warp 的每个实际启动线程也须已经到达，或持有原退出豁免。参与列表不能任选其他 warp 的到达者来绕开这项义务，也不能漏掉同代的额外实际 arrival。

这组补充直接进入原 `namedCountReady`，不另设一致性谓词；无显式计数的 `ready`、原全部22项字段及异步协议保持。当前新源码是否通过检查，以 validation.json 的 pending 标志为准。

返回还须有自身实际 arrival、相应程序顺序和同一次调用的精确 arrival/return 配对，不能任选某个较早 arrival。每个线程同资源同代际至多有一次到达，线程内后续到达属于更晚代际。

当 n 等于 CTA 总线程数时，`full_cta_named_count_synchronizes` 由参与列表无重复、实际线程子集和相同基数推出全体线程被集合覆盖；对未获退出豁免的线程，继而导出其实际 arrival 到该 return 的原 `barrierSW`。该定理使用原关系定义；它不额外定义一套 Kernel 专用同步。

## 尚未认证的范围

当前统一准入仍明确拒绝 arrive、reduction 和 cluster barrier。显式计数已表示同代计数、实际参与集合及返回者所在 warp 的就绪义务；部分末尾 warp 的计数解释、warp 到达的完整粒度、退出计数、代际复用和 aligned 收敛条件的独立 ISA 对应仍未完成。现有就绪字段和完整 Kernel 检查不能代替这些审核，也不构成 UB-freedom 证明。完整模型与语义认证标志继续为 false。

[BarrierExitCount](../Tests/MemoryModel/BarrierExitCount.lean) 用32线程 CTA 的具体协议图区分一名实际到达者和31名已退出者。回归同时检查“只计实际 arrival”的子句会拒绝该例，以及含退出豁免的全部 CTA barrier 字段可成立；这是协议图回归，不声称完整解释器候选或完整 Consistent 证书。不能替已退出线程凭空制造 arrival 或同步边。

[BarrierNamedCohort](../Tests/MemoryModel/BarrierNamedCohort.lean) 分别检查同代32/64计数冲突、跨两个不完整 warp 的32个 arrival，以及32人代际包含33个不同实际到达者的拒绝；均为固定 generation 的具体协议图检查，不声称整个程序不存在其他合法代际匹配。

## 与论文要求及外部假设的区分

论文[§3.5](https://arxiv.org/html/2611.04447v1#S3.SS5)要求full-CTA的独立arrival/return、自然数generation、同代就绪和退出豁免；当前`ready`、`exitedBeforeGeneration`、`ownArrival`与`pairedReturn`分别实现这些义务，`barrierSW`只使用实际arrival和return。generation的线程内严格增长及同代唯一性禁止把同一线程的后续调用当作前代到达；退出豁免不产生额外同步边。显式计数是当前额外支持范围，不拿它替代论文的full-CTA规则。

论文[§3.3及§5.3](https://arxiv.org/html/2611.04447v1#S5.SS3)把ISA层UB-freedom留作外部假设。当前aligned标志被保存，但没有从公共解释器和全部实际轨迹证明aligned收敛；因此不能将模型证书宣传为UB-freedom证明。这个边界不要求给原Pre添加收敛、正确Oracle或预期结果，也不理由此放宽已有就绪约束。本次核对没有修改运行语义或统一22项约束；它是所列论文条款的源码审核，不是新增Lean等价定理或完整ISA认证。

## 论文 full-CTA 规则的可检查对应

| 文件 | 作用 |
| --- | --- |
| [FullCTABarrierSpecification](../Common/Proof/Correspondence/FullCTABarrierSpecification.lean) | 直接从实际 event? 定义 arrival、return、同代到达、退出豁免、SW 与 FullRules；不调用协议查询或 ready helper。 |
| [FullCTABarrierCorrespondence](../Common/Proof/Correspondence/FullCTABarrierCorrespondence.lean) | 核对上述事件视图和公共协议，给出省略计数范围的双向等价，以及同一统一候选见证中的 single/stream 连接。 |
| [full-cta-barrier-check.json](../References/full-cta-barrier-check.json) | 绑定这两个模块及真实依赖闭包，列明正反方向和未认证的 ISA 条件。 |

`PaperCTA.Arrival g a p u` 直接表示 `g.event? a = some ⟨.program p, .barrierArrive u⟩`；Return 同理。Arrived 要求实际 arrival 的线程、资源和 generation 匹配。Exempt 要求实际 threadExit，并要求该线程在此资源上的每一个实际 arrival 都属于更早代际；不是把某个线程从输入集合里删除。

`arrival_view`、`return_view`、`arrived_iff` 和 `exemption_iff` 双向连接原事件查询及退出条件。`synchronization_iff` 进一步证明原 barrierSW 恰好来自同 CTA、同资源、同 generation 的实际 arrival/return；豁免本身不产生虚构 arrival 或同步边。

`of_model` 将原 FullCTABarrierRules 的资源界限、自身到达、同代唯一性、线程内代际增长、全 CTA ready 和同次调用配对转为直接事件规则。`full_rules_iff` 在每个实际 return 都省略计数的范围内提供反方向：原 namedCountReady 字段仍存在，此时因没有显式计数 return 而不触发。该范围是比较定理的显式作用域，不是新 Kernel Pre，也不是对额外 named-count 支持的完整 ISA 认证。资源界限及 phase/slot 配对属于保留的合法性和事件表示条件，与论文的就绪/SW 条款一起列明。

`CandidateConstraints.paper_full_cta` 和 `Consistent.paper_full_cta` 保留原所有22项约束及同一个 witness/barrier generation 映射。single 使用实际统一图；stream 使用该共同图的实际每启动协议投影，不为每个阶段另外选择 generation 或一致性见证。

运行语义、原 Pre/PTX/Post、计数协议和异步语义保持。此项不证明 aligned 收敛、warp 级计数或 UB-freedom，不据此提高完整模型/硬件认证等级。当前 Lean 与公理审计范围见 validation.json。
