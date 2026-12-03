# 公共模型接入审查（2026-12-03）

本文按源码、统一解释器、同图一致性约束和 Kernel 闭环分别记录实际范围。已有定义、专项证明和完整应用证明是不同层次。本文不声明完成论文复现或 PTX/硬件语义对应。

## 统一入口与实际闭环

公共入口仍为 Consistent = KernelAdmitted ∧ ComponentConsistent；后者要求同一个 ConsistencyWitness 在同一张实际事件图上满足全部 22 项 CandidateConstraints。程序准入扫描整份程序，包括未到达分支；未支持的指令或协议显式拒绝。

最近完整公开回归：2026-12-03T19:46:32.517778+00:00。目前闭环 8 个实际 Kernel：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention、MoERouting、MoEExperts、MoECombine；各自具备当前统一模型内的全称输出证明、逐 Pre 的 Consistent∧Complete 见证和独立 Pre 可满足实例。实际三阶段 MoE 另有顺序组合证书，不重复计入 Kernel 数。对应论文 5/7 类应用；TwoThreadAdd 是基础练习，Ampere、Hopper 尚未闭环。

Ampere 现在还有一份原始 Pre 下的完整负面诊断：同一张图通过全部 22 项约束、准入和 Complete，但违反 Post。这表明当前公共定义下该独立源码的全称正确性命题为假。该结论不外推到作者未公开的 94 指令 artifact 或 NVIDIA 硬件。不得把具体执行存在性当作逐 Pre 非空洞性，也不得把这份诊断计入已迁移数量。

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
| bulkCopy / copyMBarrier | backend、事件数据和协议组件及代表性证明保留 | foundationOpcodeReason 仍明确拒绝这两个构造及 bulk async groups；公共步进事件保持与准入接入未完成 |
| MMA 与 ldmatrix | m16n8k16 的 f16/bf16→f32、m8n8.b16 的支持形式已接入源码、实际 packed fragments、scalar read 事件与真实供应线程匹配；Ampere 诊断图上完整协议已检查 | 不等于任意 MMA/ldmatrix 形状或浮点位模式均支持；一般 K 的 Ampere 内存值/输出证明尚未闭环 |
| WGMMA | 已有 dense m64nNk16 half/BF16-to-f32、descriptor/swizzle/数据片段、组和寄存器完成协议、实际执行连接及准入 | 完整 Hopper TMA 双缓冲应用尚无端到端证明；完整语义对应未认证 |
| fence / proxy | 已接入 ordinary acq_rel/sc、alias、支持域内双向 async proxy fence，保留实际方向/范围相关约束 | 单向/restricted/fabric 及 tensormap release/acquire 的统一准入尚未完成 |
| 多 Kernel 顺序组合 | SequentialStage.input 从上一阶段实际 observe 传递全局字节，逐阶段继续用同一 Consistent/Complete；API 顺序计划与一般正确性/非空洞性组合已实现 | 当前 SequentialStage.protocolSupported 明确拒绝 TMA；不能宣称已实现跨 launch tensormap cache 刷新；三 Kernel MoE 已闭环；完整 ISA/模型语义对应仍未认证 |

## 需要修正的旧清单

model-status.json 中部分早期条目仍写 shuffle 源码未接入或 TMA 未准入，而较新的 integration 条目已准确记录接入。关闭本轮回归后应统一这些状态文字，保留“semantic_review pending”和全部未完成标记。状态更新只纠正清单，不改变模型定义，也不增加迁移数。

## 参数语义问题的证据边界

[论文 v1 §3.3](https://arxiv.org/html/2611.04447v1#S3.SS3) 将启动参数写入 G，并在无 mixed-size race 条件下约束读值和内存公理；公开正文未说明作者解释器如何具体处理每条 ld.param。

[PTX ISA 9.4 §5.1.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parameter-state-space) 说明 kernel 参数只读、在 grid 内共享。[§8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-consistency-model) 的关系跨状态空间，读取操作包含各类 ld；[§8.7.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#mixed-size-limitations) 说明 mixed-size race 时内存模型公理不适用。仅凭“参数只读”不能跳过这一保护条件，证明当前所有 Consistent 执行都读取原参数。

作者[工程说明](https://sf-tensor.com/engineering/formalizing-ptx) 还明确讨论外部 UB-freedom 假设。它与当前独立 Lean 定义的具体对应仍需复核，不能未经证明就加为 Pre 或一致性限制。

后续保持既有统一定义、原始 Pre 和负面诊断。任何参数绑定方案都必须单独说明其主要来源、与现有解释器的关系以及适用范围；“兼容若干组件证明”不等于证明 PTX 允许执行包含于新模型。

## 接下来实际依赖

1. 完成本轮同快照回归，发布原始 Pre 下的 Ampere 诊断和准确的状态说明。
2. 继续核对启动参数/源程序处理与论文实现差异，不能以多加证明引理绕过已证伪的全称命题。
3. MoE routing 在自己的文件夹内建立实际运行的完整分类、全局 4-byte 访问范围、统一内存约束下的参数/分数恢复，再证明全称路由输出与逐 Pre 联合非空洞性；之后连接 expert/combine 和顺序组合。
4. Hopper 应用及最终必要机制继续补齐；不因优先级调整删改已经验证的异步组件，也不扩展非必要异步边界测试。
