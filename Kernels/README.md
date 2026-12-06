# Kernel 目录

每个 Kernel 独立保存其 PTX、Lean 模型、规约和全部专用证明。目录中的说明面向已理解论文的读者，解释实际计算、线程与地址映射、证明过程和当前限制。

当前直接参数模型已检查 9 个 Kernel：AmpereTiledMatmul、TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、FlashAttention、MoERouting、MoECombine、MoEExperts。均具有原始规约下的全称正确性、逐 Pre 的合法完成执行及 Pre 实例。MoEPipeline 已通过实际三阶段组合检查（不额外计入 Kernel 数量）；HopperMatmul 尚未形成端到端闭环。这9个包含额外入门例子 TwoThreadAdd；对应论文8/9个 entry、6/7类应用。完整论文模型仍未完成。

| 文件 | 用途 |
| --- | --- |
| kernel.ptx | 本 Kernel 的实际 PTX 源码。 |
| Ptx.lean | 通用 parser/exporter 生成的完整语法树，保留原始拼写和源码哈希。 |
| Kernel.lean | 本 Kernel 的公共 PTX 模型实例、启动配置、内存布局和原始 Pre/Post。 |
| SourceProof.lean 或相关来源证明 | 在 Lean 中检查源指令到模型指令的对应、准入与 ABI。 |
| ModuleAdmissionProof.lean | 完整单入口模块的版本/target/声明/ABI 地址检查、与既有 program 的相等证明及源码启动要求。 |
| SourceLaunchProof.lean | 从完整源模块构造公共 KernelLaunch，证明与既有 kernel 相同；基础两例同时组合原 Pre 下的正确性、联合非空洞性及 Pre 实例。 |
| DirectParameterProof.lean 或相关参数证明 | 证明入口参数从固定 host 字节读取，不依赖 Oracle。 |
| Proof.lean 及其他专用证明文件 | 实际执行、循环不变式、内存值、同步、Observer、正确性和存在性。 |
| Certificate.lean（如有） | 导入全部依赖并输出核心定理的公理依赖。 |
| README.md | 说明 Kernel 的计算与规约，以及各证明模块如何连接。 |
| export_kernel.py（如有） | 使用通用导出器更新或检查本目录的完整源 AST。 |

一般证明顺序：

1. 说明计算与原始 Pre/Post，并独立证明 Pre 可满足。
2. 检查源码、ABI、指令支持和实际入口参数读取。
3. 证明实际线程轨迹、控制流和循环不变式。
4. 从同一个执行图的公共 Consistent 约束推出读取值、同步关系及 Observer 输出，证明原始 Post。
5. 为每个满足 Pre 的启动构造同一个候选及完整约束见证，证明 Consistent 与 Complete 同时成立。

只有以上三项最终结论均检查通过，才计入迁移完成。每个 Kernel 的专用固定尺寸、布局、启动假设、适配器和引理都留在其目录；仅所有 Kernel 通用的模型与引理进入 Common/PTX。

TwoThreadAdd 与 SimpleMegakernel 的 Kernel.lean、Proof.lean 已直接使用公共模型；不保留旧局部解释器或并行的 UnifiedKernel/UnifiedProof 文件。源码历史由 Git 保存。

[迁移状态](../model-status.json)记录当前结果；各 References/*-direct-parameter-check.json 记录核心结论及传递依赖哈希。历史版本的通过记录不能替代本轮验证。
