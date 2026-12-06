# Kernel 目录

每个 Kernel 独立保存其 PTX、Lean 模型、规约和全部专用证明。目录中的说明面向已理解论文的读者，解释实际计算、线程与地址映射、证明过程和当前限制。

已发布基线检查了9个Kernel：AmpereTiledMatmul、TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、FlashAttention、MoERouting、MoECombine、MoEExperts，包含原始规约下的全称正确性、逐Pre合法完成执行和Pre实例，以及MoEPipeline实际三阶段组合。这9个包含额外入门例子TwoThreadAdd，对应论文8/9个entry、6/7类应用；完整论文模型仍未完成。

统一固定参数、按值描述符及其实际 generic/global 别名的读取规则，已通过本轮完整依赖闭包和公理审计。九个既有 Kernel 及实际 MoE 组合已重新验证。HopperMatmulParam 已证明实际入口、固定描述符来源和完整完成执行轨迹；矩阵 Post 与联合非空洞性尚未完成，因此不计入已迁移数量。旧 HopperMatmul 的全局描述符反例只用于诊断当前重建模型，不能代替新 ABI 的正确性证明。

| 文件 | 用途 |
| --- | --- |
| kernel.ptx | 本 Kernel 的实际 PTX 源码。 |
| Ptx.lean | 通用 parser/exporter 生成的完整语法树，保留原始拼写和源码哈希。 |
| Kernel.lean | 本 Kernel 的公共 PTX 模型实例、启动配置、内存布局和原始 Pre/Post。 |
| SourceProof.lean 或相关来源证明 | 在 Lean 中检查源指令到模型指令的对应、准入与 ABI。 |
| DirectParameterProof.lean 或相关参数证明 | 证明入口参数从固定 host 字节读取，不依赖 Oracle；按值描述符还核对完整对象和实际地址转换。 |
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

[当前迁移状态](../model-status.json)及 References 中的记录绑定本轮通过检查的源码与传递依赖。完整项目检查通过，不等于完整论文模型或硬件语义对应已经认证。
