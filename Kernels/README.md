# Kernel 目录

每个 Kernel 独立保存 PTX、Lean 模型、规约及全部专用证明。说明面向已理解论文的读者，解释计算、线程/地址映射和实际证明过程。

本轮 10 个 Kernel 完成统一模型下的全称正确性、逐 Pre 联合非空洞性及 Pre 可满足性；包含新增的按值描述符 HopperMatmulParam 和额外基础例子 TwoThreadAdd。实际 MoE 顺序组合另有证书。独立变体覆盖论文所述 7 类应用的计算职责，完整模型语义覆盖和作者源码身份仍未认证。

HopperMatmulParam 使用 68 条独立 PTX；旧 HopperMatmul 全局描述符版本仅保留已验证反例诊断，不计为另一项迁移。所有入口固定字节读取及普通数据 Oracle 共用公共模型。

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
