# Kernel 目录规范

每个 Kernel 的 PTX、Lean 程序、规格和全部专用证明放在同一目录。当前正式集合见 [基准清单](../Benchmarks/manifest.json)；10 个独立 Kernel 均有全称正确性、逐 Pre 联合非空洞性及独立 Pre 实例。实际 MoE 顺序组合另列。

| 文件 | 职责 |
| --- | --- |
| kernel.ptx | 实际被证明的独立 PTX 程序 |
| Ptx.lean | 通用 exporter 生成的源 AST 与原始字节哈希 |
| Kernel.lean | 公共模型实例、启动配置、布局和原始 Pre/Post |
| SourceProof.lean 等 | 源程序、准入、ABI 和启动对应 |
| DirectParameterProof.lean 等 | 实际固定参数直接读取 |
| Proof.lean | 本 Kernel 统一证明入口；复杂证明可在同目录多文件组织 |
| Certificate.lean（如有） | 最终结论及公理依赖入口 |
| README.md | 计算、规格、实际推导与验证范围，按用户要求的 11 节组织 |
| 专用 Python 工具（如有） | 只处理本目录的适配/导出/检查 |

证明流程是：源程序对应 → 实际轨迹 → 同图事件与关系 → Oracle 值 → 计算与 Observer → 全称 Post；另构造同图 Consistent/Complete 见证和独立 Pre 实例。完整说明见 [PROOF_WORKFLOW](../Docs/PROOF_WORKFLOW.md)。

只有所有 Kernel 通用的语义与引理进入 Common；固定线程数、矩阵布局、特定 PC 和原始 Pre 均留在各目录。`MoEPipeline` 通过三个实际 Kernel 的公开契约进行组合，没有另造执行器或复制程序。
