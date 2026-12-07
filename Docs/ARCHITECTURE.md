# 架构与文件组织

```text
kernel.ptx → Frontend → Program → KernelLaunch
                                      ↓
                           State / Oracle / step / run
                                      ↓
                         ObservedExecution / Event graph
                                      ↓
                      Consistent ∧ Complete → observe
                                      ↓
                        Correctness / Non-vacuity
```

| 目录 | 当前职责 |
| --- | --- |
| Common/PTX/ | 所有 Kernel 通用的数值、执行、事件、内存规则及由它们导出的引理 |
| Frontend/ | 固定上游 parser、源码 AST 导出、统一解码、声明与启动检查 |
| Kernels/<name>/ | 本 Kernel 的 PTX、规格、布局和全部专用证明 |
| Tests/ | 执行语义、内存模型、前端和统一准入测试 |
| Benchmarks/ | 引用现有 Kernel 的清单；不复制源程序，不伪造性能测量 |
| Docs/ | 当前架构、证明流程、覆盖、限制及下一阶段计划 |
| References/ | 固定来源和绑定当前源码的验证证据 |
| scripts/ | 隔离运行、结构检查、前端检查及 Lean 公理审计入口 |

Common 中模型与证明辅助模块保持现有文件位置，按职责在文档中区分；不为了目录样式重复定义数学对象。Common/Frontend 不导入具体 Kernel。MoEPipeline 通过公开阶段契约引用三个实际 Kernel；三个 MoE Kernel 还显式复用 MoEPipeline.ArenaObservationProof 的 arena 观察引理；此族专用依赖不进入 Common。结构检查只允许这条明确共享边界。

[Kernels.lean](../Kernels.lean) 仅导出当前 Kernel 模型；[Audit.lean](../Audit.lean) 覆盖全部当前 Lean 模块和项目定理。结构检查验证缺失 import、循环依赖、跨目录特化、文档链接与清单一致性。它不替代 Lean 或语义审核。
