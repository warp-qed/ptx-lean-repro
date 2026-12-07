# Goal 与阶段顺序

完整目标保持为：独立实现论文 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1 的完整建模范围，尽最大可能贴近论文；统一执行、字节内存、同步/proxy/异步扩展和顺序 Kernel 组合，完成原始规格下的正式应用证明，并按 REQUIREMENTS.md 建立通用、可复用、语义可靠的框架。

## 当前收尾阶段

整理当前有效源码与说明，移除替代模型和开发记录，核对全部依赖、前端及最终定理，生成当前完成/未完成清单并同步 hina、GitHub main 与本机源码镜像。是否通过由 validation.json 的实际结果决定。

## 下一扩展阶段

收尾检查和同步完成后，按 NEXT_PHASE.md 开始。第一批核对 constant-buffer 指针和 cvta.const 的真实限制，再继续公共内存/proxy 语义审核及论文必要形式补齐。完整模型与作者源码范围对应仍未完成，不以当前应用全部有证书代替。

每120分钟报告实际进度；所有 Lean 工作在 hina，合计最多20CPU/200GiB。只运行与改动相称的检查。

应用界面的 goal 状态与本文件分别管理；本文件是执行计划，不伪称已经修改了应用状态。

当前文件整理、验证及公开同步已闭环，正在执行语义对应扩展阶段。完整目标保持未完成，当前实际验证范围在 References/verification.json。
