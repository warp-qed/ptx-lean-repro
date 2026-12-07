# PTXLean 复现

独立复现《Formalizing PTX in Lean to Prove GPU Kernel Correctness》v1。所有正式 Kernel 使用同一公共 PTX 执行、事件和内存模型；完整论文范围的语义对应仍未认证。

当前 10 个独立 Kernel 均已完成原 Pre 下的全称正确性、逐 Pre 联合非空洞性及 Pre 可满足性；实际 MoE 三阶段组合另有证明。它们覆盖论文所述 7 类应用的计算职责，另含 TwoThreadAdd。作者源码身份和完整验证范围不作相同声明。

- [已完成与未完成](Docs/STATUS.md)
- [整体架构](Docs/ARCHITECTURE.md)与[模型实现](Docs/MODEL_IMPLEMENTATION.md)
- [Kernel 目录及证明过程](Kernels/README.md)
- [论文对应](Docs/PAPER_MAPPING.md)、[ISA 对应](Docs/ISA_MAPPING.md)和[语义审核](Docs/SEMANTIC_AUDIT.md)
- [验证结果](validation.json)、[机器状态](model-status.json)和[固定来源/证据](References/README.md)
- [隔离复现](Docs/REPRODUCTION.md)、[限制](Docs/LIMITATIONS.md)与[信任边界](Docs/TRUSTED_COMPUTING_BASE.md)
- [下一阶段目标](Docs/NEXT_PHASE.md)

所有 Lean 检查仅在 SSH hina 的项目隔离环境运行，本机仅同步源码。入口参数从固定 host 字节直接读取；普通数据和集体结果仍由 Oracle 及公共一致性规则约束。

```bash
bash scripts/check_all.sh --structure-only
bash scripts/check_all.sh --source-only
bash scripts/check_all.sh
```

三条命令分别用于结构、源码和完整检查，不能相互冒充。验证结果明确记录检查时间、源码闭包及 artifact 复用范围；构建通过不等于完整 PTX/硬件语义可靠性。
