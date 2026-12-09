# 固定来源与当前证据

- [sources.lock.json](sources.lock.json)：论文、PTX ISA、Mathlib 和复用工具的固定版本及哈希。
- [模型清单](model-inventory.json)：当前模块、物理层、导入、运行时可达性与22项统一约束；结构可达性不等于语义认证。
- `*-direct-parameter-check.json`：10 个正式 Kernel 和实际 MoE 组合的最终定理、源码传递闭包和检查结果。
- [verification.json](verification.json)：当前收尾检查范围、结果与 artifact 来源策略。
- [requirements-audit.json](requirements-audit.json)：《终极要求》逐项验收结论。
- [Ampere 来源与规格](ampere-source-and-contract.json)：独立程序与论文已知范围的对应边界。

证据只绑定其列明的源码与检查范围。保留标准逻辑公理不代表已证明 parser、数学模型、编译器或硬件正确。公开树不存放开发阶段流水账或过期检查版本。


sources.lock.json 也固定只用于语义比较的独立参考实现。TensorLean/TensorLean 的元素级操作语义与本项目 Oracle/rf/co 的字节级公理模型有不同适用条件；当前未导入该实现。其数学布局与编码边界可作独立参考，不能作为本论文作者源码或完整 PTX9.4 对应证据。

模块清单和 Common 导航由 `scripts/generate_module_index.py` 从当前源码生成。结构生成不执行 Lean；验证证据另绑定完整传递源码闭包。模块移动后必须重验受影响闭包，不能只替换哈希后沿用通过结论。
