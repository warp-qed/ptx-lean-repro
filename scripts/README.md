# 检查与索引工具

| 文件 | 职责 |
| --- | --- |
| check_all.sh | 统一入口：结构、源码或完整检查 |
| env.sh、run.sh | 只使用项目隔离的工具链和 Python |
| check_repository.py | 实际导入图、分层、Kernel 文件归属、文档与清单检查 |
| generate_module_index.py | 生成/核对当前模块依赖、源码哈希和模型/引理导航 |
| check_proofs.py | 检查证明依赖闭包并执行全项目定理公理审计 |
| axiom_audit_suffix.lean | 在 Lean 环境中收集真实定理公理依赖 |
| generate_report.py | 根据实际检查日志生成验证结果，拒绝缺少完成证据的成功声明 |
| tests/ | 检查器的依赖顺序、缺失源码、循环和缓存回退回归 |

源程序与 AST 的检查还使用 [Frontend/audit_sources.py](../Frontend/audit_sources.py)及各 Kernel 自己的适配器。工具存在不等于执行成功，实际范围见 [validation.json](../validation.json)。
