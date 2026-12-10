# 检查与索引工具

| 文件 | 职责 |
| --- | --- |
| check_all.sh | 统一入口：结构、源码或完整检查 |
| env.sh、run.sh | 只使用项目隔离的工具链和 Python |
| check_repository.py | 实际导入图、分层、Kernel 文件归属、文档与清单检查 |
| generate_module_index.py | 生成/核对当前模块依赖、源码哈希和模型/引理导航 |
| inventory_instruction_uses.py | 从固定 parser 提取登记 Kernel 的指令使用并核对导出 AST；--check 检查来源索引是否与源码一致 |
| check_proofs.py | 检查证明依赖闭包并执行全项目定理公理审计 |
| axiom_audit_suffix.lean | 在 Lean 环境中收集真实定理公理依赖 |
| generate_report.py | 根据实际检查日志生成验证结果，拒绝缺少完成证据的成功声明 |
| tests/ | 检查器的依赖顺序、缺失源码、循环和缓存回退回归 |

源程序与 AST 的检查还使用 [Frontend/audit_sources.py](../Frontend/audit_sources.py)及各 Kernel 自己的适配器。工具存在不等于执行成功，实际范围见 [validation.json](../validation.json)。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [check_all.sh](check_all.sh) | 结构/源码/完整检查的统一入口。 |
| [check.sh](check.sh) | 完整检查编排、日志收集与验证结果生成。 |
| [check_repository.py](check_repository.py) | 核对目录、真实导入图、文档链接和 Kernel 归属。 |
| [check_proofs.py](check_proofs.py)、[axiom_audit_suffix.lean](axiom_audit_suffix.lean) | Lean 模块检查与全部项目定理的公理依赖审计。 |
| [generate_module_index.py](generate_module_index.py) | 从真实源码生成 Common 导读、声明示例和模块清单。 |
| [inventory_instruction_uses.py](inventory_instruction_uses.py) | 生成/核对实际 opcode、操作数形状、源码序号和来源哈希；输出在 References/instruction-uses.json，不据此推断论文或 ISA 形式覆盖率。 |
| [generate_report.py](generate_report.py) | 由实际日志生成结果，拒绝缺少完成证据的成功声明。 |
| [run.sh](run.sh)、[env.sh](env.sh) | 在子进程设置项目隔离工具链、Python、缓存和临时目录。 |
| [bootstrap.sh](bootstrap.sh)、[bootstrap_mathlib.sh](bootstrap_mathlib.sh) | 现有维护环境的工具链与依赖安装辅助；带维护主机限制，不是通用安装器。 |
| [fetch_mathlib_cache.py](fetch_mathlib_cache.py) | 取得固定依赖所需的 Mathlib 缓存；不把缓存下载当作证明通过。 |
| [tests/](tests/) | 检查器与缓存准入的 Python 回归测试。 |

外部复现先看 [REPRODUCTION](../Docs/REPRODUCTION.md)；维护环境的部署约束见 [MAINTAINER](../Docs/MAINTAINER.md)。通常只需选择 check_all.sh 的检查范围。
