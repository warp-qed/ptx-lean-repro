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

## 冷缓存证明检查的并行执行

`check_proofs.py` 默认同时运行最多10个依赖已通过的 Lean 模块，每个进程显式使用 `-j2`，每模块1800秒、32GiB虚拟内存上限。并发子进程通过 Linux `prlimit` 设置内存限制，不在 Python 多线程父进程中使用 preexec_fn。维护环境还由共享 `ptx-lean.slice` 限制合计20 CPU、200GiB；进程上限不代替总资源限制。

`--jobs 1` 到 `--jobs 10` 可降低并行度；它不改变证明或准入。完整检查仍使用空项目缓存，仅复用固定外部依赖。某模块失败后不会启动其依赖者；最终 Audit 必须等待所有项目导入通过。

检查前后核对 Lean 源码摘要，完整日志必须包含与当前源码匹配的模块数/摘要和最终审计标记。报告保留已有功能覆盖和未完成边界，不能仅凭退出码0报告冷检查成功。`tests/test_check_proofs.py` 检查依赖与并发/失败传播，`tests/test_generate_report.py` 检查证据缺失、源码变化和状态字段保留。

`check_proofs.py` 对失败的 Lean 子进程报告实际源码、编译器退出码或终止信号；1800秒超时保留已输出诊断并明确报错，成功模块打印 Checked。它不会自动重试、跳过失败或把负信号状态包装成无说明的退出码。scripts/tests 同时覆盖真实 SIGTERM/非零退出、超时诊断和 sorryAx 拒绝。
