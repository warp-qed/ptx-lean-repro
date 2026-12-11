# 获取源码与复核结果

公开仓库为 [warp-qed/ptx-lean-repro](https://github.com/warp-qed/ptx-lean-repro)。外部读者不需要访问维护服务器或开发源仓库。

## 只阅读源码和现有证据

```bash
git clone https://github.com/warp-qed/ptx-lean-repro.git
cd ptx-lean-repro
git rev-parse HEAD
```

记录所检查的 Commit，再读 [validation.json](../validation.json) 的范围和 pending 标志，以及对应 Kernel README 第 10 节。JSON 是已发布检查的记录；完整源码、编译通过、模型内正确性和硬件语义对应是不同结论。

## 检查环境与当前可移植性

Lean 版本由 [lean-toolchain](../lean-toolchain) 固定，依赖由 [lake-manifest.json](../lake-manifest.json)、[toolchain.lock.json](../toolchain.lock.json) 和 [sources.lock.json](../References/sources.lock.json) 固定。当前脚本面向 Linux，Lean 工具链放在 `.toolchain/`、Python 环境放在 `.venv/`，依赖和缓存分别在 `.lake/`、`.isolation/`。不需要运行 GPU 来检查这些 Lean 证明。

现有 bootstrap 脚本包含维护主机的 hostname 检查；仓库目前未提供在任意机器上一条命令安装的通用安装器。外部重建需依据固定版本配置自己的隔离 Linux 环境，并核对脚本所需路径和进程限制，不能把 clone 成功当成可直接执行全部检查。维护者现有部署见 [MAINTAINER](MAINTAINER.md)。

## 统一检查入口

环境准备好后，在仓库根目录执行：

```bash
bash scripts/check_all.sh --structure-only
bash scripts/check_all.sh --source-only
bash scripts/check_all.sh
```

| 命令 | 检查范围 |
| --- | --- |
| `--structure-only` | 当前目录、真实依赖、文档链接和生成索引；不执行 Lean。 |
| `--source-only` | 结构检查，加固定 parser 哈希、PTX/AST 和证书源码闭包检查；不执行 Lean。 |
| 无参数 | 源码工具、生成源码回归、构建、全部证明与全项目定理公理审计。 |

完整证明检查使用空项目缓存，仅复用固定外部库。针对性检查复用项目 artifact 时，必须有成功收据和完全相同的传递源码，并在验证范围中说明。失败保留日志，不能生成成功记录。`generate_report.py` 根据实际日志更新验证结果；缺少最终审计或出现不允许公理都会拒绝通过。

## 公开 Lean 入口与导航

```bash
bash scripts/run.sh lake build Common.PTX
bash scripts/run.sh lake build Common.Proof
bash scripts/run.sh lake build Tests
```

这些命令分别构建模型、常用共享引理或测试及其依赖；不能代替全项目 `Audit.lean`。`Kernels.lean` 汇总 Kernel 模型入口，也不等于全部最终证书。

```bash
bash scripts/run.sh python -I scripts/generate_module_index.py
```

这条命令生成模块清单及 Common 两层导读；结构检查用 `--check` 核对生成结果。Git 禁用自动行尾转换，固定 PTX/parser 及证据使用真实源码字节。检查命令的用途见 [scripts 导读](../scripts/README.md)。

冷缓存证明阶段默认10个进程、每进程 `-j2`，按已通过的依赖调度，需 Linux `prlimit`。可单独运行 `bash scripts/run.sh lake env python -I scripts/check_proofs.py --jobs 2` 降低并行度；该命令只检查证明闭包，不能代替完整统一入口的源码工具回归。完整日志中的冷编译模块数与源码摘要由报告生成器核对；退出码0而证据不匹配仍判失败。
