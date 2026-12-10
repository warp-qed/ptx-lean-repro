# 维护环境与发布

本页面向项目维护者。对外阅读、下载和引用统一使用 [warp-qed/ptx-lean-repro](https://github.com/warp-qed/ptx-lean-repro)；外部复核入口见 [REPRODUCTION](REPRODUCTION.md)。

## 现有验证环境

维护验证在 SSH 主机 `hina` 的项目隔离环境执行；当前工作目录为 `/home/zixiang/GPU_Kernel_形式化验证/PTXLean_复现`。维护者本机仅同步源码和文档，不部署 Lean。上述主机名和路径是维护配置，不是外部读者必须拥有的资源。

工具链、Python、依赖及私有检查记录分别位于 `.toolchain/`、`.venv/`、`.lake/`、`.isolation/`。不修改全局环境。所有并行计算共用 `ptx-lean.slice`，合计最多20 CPU、200 GiB，每模块1800秒。`bootstrap.sh` 和 `bootstrap_mathlib.sh` 带 hostname 检查；公开自助安装的可移植性限制必须在复现说明中保留。

`scripts/env.sh` 设置 LEAN_NUM_THREADS=8；lakefile.toml 的 weakLeanArgs 和 scripts/check_proofs.py 的显式编译调用使用 -j2。显式 -j2 优先于环境变量，这些 Lean 编译进程实际使用2个线程；该参数不是两个并发编译任务。已有维护调度器可在总资源上限内并行运行多个进程，正在运行的进程不受配置修改影响。

## 单向发布

个人开发源 `xzx157/ptx-lean-repro` 保持唯一开发源；组织公开仓库只接收 main。维护者在开发源提交并 `git push origin main`，由 [.github/workflows/publish.yml](../.github/workflows/publish.yml) 快进同步代码和完整可达历史。不要在公开镜像另开开发历史。

凭证和审批配置见 [ORG_MIRROR](../.github/ORG_MIRROR.md)。Token 只保存在 GitHub Actions Secret 中，不写入文档、代码或日志。核对 Actions 成功及两边 main SHA 相同后，才报告公开同步完成。

## 文档与证据维护

README 用途说明跟随实际文件和声明；Common 索引由生成器维护。只改文档时检查导航、链接、生成器和源码绑定，保留已完成 Lean 检查的真实时间与范围。文档或目录整理不能提高模型语义认证等级。完整要求、未完成义务和证据边界分别见 REQUIREMENTS、STATUS 和 ROADMAP。
