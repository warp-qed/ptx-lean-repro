# PTXLean 复现

独立复现《Formalizing PTX in Lean to Prove GPU Kernel Correctness》v1：将真实 PTX 连接到统一执行、事件和弱内存模型，再证明 Kernel 的功能正确性与非空洞性。完整论文/ISA 语义对应及作者源码身份仍未认证。

当前应用集合为 10 个独立 Kernel 和实际 MoE 三阶段组合。原 Pre 下的全称正确性、同一候选的逐 Pre 联合非空洞性及 Pre 可满足性分别有证书；是否适用于当前源码，以 [验证结果](validation.json) 的检查范围和 pending 标志为准。

## 从哪里开始

| 阅读目的 | 入口 |
| --- | --- |
| 看每个 Kernel 做什么、如何证明 | [Kernel 目录与一般结构](Kernels/README.md) |
| 找公共数学模型 | [Common/PTX 索引](Common/PTX/README.md)与[模型实现](Docs/MODEL_IMPLEMENTATION.md) |
| 找可复用的证明引理 | [Common/Proof 索引](Common/Proof/README.md) |
| 看当前架构与证明主线 | [架构](Docs/ARCHITECTURE.md)、[证明流程](Docs/PROOF_WORKFLOW.md) |
| 核对已完成、未完成与后续工作 | [状态](Docs/STATUS.md)、[路线图](Docs/ROADMAP.md) |
| 核对论文/ISA 与可信边界 | [论文对应](Docs/PAPER_MAPPING.md)、[ISA 对应](Docs/ISA_MAPPING.md)、[语义审核](Docs/SEMANTIC_AUDIT.md)、[限制](Docs/LIMITATIONS.md) |
| 执行检查或复核证据 | [复现方法](Docs/REPRODUCTION.md)、[来源与证据](References/README.md) |

## 当前目录

```text
Common/PTX/       公共模型：基础、语法、执行、局部语义、事件、内存、观察和组合
Common/Proof/     共享推导：执行、关系、数值、观察、见证和规范对应
Frontend/         固定 parser、源 AST 导出、解码和启动检查
Kernels/<name>/   各自的 PTX、Lean 模型、原始规约、全部专用证明与说明
Tests/            前端、执行、内存模型、准入和集成检查
Benchmarks/       指向真实 Kernel 的清单，不复制程序或伪造测量
Docs/             架构、覆盖、证明流程、限制与路线图
References/       固定来源、模块索引和绑定当前源码的证据
scripts/          隔离环境、统一检查和索引生成
.github/          个人 main 到组织公开镜像的工作流
```

公开入口为 `Common.PTX`、`Common.Proof`、`Frontend`、`Kernels`、`Tests`；`Audit.lean` 覆盖全部当前项目模块与定理。模型不反向导入共享证明层；具体 Kernel 的特化内容留在自己的目录。没有空的 Historical 或 Automation 目录。

## 检查与发布

Lean 仅在 SSH hina 项目隔离环境运行，本机只同步源码和文档。

```bash
bash scripts/check_all.sh --structure-only
bash scripts/check_all.sh --source-only
bash scripts/check_all.sh
```

三条命令分别用于结构、源码和完整检查，不能相互冒充。公开入口构建、测试入口和资源限制见 [复现方法](Docs/REPRODUCTION.md)。生成的模块索引由结构检查核对；Lean 检查通过不等于完整硬件行为包含关系已证明。

唯一开发源是[个人仓库](https://github.com/xzx157/ptx-lean-repro)。[组织仓库](https://github.com/warp-qed/ptx-lean-repro)仅展示 main 的公开镜像；所有可达历史都会公开。日常在个人仓库提交并 `git push origin main`，镜像自动更新，配置见[镜像说明](.github/ORG_MIRROR.md)。
