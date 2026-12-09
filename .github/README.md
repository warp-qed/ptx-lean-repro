# 仓库发布配置

## 文件与目录导读

| 文件或目录 | 用途 |
| --- | --- |
| [workflows/](workflows/) | GitHub Actions 工作流目录；当前包含单向公开同步工作流。 |
| [workflows/publish.yml](workflows/publish.yml) | 开发源 main 的 Push 或手动触发后，快进同步 main 及历史到本公开仓库；不反向同步。 |
| [ORG_MIRROR.md](ORG_MIRROR.md) | 维护者配置 Token、Secret、审批和排查同步失败的操作说明。 |

公开读者从[项目 README](../README.md)进入代码和证明即可；这里的发布凭证与工作流不属于 PTX 模型或 Lean 证明。
