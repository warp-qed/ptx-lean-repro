# 验证对象清单

[manifest.json](manifest.json)直接引用当前 Kernels 源程序、模型、最终定理与证书，不复制程序。它描述当前可核查验证对象，不声称获得作者原始源码或测量过证明自动化性能。

实际 MoEPipeline 单独记录，不计为第 11 个 Kernel。证明时间、token 消耗、修复次数、人工干预量与跨 Kernel 泛化指标尚未建立实测数据集，属于后续研究。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [manifest.json](manifest.json) | 当前验证对象目录：各 Kernel 的 PTX、Lean 入口、最终结论和证据路径；不是性能测量表。 |

从清单选择对象，再到对应 Kernel README 看规格和证明；证明自动化成本目前没有实测基准。
