# 公共模型与共享证明

| 路径或入口 | 职责 |
| --- | --- |
| [PTX/](PTX/README.md)、[PTX.lean](PTX.lean) | 公共 PTX 数学模型及其公开入口 |
| [Proof/](Proof/README.md)、[Proof.lean](Proof.lean) | 建立在模型之上的 Kernel 无关推导 |
| [Functions.lean](Functions.lean) | 复用的基础数学函数 |

允许方向是共享证明导入模型，Kernel 导入模型及所需引理；`Common/PTX` 不能导入 `Common/Proof`，两者均不能导入具体 Kernel。构造模型对象所需的底层证明可与定义同处，避免复制对象或制造循环。

固定矩阵尺寸、某个程序的 PC、特定线程布局、输入前提和输出规格均放在 `Kernels/<name>/`。本目录的引理可以有明确适用条件；条件不能偷偷加入原 Kernel Pre。

模型层及共享证明层的导航从真实文件生成，见 `scripts/generate_module_index.py`。完整当前依赖见[模块清单](../References/model-inventory.json)，支持范围和未完成语义见[状态](../Docs/STATUS.md)。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [PTX/README.md](PTX/README.md)、[PTX.lean](PTX.lean) | 模型目录的导读和 Lean 入口：程序如何运行、什么执行合法、最终如何观察。 |
| [Proof/README.md](Proof/README.md)、[Proof.lean](Proof.lean) | 共享引理的导读和常用汇总入口：在上述模型上完成推导。 |
| [Functions.lean](Functions.lean) | 两层复用的基础数学辅助函数。 |

先沿 PTX 目录理解模型，再从具体 Kernel 的证明反查 Proof 目录。
