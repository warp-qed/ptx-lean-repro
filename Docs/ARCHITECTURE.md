# 架构与文件组织

## 数据与证明主线

```mermaid
flowchart LR
  S["kernel.ptx"] --> F["Frontend：源 AST 与解码"]
  F --> K["Kernel.lean：程序、启动、Pre/Post"]
  K --> M["Common/PTX：step、事件、Consistent"]
  M --> P["本 Kernel Proof + Common/Proof"]
  P --> L["Lean：全称正确性、非空洞性、Pre 可满足性"]
```

箭头表示验证工作流，实际模块导入以[当前清单](../References/model-inventory.json)为准。前端源声明与统一准入之间复用必要元数据，不重新实现执行器。

## 物理分层

| 位置 | 实际职责 |
| --- | --- |
| Common/PTX/Base、Base/Layouts | 字节、数值、地址、作用域、入口图像与矩阵布局 |
| Common/PTX/Syntax | 指令表示、机制参数类型和支持范围检查 |
| Common/PTX/Execution | 启动、状态、寄存器访问、统一 step 和有限运行 |
| Common/PTX/Semantics | 标量、访存、转换与 GPU 指令的局部求值 |
| Common/PTX/Events | 实际事件与执行图 |
| Common/PTX/MemoryModel | 字节图、关系、公理、协议及最终一致性 |
| Common/PTX/Observation | 完成同步、Observer 和最终内存 |
| Common/PTX/Composition | 实际阶段组合、原始历史与按启动的协议上下文 |
| Common/Proof | 执行/数值/关系/观察/见证引理与独立规范表达比较 |
| Kernels/<name> | 单个 Kernel 的全部特化实现和证明 |
| Tests | 独立前端、局部执行、内存模型与集成测试 |

[模型索引](../Common/PTX/README.md)和[共享证明索引](../Common/Proof/README.md)列出真实模块，不创建不存在机制的空目录。一个文件可同时包含紧密相关的类型、定义和构造安全引理；例如某些操作类型随对应求值器定义，不能从文件夹名推断它们完全独立。最终约束不能通过移动目录而被删除或替换。

## 导入约束

- `Common/PTX` 不导入 `Common/Proof`、自动化或具体 Kernel。
- `Common/Proof` 可以导入模型及其他共享引理，不导入具体 Kernel。
- Kernel 可导入模型和所需共享引理；自己的程序、布局、规约和专用证明始终放在自己的目录。
- MoEPipeline 通过三个实际 Kernel 的公开契约组合。MoE 族的 `ArenaObservationProof` 属于该组合，三个阶段允许显式复用；这条族专用边界不进入 Common。
- 不允许循环 import。所有项目模块必须被 `Audit.lean` 覆盖。

`Common.PTX` 导出模型入口；`Common.Proof` 导出原公共证明入口所需的共享推导，其他引理按实际依赖显式导入。`Tests.lean` 汇总当前测试，便于独立构建；并不把测试当成 Kernel 证书。

## 入口的检查范围

| 入口 | 构建内容 |
| --- | --- |
| Common.PTX | 公共模型入口及其实际依赖 |
| Common.Proof | 常用共享证明入口及其依赖；其他引理按需显式导入 |
| Frontend | 源 AST、解码和启动工具入口 |
| Kernels | 10 个 Kernel 的模型入口，不等于所有最终证明已检查 |
| Tests | 全部当前 Lean 测试模块 |
| Audit | 全部当前项目模块和定理公理审计 |

只有相应真实检查结果才能支持其范围的通过声明；根模型入口构建不能代替全部 Kernel 证书。

## 源码、证据和私有运行目录

公开树只含当前源码、说明、固定来源和必要证据。环境位于 `.toolchain/`、`.venv/`、`.lake/`，阶段快照、缓存和日志位于 `.isolation/`，均不发布。没有旧路径的兼容转发模块，也不增加新的历史模型。Git 历史保留。

结构检查核对导入边界、索引、文档链接和 Kernel 归属；源码检查另核对 parser、PTX/AST 和证书绑定。这些检查不代替 Lean，更不代替完整论文/ISA 语义审核。
