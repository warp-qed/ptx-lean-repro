# 文档导航

公开代码与证据入口为 [warp-qed/ptx-lean-repro](https://github.com/warp-qed/ptx-lean-repro)。本文档面向阅读论文模型、检查 Kernel 证明和复核已发布证据的读者。

建议先读 ARCHITECTURE 了解数据流，再选一个 Kernel README 看实际证明；核对结论时同时读 STATUS、LIMITATIONS 和 validation.json。维护服务器及发布凭证操作单独放在 MAINTAINER 中。

## 文件与目录导读

| 文件 | 说明 |
| --- | --- |
| [REQUIREMENTS.md](REQUIREMENTS.md) | 项目目标、结构原则、证明义务与最终验收标准。 |
| [ARCHITECTURE.md](ARCHITECTURE.md) | 层次、导入方向以及 PTX 到最终结论的验证流程。 |
| [MODEL_IMPLEMENTATION.md](MODEL_IMPLEMENTATION.md) | 当前公共模型类型、定义和源码入口。 |
| [PROOF_WORKFLOW.md](PROOF_WORKFLOW.md) | 从源对应、实际执行到全称正确性与非空洞性的证明步骤。 |
| [STATUS.md](STATUS.md) | 当前已完成、未完成及逐项验收结论。 |
| [ROADMAP.md](ROADMAP.md) | 后续必要机制的优先顺序和验收条件。 |
| [REPRODUCTION.md](REPRODUCTION.md) | 公开源码获取、现有证据复核、检查命令和可移植性限制。 |
| [MAINTAINER.md](MAINTAINER.md) | 现有维护环境、资源隔离及单向公开发布操作。 |
| [PAPER_MAPPING.md](PAPER_MAPPING.md) | 论文概念、机制和应用与当前实现的对应范围。 |
| [ISA_MAPPING.md](ISA_MAPPING.md) | 固定 PTX ISA 与当前语义之间的对应及差异。 |
| [ACCESS_GRANULARITY.md](ACCESS_GRANULARITY.md) | 弱访问合并为何影响全局 mixed-size 条件、已验证关系级边界及尚待审核的指令分解。 |
| [AMPERE_ALLOCATION_FRAME.md](AMPERE_ALLOCATION_FRAME.md) | Ampere任意兼容扩表中的实际循环/供数来源、原执行保持及未完成Observer/最终证书边界。 |
| [MATRIX_FRAGMENTS.md](MATRIX_FRAGMENTS.md) | ldmatrix元素到lane/half与实际行地址来源、MMA分段坐标到原乘加规则的对应。 |
| [SHUFFLE_SELECTION.md](SHUFFLE_SELECTION.md) | 四种shuffle模式的源lane/谓词、实际寄存器写入及统一见证中的值约束对应。 |
| [CTA_BARRIERS.md](CTA_BARRIERS.md) | CTA sync 的实际形式、计数就绪、源码目标条件及规范对应边界。 |
| [MEMORY_SOURCE_FORMS.md](MEMORY_SOURCE_FORMS.md) | 普通 ld/st 两种限定符顺序的完整解码对应、模块准入及拒绝边界。 |
| [MACHINE_MOVES.md](MACHINE_MOVES.md) | 位宽匹配的符号浮点字值复制、实际寄存器写入和源码执行边界。 |
| [VECTOR_ORDERING.md](VECTOR_ORDERING.md) | 普通向量的分量身份、任意排列、数据答案保持及实际事件 po 对应。 |
| [INSTRUCTION_COVERAGE.md](INSTRUCTION_COVERAGE.md) | 已表示指令形式、准入和仍需核对的范围。 |
| [SEMANTIC_AUDIT.md](SEMANTIC_AUDIT.md) | 语义审核结论和尚未建立的整体忠实性。 |
| [LIMITATIONS.md](LIMITATIONS.md) | 适用范围、抽象与未完成机制。 |
| [TRUSTED_COMPUTING_BASE.md](TRUSTED_COMPUTING_BASE.md) | Lean、外部工具、模型、编译器和硬件之间的信任边界。 |
| [ADDRESS_INDEXED_MEMORY.md](ADDRESS_INDEXED_MEMORY.md) | 逐字节 cause/race/taint 与整组内存表达的比较。 |
| [ALIAS_MEMORY_STRENGTH.md](ALIAS_MEMORY_STRENGTH.md) | 虚拟区间、物理映射与 alias-proxy 条件。 |
| [CAUSAL_COMMUNICATION.md](CAUSAL_COMMUNICATION.md) | 逐字节因果约束与通信分量的对应。 |
| [COMMUNICATION_CORRESPONDENCE.md](COMMUNICATION_CORRESPONDENCE.md) | 通信分类、RMW 内部 FR 和操作投影。 |
| [CONFLICT_CORRESPONDENCE.md](CONFLICT_CORRESPONDENCE.md) | 实际运行的访问映射与冲突表达之间的对应。 |
| [EVENT_ADDRESS_CONTEXTS.md](EVENT_ADDRESS_CONTEXTS.md) | 共同历史中每个事件所属启动的地址上下文。 |
| [INTEGER16.md](INTEGER16.md) | 16 位规范化、额外精度策略、操作对应与编译参考边界。 |
| [ISA_MEMORY_AXIOMS.md](ISA_MEMORY_AXIOMS.md) | 原子性和 SC-per-location 等内存条款比较。 |
| [MEMORY_STRENGTH_COHERENCE.md](MEMORY_STRENGTH_COHERENCE.md) | strong qualifier、scope 与 coherence 条件比较。 |
| [NATIVE_PARAMETERS.md](NATIVE_PARAMETERS.md) | 原生参数/设备 buffer 字节到启动输入的桥接及限制。 |
| [OBSERVER_DOMAIN.md](OBSERVER_DOMAIN.md) | 已分配 global 物理字节、唯一虚拟代表、实际 Observer 事件覆盖与输出 framing 的对应。 |
| [OBSERVATION_PATHS.md](OBSERVATION_PATHS.md) | Observation 中 strong RF 与 RMW 转接的路径表达。 |
| [OPERATION_CAUSALITY.md](OPERATION_CAUSALITY.md) | 字节因果与操作地址表达之间的对应。 |
| [ORDINARY_FENCES.md](ORDINARY_FENCES.md) | 普通 acquire/release fence 的源解码、执行及通信边界。 |
| [ORDINARY_PATTERNS.md](ORDINARY_PATTERNS.md) | 普通 release/acquire 序列的顺序、范围和别名条件。 |
| [PROTOCOL_CONTEXT.md](PROTOCOL_CONTEXT.md) | 共同历史图中按启动限定的集体协议视图。 |
| [PROXY_FENCE_CORRESPONDENCE.md](PROXY_FENCE_CORRESPONDENCE.md) | 方向性 proxy/tensormap fence 的 guard 和因果路径。 |
| [SEQUENTIAL_HISTORY.md](SEQUENTIAL_HISTORY.md) | 原始顺序启动历史、共享编号与公共图连接。 |
| [WGMMA_CANONICAL_LAYOUT.md](WGMMA_CANONICAL_LAYOUT.md) | WGMMA 坐标、字节单位、步长与当前地址函数的比较。 |
| [WGMMA_PATTERN_PHASE.md](WGMMA_PATTERN_PHASE.md) | WGMMA 描述符 base/offset 相位及图案周期的代数核对。 |
| [SEQUENTIAL_INITIALIZATION.md](SEQUENTIAL_INITIALIZATION.md) | 共同历史的分配生命周期、实际 W0、资源准入与 Observer 交接；固定布局 MoE 的共同见证已闭环，通用原生 allocator 来源仍待证明。 |

专题文件描述当前证明的量化范围和缺口；不能仅凭文件存在就视为完整规范已认证。

[TENSOR_MAP_ARGUMENTS.md](TENSOR_MAP_ARGUMENTS.md) 说明 CUDA tiled2D 的类型化参数、Driver 枚举和单位，以及 Hopper 原 Pre 到原描述符的证明；与 opaque 编码和驱动执行明确分开。

[NATIVE_ALLOCATIONS.md](NATIVE_ALLOCATIONS.md) 解释有限原生分配视图、范围/位宽/重叠检查、实际布局对应，以及 TwoThreadAdd 和 Elementwise 的原生入口连接与尚未认证的 allocator/relocation 边界。

[TENSOR_MAP_UPDATES.md](TENSOR_MAP_UPDATES.md)：global-address 描述符更新的实际执行、128B弱事件、源准入及宽度证明适用范围；完整可变TMA历史仍待完成。
