# 文档导航

| 主题 | 当前入口 |
| --- | --- |
| 完整要求与当前差距 | [REQUIREMENTS](REQUIREMENTS.md)、[STATUS](STATUS.md)、[ROADMAP](ROADMAP.md) |
| 架构与模型定位 | [ARCHITECTURE](ARCHITECTURE.md)、[MODEL_IMPLEMENTATION](MODEL_IMPLEMENTATION.md)、[公共模型](../Common/PTX/README.md)、[共享引理](../Common/Proof/README.md) |
| 应用与证明 | [Kernel 目录](../Kernels/README.md)、[PROOF_WORKFLOW](PROOF_WORKFLOW.md) |
| 来源和规范审核 | [PAPER_MAPPING](PAPER_MAPPING.md)、[ISA_MAPPING](ISA_MAPPING.md)、[INSTRUCTION_COVERAGE](INSTRUCTION_COVERAGE.md)、[SEMANTIC_AUDIT](SEMANTIC_AUDIT.md) |
| 信任、限制、复现 | [TRUSTED_COMPUTING_BASE](TRUSTED_COMPUTING_BASE.md)、[LIMITATIONS](LIMITATIONS.md)、[REPRODUCTION](REPRODUCTION.md)、[证据说明](../References/README.md) |

## 专题

- 字节内存与因果：[地址索引模型](ADDRESS_INDEXED_MEMORY.md)、[操作因果](OPERATION_CAUSALITY.md)、[冲突对应](CONFLICT_CORRESPONDENCE.md)、[内存公理](ISA_MEMORY_AXIOMS.md)、[强度与 coherence](MEMORY_STRENGTH_COHERENCE.md)、[别名](ALIAS_MEMORY_STRENGTH.md)。
- 通信与同步：[通信分类](COMMUNICATION_CORRESPONDENCE.md)、[逐字节因果通信](CAUSAL_COMMUNICATION.md)、[Observation 路径](OBSERVATION_PATHS.md)、[普通 fence](ORDINARY_FENCES.md)、[release/acquire 序列](ORDINARY_PATTERNS.md)、[proxy fence](PROXY_FENCE_CORRESPONDENCE.md)。
- 数值、布局与入口：[16位策略](INTEGER16.md)、[WGMMA 相位](WGMMA_PATTERN_PHASE.md)、[坐标与单位](WGMMA_CANONICAL_LAYOUT.md)、[原生参数](NATIVE_PARAMETERS.md)。
- 多启动：[实际顺序历史](SEQUENTIAL_HISTORY.md)、[协议上下文](PROTOCOL_CONTEXT.md)、[事件地址上下文](EVENT_ADDRESS_CONTEXTS.md)。

所有专题描述当前定义及证据范围。目录归属、可编译、模型内定理和完整规范忠实性是不同结论；pending 或未执行不能当作通过。
