# 模型组件语义测试

AsyncCopy 检查事务完成、mbarrier phase/wait、pending reservation 和 proxy/scope 保留。通过 scripts/check.sh 在 hina 隔离环境中运行，每个 Lean 测试源文件及其全部项目 theorem 依赖都单独检查。

当前没有统一 Consistent 的端到端 litmus 通过声明；组件测试不能替代语义对应审核。

SharedLayout 逐字节检查 PTX swizzle 表、descriptor 字段/单位与官方 canonical layout 示例；任意 swizzled descriptor 地址解释和完整 TMA/WGMMA 验证仍未完成。

Tma2D 检查二维 tile 地址、遍历、OOB 与 descriptor/data 完成域；opaque descriptor 的真实 CUDA byte 编码对应仍为外部待审核项。

Wgmma 检查 ISA register fragments、raw-pointer/swizzle 单位及控制 metadata；非零 base 地址解释仍待语义审核，未声明完整 WGMMA 结果约束。

WgmmaData 检查 scale-d 的寄存器 footprint、异步/普通 register 角色以及实际输入重建后的矩阵算术，不将这些组件测试计为已证明的 WGMMA kernel。

- `MemoryModel/ProxyFence.lean`: 12 component tests for bidirectional direction, state-space/CTA/cluster coverage, exact 128-byte range and runtime pointer register metadata.
- `MemoryModel/WgmmaRegisters.lean`: 6 component tests for same-shape accumulator default order, A-fragment alias exclusion and the protected register sets. These do not constitute end-to-end synchronized WGMMA execution tests.

- `MemoryModel/BulkCompletion.lean`: 19 event/history component proofs, including a fully validated control history with arrive before issue, own release-completion publication, integration into copy causality, and failed/relaxed wait rejection. Full Consistent and source-to-step correspondence remain pending.

- `MemoryModel/WgmmaOrdering.lean`: 12 actual event-path/group-rank proofs for async versus register fences, wait_group 0/1 and generic buffer reuse. These are not full-Consistent WGMMA kernel proofs.
- `MemoryModel/BulkCompletion.lean` now has 22 proofs: the additional three connect a completed 16-byte transfer to a two-byte WGMMA input through actual issue identities and phase observation.

- `MemoryModel/Completion.lean`: 12 component proofs connecting an async write outside issuer po to an API-synchronized aliased observer, including a value consequence of the common memory laws. Full-Consistent admission/non-vacuity remains pending.

- `MemoryModel/TensorMapCompletion.lean`: 10 typed descriptor/data identity and group-completion proofs, including descriptor storage reuse, full/.read waits, and rejection of data completion through the wrong mechanism. Not a full Tma2D execution witness.

- `MemoryModel/ProxyCTA.lean`: 5 event-path proofs showing that inter-CTA release/acquire BC plus byte coverage does not let a producer's bidirectional fence refresh a consumer's non-generic proxy. Not a full bulk-copy kernel witness.

- `MemoryModel/DirectionalProxy.lean`: 16 scoped/ranged directional publication component proofs, including positive generic-flag communication and missing fence, scope, range, CTA and proxy rejection cases. Not a complete descriptor-editing kernel witness.

- DirectionalProxy now contains 26 component proofs, including 10 aliased descriptor, alias-placement and integrated-cause checks. No full-Consistent kernel witness is claimed.

- `MemoryModel/MBarrierForms.lean`: 28 explicit/internal completion distinctions, instruction qualifier, shared-object ownership and remote-token checks.
