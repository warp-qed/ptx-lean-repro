# Fence 接入：论文所需的公共同步机制

本轮只连接已有求值器和顺序定义，完整隔离回归已于 2026-12-03T06:22:09.071031+00:00 通过。没有修改内存公理、cause、WGMMA 的保护条件或任意异步完成语义。

## 本轮支持与拒绝

源码、统一准入、实际事件生成和事件前缀保持共同支持：

- `fence.acq_rel.scope`、`fence.sc.scope`；scope 保留 cta/cluster/gpu/sys。
- `fence.scope` 按 ISA 的默认 acq_rel 解释。
- `fence.proxy.alias`。
- 双向 `fence.proxy.async`，保留 all/global/shared::cta/shared::cluster 的覆盖范围。

单向普通 fence、同步/操作限制、tensormap 单向准入、fabric 和旧式 membar 仍明确拒绝。旧式 membar 的同义关系依赖目标架构，未以无条件映射掩盖此项。整个工程的 target/ABI 校验仍未完成。

## 与统一 Consistent 的关系

`Consistent = KernelAdmitted ∧ ComponentConsistent` 未变；同一图、同一见证的 22 项 CandidateConstraints 均保留。新准入不等于令某条约束为 True。

普通 fence 原有 SCStructure 和 acquire/release pattern 参与顺序。按论文仍省略 Fence-SC 公理。双向 proxy fence 的实际 issuer、方向、字节域和位于 base-causality 路径的位置由原规则处理；alias fence 使用原 generic-leg 别名路径。fence 自身没有内存 payload，也不读取 oracle 或代替跨线程 barrier。

Hopper WGMMA 在 generic shared-memory 写入后需要 async proxy 的可见性，因此这一接入是剩余论文应用的必要机制，不新增 TMA/异步复制项目、Observer 证明或存在性见证。

## 验证及剩余限制

已做隔离的源码译码、严格拒绝、统一准入、实际求值/状态与事件前缀保持检查。Python/Lean 源码边界增加一份原始 PTX fixture，检查所有 scope、semantics 和 proxy 域均保留；全部既有异步检查继续保留。

完整隔离回归已于 2026-12-03T06:22:09.071031+00:00 通过。5 个既有迁移闭环已在同一新树上重新检查通过；未将此能力接入计为新 Kernel 迁移。完整模型及 ISA 语义对应仍未认证。启动参数与混合尺寸竞争的证明依赖也没有被这次改动消除。

依据：[论文 §3.3/§3.5](https://arxiv.org/html/2611.04447v1#S3.SS5)、[PTX ISA 9.4 §9.7.15.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-membar)、
[WGMMA async proxy §9.7.17.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-multiply-accumulate-instructions-async-proxy)。
