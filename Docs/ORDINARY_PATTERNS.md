# 普通 release/acquire 序列：地址、proxy 与作用域

固定依据是 [PTX ISA 9.4 §8.8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#release-acquire-patterns)、[§8.9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-synchronization)、[§8.7](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations) 和 [§8.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#proxies)。辅助参照是固定版本的 [NVlabs mixedproxy Alloy](https://github.com/NVlabs/mixedproxy/blob/0807da29ac98d86a44179a65d430b78532e662b5/alloy/ptx.als)。该旧版本不能替代现代 ISA 的全部规则。

## 从单线程序列到跨线程同步

需要分开检查两层条件。第一层是一个线程里的 release/acquire 序列；第二层是该序列与另一线程的序列是否实际同步。

| 表示的普通序列 | 必要条件 |
| --- | --- |
| release 写入本身 | 真实强写入，且具有 release/acq_rel 语义 |
| release 写入 X，随后强写入 Y | 两者有程序顺序；Y 是强写入；两者使用相同 proxy 和完整虚拟区间 |
| 普通 release fence，随后强写入 Y | fence 具有 release 效果，与 Y 有程序顺序；Y 是强写入；fence 不访问数据位置，不要求另一数据地址与 Y 相同 |
| acquire 读取本身 | 真实强读取，且具有 acquire/acq_rel 语义 |
| 强读取 X，随后 acquire 读取 Y | 两者有程序顺序；X 是强读取；两者使用相同 proxy 和完整虚拟区间 |
| 强读取 X，随后普通 acquire fence | X 是强读取，与 fence 有程序顺序；fence 具有 acquire 效果 |

这里的“完整虚拟区间”保留 state space、起始虚拟地址与访问宽度；在已核对的布局前提下，它对应物理位置加地址 alias-proxy 条件，见 [ALIAS_MEMORY_STRENGTH](ALIAS_MEMORY_STRENGTH.md)。

[OrderedMemoryPatternRules](../Common/Proof/Execution/State/OrderedMemoryPatternRules.lean) 的 ordered_memory_strength_iff 从真实 g.po 推导：同线程内的 memory moral-strength 等价于 proxy 相同及全部读写分量的完整区间相同。它不再需要双方作用域相互包含的额外前提。ordinary_release_continuation_iff 和 ordinary_acquire_continuation_iff 将这一结论接回当前普通序列；它们量化任意图、事件和访问，没有增加 Kernel Pre，也不需要 Consistent 或 Complete 假设。

这不意味着跨线程作用域检查可以省略。§8.9.4 要求：

```text
release 序列中的写入 W
       ── Observation ──▶ acquire 序列中的读取 R

并且：release 首操作和 acquire 末操作 morally strong。
```

当前 acquireReleaseSW 同时保留 Observation 和首末锚点 strong。前者约束实际通信，后者约束跨线程双方作用域及方法/区间。仅有程序顺序、相同数值或一个足够大的单边作用域，都不能代替这些条件。

## 地址别名为什么不能直接放宽

§8.8 使用物理 location M 描述序列，但 §8.6 还要求把不同虚拟地址别名当作不同 proxy。固定 Alloy 也明确采用 po_loc = same_alias[^po]，其 release/acquire sequence 使用这一关系，而非仅使用 same_location。

因此，在没有相应 alias/proxy 同步的当前普通分支中，不能将“同一个物理位置”直接代替“相同虚拟区间与 proxy”。本次核对保留原条件；没有放宽模型。

[OrderedMemoryPatterns](../Tests/MemoryModel/OrderedMemoryPatterns.lean) 直接检查当前关系的边界：

- 两个虚拟起始地址 0 和 64 被显式映射到相同物理位置，普通 memory-anchor 序列仍要求别名身份相同。
- 在程序顺序下，release/acquire 序列恰好保留相同 alias 和 proxy；内部两条指令的 scope 可以不同。
- 普通 release fence 可以接续另一地址的强写入。
- 不同 CTA 的同步必须检查两端 scope；仅将其中一端改为 gpu 仍不足。
- red 的内部读取之后加 acquire fence，不形成 acquire pattern，符合 §8.8 的明确排除。

这些是关系级回归，不是新 Kernel、实际硬件实验或完整候选存在性证明。已有真实公共 fence 执行来源见 [ORDINARY_FENCES](ORDINARY_FENCES.md)。

## 异步与证明边界

当前异步 release 分支要求实际 issue/effect 身份、强写入，以及普通 release fence 发生在 issue 之前；异步 acquire 分支要求实际强读取、对应完成已被观察，之后才有普通 acquire fence。完成观察与 acquire 效果保持分离；mbarrier 的对象生命周期、已完成 phase 和双方作用域仍由原协议检查。本次没有改变这些定义，也没有新增异步程序、Observer 输出证明或存在性见证。

本页的正式对应限于普通 memory-anchor continuation 及其关系边界。Observation 的独立完整规范对应、mbarrier/异步完成协议整体对应、其他访问分解及完整跨 proxy 语义仍未认证；仅靠本次核对不能宣称 §8.8/§8.9.4 或完整论文模型已经复现完成。未表示的异步 release 指令形式仍须由原准入明确拒绝。
