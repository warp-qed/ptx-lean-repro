# 普通 acquire/release fence

普通 fence.acquire.scope 与 fence.release.scope 已进入同一源码解码器、统一准入和公共解释器。它们分别产生原有的 acquire/release fence 事件，保留限定的 cta、cluster、gpu 或 sys 作用域，不读取数据，也不消耗 Oracle 查询。运行中没有引入第二套同步或一致性定义。

## 版本与目标

固定 [PTX ISA9.4 §9.7.15.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-membar) 规定普通单方向 acquire/release 自 PTX8.6 引入，要求 sm_90 或以上。源码 module 检查同时验证这两个条件，因此 PTX8.5/sm_90 和 PTX9.4/sm_80 均拒绝。sm_90 基线目标即可，不要求 sm_90a。

普通默认/acq_rel/sc 仍沿用 PTX6.0/sm_70 门槛，cluster 限定符仍需 PTX7.8/sm_90。fence.proxy.tensormap::generic 的 release/acquire 保持自己的 PTX8.3/sm_90 条件，不因普通 fence 的条件被提高。sync_restrict、op_restrict、fabric、mbarrier_init 和 legacy membar 等未接入形式仍明确拒绝。

## 如何接到同步关系

[OrdinaryFenceEventRules](../Common/Proof/Execution/Memory/OrdinaryFenceEventRules.lean) 从任意成功的公共 evalOpcode 与实际事件上下文，定位追加的真实 fence 事件，再连接既有 ordinaryReleasePattern、ordinaryAcquirePattern 和 acquireReleaseSW。release fence 后必须有真实 strong write，acquire fence 前必须有真实 strong read；还需原 Observation 通信链以及原作用域/morally-strong 条件。

因此，两条 fence 单独出现不会产生跨线程 SW，也不会自动成为 SC fence。这里没有加入 NTA 或 Fence-SC 公理，没有修改22项公共约束，也没有改变 proxy 或异步完成协议。

## 模式和通信链的独立表达

固定 [PTX ISA9.4 §8.8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#release-and-acquire-patterns) 区分单条 release/acquire 内存操作、同一位置的后继/先行 strong 操作，以及 fence 与 strong 操作配对。下述比较核对当前已表示的普通内存/fence 三类模式；mbarrier 和异步模式继续使用各自原协议，不由这三个普通模板代替。

| 文件 | 作用 |
| --- | --- |
| [OrdinaryAcquireReleaseSpecification](../Common/Proof/Correspondence/OrdinaryAcquireReleaseSpecification.lean) | 按实际 memory?/event?、语义限定符、scope、选中读写分量、完整虚拟位置和 proxy 定义比较对象；不调用原 ordinaryReleasePattern/ordinaryAcquirePattern。 |
| [OrdinaryAcquireReleaseCorrespondence](../Common/Proof/Correspondence/OrdinaryAcquireReleaseCorrespondence.lean) | 双向核对三类模式；从真实 po 和合法 RMW 的分量关系，比较选中位置与原道德强条件。 |
| [OrdinaryAcquireReleaseContextRules](../Common/Proof/Correspondence/OrdinaryAcquireReleaseContextRules.lean) | 从单启动和真实顺序快照推出内存记录形状，复用独立 split-facet Observation 表达，接到同一统一见证和 base 闭包。 |
| [ordinary-acquire-release-check.json](../References/ordinary-acquire-release-check.json) | 记录当前源码闭包、定理、适用范围及未认证边界。 |

同一位置指完整虚拟访问区间相同，并显式保留 proxy 相同；不能用“共享一个物理字节”替代。`strong_of_po_iff_selected_location` 说明，已有真实 po 时，道德强的顺序部分已经满足，剩余条件恰是 proxy 与完整区间对应。对 RMW，另一分量的位置由合法内存记录推出，不作为额外输入假设。fence 类型和 scope 保留；red 的内部读取不属于可建立 acquire 模式的 strong read。

令 R/F 表示模式的首尾事件，W/Q 表示传递标志的写/读，核心比较为：

```text
ReleasePattern(R,W) ∧ FacetObservation(W,Q) ∧ AcquirePattern(Q,F)
  ∧ morallyStrong(R,F)
    ⇔ ordinary acquireReleaseSW(R,F)
    ⇒ 原统一见证的 base(R,F)
```

`FacetObservation` 来自已有的独立通信比较：路径交替使用真实 strong RF 和同一原子 RMW 的读到写分量边。普通 po、两个普通内存操作或任意寄存器依赖不能冒充中间 RMW。配对的 scope/道德强端点仍是模式的首事件 R 和尾事件 F，不改成中间的 W/Q。

`ExecutionContext.memory_wellFormed` 从实际执行事件推导比较所需的形状。stream 情况逐个还原真实快照的事件，不要求每个子启动另有 Consistent，不限制描述符只读，也不增加 Kernel Pre。`Consistent.ordinary_facet_sync_correspondence` 在单启动和顺序历史都保留同一个 rf/co/匹配见证及全部22项约束。

base 是原模型已有的可传递同步闭包。上述结果不把逐字节 cause 改成传递关系，也不由 base 单独推出任意 proxy/别名数据可见性；后者仍要求原 proxy-preserved 条件。mixed-size/taint 保护、异步协议和原 Kernel 规约保持。这项比较不认证完整 PTX/硬件行为包含关系或尚未表示的指令形式。

## 源码与检查边界

[实际 PTX](../Tests/Frontend/fixtures/OrdinaryDirectionalFence.ptx) 经既有固定 parser/exporter 生成 [AST](../Tests/Frontend/OrdinaryDirectionalFenceSource.lean)，并登记到源码重生成检查。[代表证明](../Tests/Frontend/OrdinaryDirectionalFence.lean) 检查完整 module 的准入、版本/目标拒绝边界、作用域/语义保持，以及任意 Oracle 下同一公共 run 的准确事件与退出。可执行 parser/Lean 边界套件也包含该原始源码。

这些检查认证所列形式及其与现有同步定义的接入；没有构造新 Kernel 或声称完成整套内存模型与硬件的对应。原10个 Kernel、实际 MoE 组合及 native 输入证书的当前重验结果以 [validation.json](../validation.json) 为准。
