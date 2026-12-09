# 普通 acquire/release fence

普通 fence.acquire.scope 与 fence.release.scope 已进入同一源码解码器、统一准入和公共解释器。它们分别产生原有的 acquire/release fence 事件，保留限定的 cta、cluster、gpu 或 sys 作用域，不读取数据，也不消耗 Oracle 查询。运行中没有引入第二套同步或一致性定义。

## 版本与目标

固定 [PTX ISA9.4 §9.7.15.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-membar) 规定普通单方向 acquire/release 自 PTX8.6 引入，要求 sm_90 或以上。源码 module 检查同时验证这两个条件，因此 PTX8.5/sm_90 和 PTX9.4/sm_80 均拒绝。sm_90 基线目标即可，不要求 sm_90a。

普通默认/acq_rel/sc 仍沿用 PTX6.0/sm_70 门槛，cluster 限定符仍需 PTX7.8/sm_90。fence.proxy.tensormap::generic 的 release/acquire 保持自己的 PTX8.3/sm_90 条件，不因普通 fence 的条件被提高。sync_restrict、op_restrict、fabric、mbarrier_init 和 legacy membar 等未接入形式仍明确拒绝。

## 如何接到同步关系

[OrdinaryFenceEventRules](../Common/Proof/Execution/Memory/OrdinaryFenceEventRules.lean) 从任意成功的公共 evalOpcode 与实际事件上下文，定位追加的真实 fence 事件，再连接既有 ordinaryReleasePattern、ordinaryAcquirePattern 和 acquireReleaseSW。release fence 后必须有真实 strong write，acquire fence 前必须有真实 strong read；还需原 Observation 通信链以及原作用域/morally-strong 条件。

因此，两条 fence 单独出现不会产生跨线程 SW，也不会自动成为 SC fence。这里没有加入 NTA 或 Fence-SC 公理，没有修改22项公共约束，也没有改变 proxy 或异步完成协议。

## 源码与检查边界

[实际 PTX](../Tests/Frontend/fixtures/OrdinaryDirectionalFence.ptx) 经既有固定 parser/exporter 生成 [AST](../Tests/Frontend/OrdinaryDirectionalFenceSource.lean)，并登记到源码重生成检查。[代表证明](../Tests/Frontend/OrdinaryDirectionalFence.lean) 检查完整 module 的准入、版本/目标拒绝边界、作用域/语义保持，以及任意 Oracle 下同一公共 run 的准确事件与退出。可执行 parser/Lean 边界套件也包含该原始源码。

这些检查认证所列形式及其与现有同步定义的接入；没有构造新 Kernel 或声称完成整套内存模型与硬件的对应。原10个 Kernel、实际 MoE 组合及 native 输入证书的当前重验结果以 [validation.json](../validation.json) 为准。
