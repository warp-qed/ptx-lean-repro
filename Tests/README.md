# 模型组件测试

通过 `scripts/check.sh` 在 hina 隔离环境中逐文件检查，并审计全部项目定理的公理依赖。

以下数量是组件测试中的 Lean 定理数量，不代表已验证 kernel 数量。当前完整 Consistent 的端到端 admission/non-vacuity 及 kernel 迁移仍未完成。

| 文件（MemoryModel/） | 定理数 | 检查范围 |
| --- | ---: | --- |
| [AsyncCopy.lean](MemoryModel/AsyncCopy.lean) | 10 | 事务计数、phase/wait、pending reservation、proxy/scope |
| [BulkCompletion.lean](MemoryModel/BulkCompletion.lean) | 31 | primary/conditional 完成历史、release、数据发布及 WGMMA 输入路径 |
| [Completion.lean](MemoryModel/Completion.lean) | 12 | 异步事件到 API observer 的因果关系及条件性读取结果 |
| [DirectionalProxy.lean](MemoryModel/DirectionalProxy.lean) | 26 | 方向、scope/range、CTA、标志通信及地址别名 fence 路径 |
| [MBarrierForms.lean](MemoryModel/MBarrierForms.lean) | 28 | 显式/内部 complete-tx、指令合法性、对象所有权与远端 token |
| [ProxyCTA.lean](MemoryModel/ProxyCTA.lean) | 5 | 跨 CTA 通信与 proxy fence 的 CTA 限制 |
| [ProxyFence.lean](MemoryModel/ProxyFence.lean) | 12 | fence 方向、地址空间、覆盖范围与指针 metadata |
| [RemoteBulkWgmma.lean](MemoryModel/RemoteBulkWgmma.lean) | 21 | 远端完成、控制历史、consumer proxy fence、scope 与输入字节 |
| [SharedLayout.lean](MemoryModel/SharedLayout.lean) | 11 | swizzle、descriptor 编码字段、单位与 canonical 布局 |
| [TensorMapCompletion.lean](MemoryModel/TensorMapCompletion.lean) | 10 | descriptor/data 完成域、bulk full/read wait 与存储复用 |
| [Tma2D.lean](MemoryModel/Tma2D.lean) | 9 | 二维 tile、OOB、descriptor/data identity |
| [Wgmma.lean](MemoryModel/Wgmma.lean) | 10 | fragment、descriptor/layout 与控制 metadata |
| [WgmmaData.lean](MemoryModel/WgmmaData.lean) | 8 | 寄存器 footprint、输入重建与矩阵算术 |
| [WgmmaOrdering.lean](MemoryModel/WgmmaOrdering.lean) | 12 | 异步 fence、wait rank 与 buffer 复用 |
| [WgmmaRegisters.lean](MemoryModel/WgmmaRegisters.lean) | 6 | accumulator/A 寄存器生命周期与同步 |

组件图与控制对象历史检查不能替代 source→step→完整 Consistent 的执行证明。Opaque tensor-map 的真实字节编码、非零 WGMMA base 地址解释及完整 ISA 对应仍需单独复核。

`Execution/GeneratedExit.lean`（41 个定理）从统一执行器构造任意 geometry/profile/initial 下的退出程序执行，并给出整套 CandidateConstraints 的共同见证。布局和观察域为空，尚未经过 PTX parser；这是框架可满足性检查，不是数据值、异步计算或 kernel 迁移的完成声明。

`Frontend/Lexical.lean`：32 个 rfl 定理检查 PTX 文字常量、寄存器编号/宽度和错误拒绝；尚不是完整指令解码或源码执行证明。


支持范围接入检查新增 [Fence 源码检查](Frontend/Fence.lean)、
[实际 Fence 控制检查](Execution/Fence.lean) 和原始 [PTX fixture](Frontend/fixtures/Fence.ptx)。
它们验证 scope、semantics、proxy 字节域、严格拒绝、统一准入和实际状态/事件生成；
不作为新增 Kernel 闭环或硬件语义认证。全部既有异步检查保留并在同一完整回归中重新通过。


[实际参数依赖诊断](Execution/ParameterBootstrap.lean) 与
[共同一致性证明](Execution/ParameterConsistency.lean) 使用真实 step/run、
实际 8/4 字节竞争和同一组全部 22 项约束。
它们不是论文应用 Pre 下的反例；不增加 Kernel 迁移计数或修改公共语义。
