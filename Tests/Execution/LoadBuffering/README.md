# Load Buffering：论文省略 No-Thin-Air 的端到端边界

这个测试从实际 PTX 源码出发，检查论文 §3.3、§5.4 明确省略 NTA 后的候选范围。初始 x=y=0，同一 CTA 的两个线程执行：

| 线程0 | 线程1 |
| --- | --- |
| r0 = ld.relaxed.gpu.u32 y | r1 = ld.relaxed.gpu.u32 x |
| st.relaxed.gpu.u32 x,r0 | st.relaxed.gpu.u32 y,r1 |

写入值直接复制相应读取结果，没有把常数1写进程序。具体候选让两次读取都返回1，两个真实 store 分别给另一线程的 load 提供逐字节 rf 来源。最终同步 Observer 读取真实写入后的 x=y=1。

## 文件及阅读顺序

| 文件 | 作用 |
| --- | --- |
| [kernel.ptx](kernel.ptx)、[Source.lean](Source.lean) | 八条实际指令及固定 parser 导出的完整 AST。 |
| [Kernel.lean](Kernel.lean) | 启动、任意总初值中的本例全零实例、Oracle 候选及公共解释器的真实逐步执行。 |
| [GraphProof.lean](GraphProof.lean) | 两线程、API边界、全部8个已分配 global 字节的 Observer 域、实际事件清单与同一 rf/co/sc 见证。 |
| [OrderingProof.lean](OrderingProof.lean) | 从真实事件推出 po/API完成和原完整 base 的范围，不按合并列表给线程间添加顺序。 |
| [MemoryProof.lean](MemoryProof.lean) | 逐字节源和值、coherence/atomicity、原全局 noMixed 及程序读取未taint。 |
| [CausalityProof.lean](CausalityProof.lean) | 原实际 proxy/cause 的端点范围、两项 causality 和 SC-per-location，以及全部11项 EnabledMemoryLaws。 |
| [ConsistencyProof.lean](ConsistencyProof.lean) | 同一个候选的全部22项约束、统一 Consistent、Complete、读取1及 po∪rf 环。 |
| [Proof.lean](Proof.lean) | 完整模块、目标/声明/ABI/启动检查与最终源入口定理。 |

## 证明要检查的关键区别

这不是任选 Oracle 后只证明程序能跑：该候选还必须通过原统一 Consistent。`complete_consistent_load_buffering_allowed` 保留同一候选和原22项；`enabled_memory_laws` 直接证明全部11项内存法则；`no_mixed_size_race` 确认全局保护正常启用；`program_reads_untainted` 排除程序读取的 taint 例外。

在同一真实图上，`po_rf_has_cycle` 给出：

```text
Ry(1) →po Wx(1) →rf Rx(1) →po Wy(1) →rf Ry(1)
```

SC-per-location 仍然成立：每个位置上的 rf 指向真实同值写入，两个线程各自的 load/store 访问不同位置，不能把跨位置的 po∪rf 环误当成同一位置上的 SC 环。字节 cause 也没有被改为传递闭包。

## 结论范围

这是论文模型的 **Allowed/Boundary** 回归，不能据此宣称 NVIDIA 硬件会产生该值、完整 PTX 允许该候选，或一般语义包含关系已证明。省略 NTA 扩大模型候选范围是论文的明确选择；本测试没有实现 NTA，也没有放宽现有22项、公理保护、事件或异步协议。

它不计入10个应用 Kernel，不改变原 Kernel 的 PTX/Pre/Post。当前源码验证状态见 [validation.json](../../../validation.json)，源闭包记录见 [load-buffering-check.json](../../../References/load-buffering-check.json)。
