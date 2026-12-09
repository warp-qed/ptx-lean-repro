# Store Buffering：完整统一模型的弱内存符合性测试

这个测试检查一个容易写错的边界：`SC-per-location` 约束同一位置上的顺序，不能被加强为所有位置上的全局顺序一致性。

初始状态为两个 32 位变量 `x=y=0`。同一 CTA 的两个线程执行：

| 线程 0 | 线程 1 |
| --- | --- |
| `st.relaxed.gpu.u32 x,1` | `st.relaxed.gpu.u32 y,1` |
| `r0=ld.relaxed.gpu.u32 y` | `r1=ld.relaxed.gpu.u32 x` |

两个变量位于同一全局分配的字节区间 `[0,4)`、`[4,8)`。没有线程间同步。测试中的普通数据读取使用公共 oracle；候选值必须通过完整一致性检查。


## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [kernel.ptx](kernel.ptx)、[Source.lean](Source.lean) | 实际双线程 PTX 及其完整源 AST。 |
| [Kernel.lean](Kernel.lean) | 测试启动、初值、实际线程执行以及两个旧值读取。 |
| [GraphProof.lean](GraphProof.lean) | 把实际线程事件连接为公共执行图。 |
| [MemoryProof.lean](MemoryProof.lean) | 建立该候选的字节内存关系与约束。 |
| [OrderingProof.lean](OrderingProof.lean) | 证明所需顺序关系，并核对跨位置全局 SC 的区别。 |
| [ConsistencyProof.lean](ConsistencyProof.lean) | 组合完整统一 Consistent 所需的组件和准入。 |
| [Proof.lean](Proof.lean) | 最终完整候选与公理依赖检查入口。 |

按下文“文件与证明过程”阅读；它是语义回归程序，不计作论文应用中的额外 Kernel。


## 文件与证明过程

1. [kernel.ptx](kernel.ptx) 是实际 PTX，包含线程编号、地址计算、写入、读取和退出，共 8 条指令。
2. [Source.lean](Source.lean) 保存固定 parser 导出的完整语法树，由源码审计检查与 PTX 字节内容对应。
3. [Kernel.lean](Kernel.lean) 定义 launch、内存布局和候选，证明解码得到相同程序；逐步证明公共解释器执行、真实事件、两个线程退出，以及寄存器读取结果均为 0。
4. [GraphProof.lean](GraphProof.lean) 连接真实执行、启动/结束边界和全部 8 个字节的 Observer。读取来源 `rf` 和逐字节 `co` 都在同一个图上构造。
5. [MemoryProof.lean](MemoryProof.lean) 证明访问、读取来源、值一致性、coherence、atomicity 和无混合大小竞态。Observer 的同步与访问大小条件复用公共 ScalarMemoryRegime 引理。
6. [OrderingProof.lean](OrderingProof.lean) 核对实际程序顺序和 API 完成顺序，给出完整集成基础因果关系的边界。没有从事件列表次序推断线程间顺序。
7. [ConsistencyProof.lean](ConsistencyProof.lean) 证明 SC-per-location 和剩余因果公理，组装全部 22 项 CandidateConstraints，并加入公共 KernelAdmitted，得到统一 Consistent。
8. [Proof.lean](Proof.lean) 证明完整源码模块、目标/声明/启动/ABI 检查得到同一个 launch，并将同一候选的 Consistent、Complete 和两次读取为 0 组合成源码入口定理。

核心结论：

```text
∃ launched,
  decodeSourceLaunch(source, ...) = ok launched ∧
  ∃ e : ObservedExecution launched,
    Consistent(e) ∧ Complete(e) ∧
    ∀ thread, finalState(e, thread).registers[3] = 0
```

`complete_consistent_store_buffering_allowed` 还显式给出同一图的 `noMixedSizeRace`，避免把全局适用条件为假当成内存公理成立的证据。Observer 的最终全局字节均反映写入后的 `x=y=1`，见 `final_output`；程序中途两次读到初始化并不意味着完成后仍观察到初始化。

在这个同一图上，`all_location_order_has_cycle` 证明：

```text
Wx →po Ry →fr Wy →po Rx →fr Wx
```

它与已经证明的 SC-per-location 同时成立，能够识别误加全局 SC 的模型。

## 证据范围

这是公共模型的独立符合性测试，不增加论文应用 Kernel 的计数。它证明模型允许这个规定结果，不证明实际 NVIDIA 硬件一定观测到该结果，也不单凭一个测试认证整个 PTX 模型可靠。所有公共解释器、因果与异步定义保持原有语义；无关协议的约束通过真实事件不存在相应构造的证明满足。

通用顺序边界引理位于 [PlainCausalityRules](../../../Common/Proof/Relations/PlainCausalityRules.lean)，只假设实际事件为 plain、无 release 和无 SC 边，不包含这个测试的线程编号、地址、输出或事件 ID。
