# Ampere：兼容分配扩展中的实际执行保持

AmpereTiledMatmul 的 A/B/C、参数和逐 CTA shared 分配可以附加其他合法兼容视图。当前已证明实际输入初始化保持，并将任意满足原 Pre、公共约束和 Complete 的扩大分配候选，连接到原始分配环境中的同一程序执行。完整扩展 Observer 域下的全称 Post 和逐 Pre 联合非空洞性仍待接通。

## 为什么不能直接对任意 Oracle 比较运行

`NativeMemoryExtends before after` 保持地址解释、固定入口参数及所有原来已分配字节的物理映射。因此，原来成功的访存仍然成功。但是，附加视图也可能覆盖原来的空洞。

`ldmatrix` 的 Oracle 提供伙伴行地址；这些答案必须由同一候选中的 `LdMatrixProtocol` 约束到真实供数线程。单独运行解释器时，新增分配可能让错误的地址答案通过访问检查。以下无条件推论不成立：

```text
NativeMemoryExtends before after
  ⇒ 对任意 Oracle、任意步数，run(before) = run(after)
```

实际证明保留公共模型中的 Oracle 和集体协议，先恢复真实来源，再证明需要的访问确实落在原始分配内。没有添加 expectedOracle、noMixed、未 taint 或预期矩阵输出作为 Pre。

## 从实际运行到实际供数地址

1. `ld.param` 直接读取同一份不可变启动映像。原坐标、分支和 shared 地址初始化建立循环入口的 `LoopRegisters`；不需要假设原始环境中的执行已经完成。
2. 每轮实际 `cp.async`、提交、等待、barrier、`ldmatrix`、MMA 和循环尾部保留源指针、计数器及行地址寄存器。累加器使用实际 MMA 返回的实数值，此时不声称该值已经等于数学矩阵积。
3. 对任意有限 K 循环归纳，并覆盖 inactive 退出、K=0、最终 guard、输出计算、四次 store 和退出。因此，完整图中的每个 `ldmatrix` 记录都来自实际 PC82/83 和真实 lane 的行地址。
4. 对同一个 `CandidateConstraints e w`，公共 `LdMatrixProtocol` 选出同 CTA、同 warp、ISA 指定 lane 的真实供数事件。x2 的供应 lane 小于16；选中列小于8。结合原 warps 上限，每个实际半精度元素的两个字节都属于原始 shared 分配。
5. 使用原访存构造器恢复同一数据记录在原始环境中的成功求值。读取顺序、payload、query、寄存器/backing、异步事件和完整下一状态保持。

普通 copy 的实际 payload 同样保持。其源/目的分配和对齐只复用原 Pre 的地址算术，不把 payload 换成预期输入。当前 Ampere 源指令保留自身 sm_80+ 地址义务；通用 `ldmatrix` 扩展规则仍保留 sm_75 全 lane 检查。

## 目前成立的端到端运行结论

令 `e` 为扩大环境中的实际候选，`w` 为该候选的同一个公共约束见证。对原 Pre 中的每组合法输入：

```text
Pre(p, I, A, B)
∧ NativeMemoryExtends (memory p) larger
∧ CandidateConstraints e w
∧ Complete(e)
⇒ 对每个 thread、每个 index：
     run(original, e.oracle(thread), index)
       = run(larger, e.oracle(thread), index)
```

这是 [completed_consistent_run_eq](../Kernels/AmpereTiledMatmul/NativeCompletedRunFrameProof.lean) 的量化范围。它以实际候选的协议证据为前提，并不声称所有任意 Oracle 运行均相同。

[NativeCandidateFrameProof](../Kernels/AmpereTiledMatmul/NativeCandidateFrameProof.lean) 进一步保留同一 Oracle、同一逐线程步数处的完整状态、Complete 和拼接后的全部程序事件。原始环境的完成性由实际执行及原 Pre 推导，未循环假设原始环境已经正确或完整。

## 文件与依赖

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeAllocationFrameProof](../Kernels/AmpereTiledMatmul/NativeAllocationFrameProof.lean) | 附加合法兼容分配后保持真实 host/device 输入初始化和原 Pre。 |
| [NativeCopyFrameRules](../Frontend/NativeCopyFrameRules.lean)、[NativeMatrixFrameRules](../Frontend/NativeMatrixFrameRules.lean) | 通用成功求值的正向保持，保留完整 MachineState。 |
| [NativeReverseAccessFrameRules](../Frontend/NativeReverseAccessFrameRules.lean)、[NativeMatrixReverseFrameRules](../Frontend/NativeMatrixReverseFrameRules.lean) | 已证明实际 footprint 原来已分配后，恢复原构造器和矩阵读取求值；不省略 header 检查。 |
| `Kernels/AmpereTiledMatmul/NativePrefix*`、`NativeEntry*`、`NativeGuard*`、`NativeIteration*`、`NativeHistory*` | 本 Kernel 原入口、循环、寄存器和实际逐轮状态迁移；固定 PC、尺寸和布局保留在 Kernel 目录。 |
| [NativeCompleteRowFrameProof](../Kernels/AmpereTiledMatmul/NativeCompleteRowFrameProof.lean)、[NativeMatrixSupplierFrameProof](../Kernels/AmpereTiledMatmul/NativeMatrixSupplierFrameProof.lean) | 全路径记录来源与同一公共协议选出的实际供数线程。 |
| [NativeMatrixDataCoverageFrameProof](../Kernels/AmpereTiledMatmul/NativeMatrixDataCoverageFrameProof.lean)、[NativeActualMatrixReverseFrameProof](../Kernels/AmpereTiledMatmul/NativeActualMatrixReverseFrameProof.lean) | 所有实际元素字节的原分配覆盖，以及同一实际矩阵指令完整下一状态的迁回。 |
| [NativeCopyAccessFrameProof](../Kernels/AmpereTiledMatmul/NativeCopyAccessFrameProof.lean)、[NativeActualCopyReverseFrameProof](../Kernels/AmpereTiledMatmul/NativeActualCopyReverseFrameProof.lean) | 任意实际 copy payload 的原 Pre 分配/对齐检查及整个结果状态保持。 |
| [LdMatrixExecutionRules](../Common/Proof/Execution/Collectives/LdMatrixExecutionRules.lean)、[ScalarMatrixEventRules](../Common/Proof/Execution/State/ScalarMatrixEventRules.lean) | 所有 Kernel 通用的实际矩阵事件入图桥和标量指令不能新增 ldmatrix 记录的来源引理。 |
| [NativeCompletedRunFrameProof](../Kernels/AmpereTiledMatmul/NativeCompletedRunFrameProof.lean)、[NativeCandidateFrameProof](../Kernels/AmpereTiledMatmul/NativeCandidateFrameProof.lean) | 实际完整运行、原完成性及程序事件的最终连接。 |
| [ampere-native-execution-frame-check.json](../References/ampere-native-execution-frame-check.json) | 当前入口、真实传递依赖闭包、检查范围及未完成义务。 |

## 尚未闭合的证书

上述结论没有证明扩大 Observer 域下的最终 Post，也没有构造该域中满足全部22项约束的同一完整候选。程序事件相同不等于完整观察图相同；不得从状态迁移直接断言扩大图的 Consistent 已经迁移。

后续要保留实际扩大分配表生成的完整 Observer 域，连接其字节访问、最终值与同一约束见证，并给出原 Pre 下的全称 Post、逐 Pre 联合非空洞性及独立 Pre 实例。完整扩表证书目前仍为 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul 四个；Ampere 尚未计入第五个。完整论文模型、ISA 整体包含关系及真实驱动分配来源仍未认证。
