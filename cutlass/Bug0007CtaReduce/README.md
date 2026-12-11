# Bug0007CtaReduce

## 1. Kernel Overview

本目录对 CUTLASS 真实同步 bug **`BUG-0007`**（`TGV::gqa::cta_reduce`，位于 `examples/93_blackwell_low_latency_gqa/tgv_gqa.cuh`，上游 PR `#3600`）进行修复前（`246e9206cc1dce351fb8a90496effefdc86598a9`）与修复后（`bfd19ec53d8c23bd6c7d39e8689da58a63a38726`）的全量 PTX-Lean 形式化验证。

连续两次 CTA 级归约复用同一 8 字节共享内存暂存区 `scratch[2]`（2 个 warp，共 64 线程）：修复前在每次归约读取 `scratch` 并经 `shfl.sync.idx` 广播后缺少第二次 `bar.sync`，导致第二轮归约的 warp leader 可在其余线程尚未读完第一轮 `scratch` 值之前覆盖 `scratch`，破坏第一轮归约结果；PR `#3600` 在两次归约之间补齐 `bar.sync 1, 64` 后恢复全称功能正确性。

### 文件与目录导读

| 文件 | 用途 |
| --- | --- |
| [driver.cu](driver.cu) | 对应 `TGV::gqa::cta_reduce` 两轮连续归约的独立复现驱动。 |
| [buggy.ptx](buggy.ptx) / [fixed.ptx](fixed.ptx) | 修复前与修复后实际验证的 PTX 源程序。 |
| [BuggyPtx.lean](BuggyPtx.lean) / [FixedPtx.lean](FixedPtx.lean) | 通用 parser/exporter 导出的修复前/后源 AST。 |
| [Kernel.lean](Kernel.lean) | 定义 `buggyKernel`、`fixedKernel`、64 线程启动几何、内存布局、`Pre`/`Post` 及 `pre_satisfiable`。 |
| [SourceProof.lean](SourceProof.lean) | 证明源 PTX 模块解码、共享存储校验与 `decodeSourceLaunch` 对应。 |
| [DirectParameterProof.lean](DirectParameterProof.lean) | 对任意 Oracle 证明 4 个 64 位入口指针的固定参数直接读取前缀。 |
| [StepRules.lean](StepRules.lean) | 标量、访存、warp shuffle 与 CTA barrier 的单步/组合执行规则。 |
| [BuggyTraceProof.lean](BuggyTraceProof.lean) | 修复前内核的执行轨迹与事件分类引理。 |
| [BuggyCounterexampleProof.lean](BuggyCounterexampleProof.lean) | 构造满足 `Pre ∧ Consistent ∧ Complete ∧ ¬Post` 的反例 `buggy_counterexample`。 |
| [FixedTraceProof.lean](FixedTraceProof.lean) | 对任意 Oracle 和任意完整执行提取修复后内核的精确线程轨迹。 |
| [FixedBarrierProof.lean](FixedBarrierProof.lean) | 从完整 4 次 `bar.sync 1, 64` 协议推导跨阶段屏障代次与因果顺序。 |
| [FixedMemoryProof.lean](FixedMemoryProof.lean) | 排除修复后共享与全局访存的混合尺寸/数据竞态，确定各轮读写来源与值。 |
| [FixedShuffleProof.lean](FixedShuffleProof.lean) | 从 warp butterfly/idx shuffle 协议推导各 warp 与 CTA 归约和，推出最终 `Post`。 |
| [FixedCorrectnessProof.lean](FixedCorrectnessProof.lean) | 组合上述推导得到修复后全称正确性定理 `fixed_universal_correctness`。 |
| [FixedForwardTraceProof.lean](FixedForwardTraceProof.lean) | 对任意 `Pre` 正向构造修复后内核的具体完备候选执行。 |
| [FixedNonvacuityBase.lean](FixedNonvacuityBase.lean) | 联合非空洞见证的阶段排序 rank、事件分类与缺席协议引理。 |
| [FixedNonvacuityProtocol.lean](FixedNonvacuityProtocol.lean) | 证明见证图上的程序点唯一性、命名计数 barrier 协议与 shuffle 协议。 |
| [FixedNonvacuityOrder.lean](FixedNonvacuityOrder.lean) | 证明 `po`、`barrierSW`、`completionSW`、基础因果、代理因果、读源与一致性序的严格 rank 单调性。 |
| [FixedNonvacuityMemory.lean](FixedNonvacuityMemory.lean) | 物理布局映射、见证读写事件分类、同字节写序与写存在性引理。 |
| [FixedNonvacuityProof.lean](FixedNonvacuityProof.lean) | 证明全部内存公理与 22 项组件约束，导出 `fixed_joint_nonvacuity`。 |
| [Proof.lean](Proof.lean) | 汇集修复前反例、修复后全称正确性、联合非空洞性与端到端源码级证书。 |
| [Certificate.lean](Certificate.lean) | 对全部 6 个导出证书执行 `#print axioms` 核验。 |
| [export_kernel.py](export_kernel.py) | 核对 `buggy.ptx`/`fixed.ptx` 与 `BuggyPtx.lean`/`FixedPtx.lean` 的同步一致性。 |

建议阅读顺序：[Kernel.lean](Kernel.lean) → [buggy.ptx](buggy.ptx) / [fixed.ptx](fixed.ptx) → [Proof.lean](Proof.lean) / [Certificate.lean](Certificate.lean) → 按第 7–9 节回查专用证明。

## 2. Mathematical Specification

对两个 64 元素输入向量 `a0, a1 : Fin 64 → ℝ`，CTA 级归约和定义为：

\[
\mathrm{ctaSum}(a) = \sum_{t=0}^{63} a(t).
\]

内核执行两轮连续归约，要求全部 64 个线程在输出缓冲区 `out0` 写出 `ctaSum a0`，在 `out1` 写出 `ctaSum a1`。精确 `Pre`/`Post` 定义见 [Kernel.lean](Kernel.lean)。

## 3. PTX Implementation

被验证的源程序为 [buggy.ptx](buggy.ptx)（修复前，每轮仅 1 次 `bar.sync 1, 64`）与 [fixed.ptx](fixed.ptx)（修复后，每轮 2 次 `bar.sync 1, 64`，共计 4 次 CTA 屏障）。[BuggyPtx.lean](BuggyPtx.lean) 与 [FixedPtx.lean](FixedPtx.lean) 保存由通用 parser/exporter 生成的源 AST；[SourceProof.lean](SourceProof.lean) 证明源模块经公共前端解码与存储校验后精确生成 `buggyKernel` 与 `fixedKernel`。

## 4. Launch and Memory Layout

- **启动几何**：单 CTA（`gridDim = (1, 1, 1)`），`blockDim = (64, 1, 1)`，共 2 个 warp（warp 0 为线程 `0..31`，warp 1 为线程 `32..63`）。
- **入口参数**：4 个 64 位指针（`in0`、`in1`、`out0`、`out1`），位于 `.param` 偏移 `0, 8, 16, 24`，共 32 字节（分配号 `4`）。
- **全局内存**：4 个各 256 字节（64 个 `f32`）的全局缓冲区（分配号 `0, 1, 2, 3`），要求 4 字节对齐、地址不回绕且两两不相交。
- **共享内存**：8 字节共享暂存区 `scratch[2]`（分配号 `5`，偏移 `0..7`），warp 0 leader 写入偏移 `0..3`，warp 1 leader 写入偏移 `4..7`。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的 `Pre p initial a0 a1`：仅约束 4 个全局缓冲区的 4 字节对齐、64 位不回绕、两两不相交，以及入口参数字节与输入缓冲区 `in0`/`in1` 的 `f32` 符号字节初始化；共享内存 `scratch`、输出缓冲区 `out0`/`out1` 及无关内存初值均完全任意。

## 6. Postconditions

`Post a0 a1 final` 要求最终观察内存 `final` 中：对所有 `t : Fin 64` 与字节索引 `i : Fin 4`，`out0`（分配号 `2`）的 `4 * t + i` 字节等于 `realBytes .f32 (ctaSum a0) i`，`out1`（分配号 `3`）的 `4 * t + i` 字节等于 `realBytes .f32 (ctaSum a1) i`。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

1. [SourceProof.lean](SourceProof.lean) 验证 `buggy.ptx` 与 `fixed.ptx` 的模块解码、共享内存符号校验与 `decodeSourceLaunch` 等价性。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明 4 条 `ld.param.u64` 直接从固定启动参数映像解码指针。
3. [FixedTraceProof.lean](FixedTraceProof.lean) 从任意 `Complete` 执行中提取 64 个线程（分 warp leader 与非 leader 两条控制流路径）的完整事件列表与寄存器依赖。
4. [FixedBarrierProof.lean](FixedBarrierProof.lean) 证明修复后 4 次 `bar.sync 1, 64` 构成全 CTA 严格分代的同步屏障，将第一轮共享写、第一轮共享读、第二轮共享写、第二轮共享读严格隔离。
5. [FixedMemoryProof.lean](FixedMemoryProof.lean) 排除跨写竞态与混合尺寸访问，证明第一轮共享读必读到第一轮共享写，第二轮共享读必读到第二轮共享写，并确定最终全局写入与 Observer 字节。
6. [FixedShuffleProof.lean](FixedShuffleProof.lean) 与 [FixedCorrectnessProof.lean](FixedCorrectnessProof.lean) 结合 5 步 `shfl.sync.bfly` 与 1 步 `shfl.sync.idx` 推导全部 64 线程的归约值等于 `ctaSum a0` 和 `ctaSum a1`，完成 `fixed_universal_correctness`。
7. 与之对照，[BuggyTraceProof.lean](BuggyTraceProof.lean) 与 [BuggyCounterexampleProof.lean](BuggyCounterexampleProof.lean) 构造具体输入与合法 `Consistent ∧ Complete` 执行，使第二轮共享写通过允许的松弛读源覆盖第一轮共享读，从而使 `out0` 产生错误结果 `32 ≠ 0`，证得 `buggy_counterexample`。

### 7.2 Event Structure

每个线程由统一解释器产生入口参数读取、全局加载、5 次 `shfl.sync.bfly`、leader 条件 `st.shared`、命名计数 `bar.sync 1, 64` 的 arrive/return 对、两次 `ld.shared`、`shfl.sync.idx`、全局存储与 `threadExit` 事件；所有内存与集体事件归属严格绑定到对应线程与字节足迹。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证下，修复后利用 4 代 CTA 屏障的 `barrierSW` 与 `po` 组合构成跨线程 `cause`，借助 `CoherenceAxiom` 与 `CausalityWriteBeforeRead` 排除第二轮写被第一轮读观察、或第一轮写掩盖第二轮写的情形；修复前缺少第 2 次屏障使第一轮读与第二轮写并发，反例中显式构造满足全部 22 项组件约束的 `rf`/`co`/屏障/shuffle 见证。

### 7.4 Oracle Reasoning

入口参数由 [DirectParameterProof.lean](DirectParameterProof.lean) 直接绑定启动映像；全局加载、共享加载与 shuffle 返回值在全称证明中均保持对任意 Oracle 全称量化，并由内存公理与 shuffle 协议唯一确定，不假定“正确 Oracle”。

### 7.5 Computational Correctness

[FixedShuffleProof.lean](FixedShuffleProof.lean) 对 32 路 butterfly 归约按 5 个阶段归纳，证明 warp 0 与 warp 1 各自得出 32 线程部分和，再经两路 `ld.shared` 相加与 `shfl.sync.idx` 广播，利用有限和拆分证明全 CTA 64 线程和等于 `ctaSum a0` 与 `ctaSum a1`。

### 7.6 Observer Reasoning

全局输出存储 `st.global` 经 `threadExit → kernelEnd → observer` 的 `completionSW` 进入 Observer 读取的 `cause`，结合单写者字节覆盖与 `CausalityWriteBeforeRead` 排除初始内存来源，导出最终观察内存满足 `Post`，得到 `Cutlass.Bug0007CtaReduce.fixed_universal_correctness`。

## 8. Non-vacuity Proof

[FixedForwardTraceProof.lean](FixedForwardTraceProof.lean) 与 [FixedNonvacuityBase.lean](FixedNonvacuityBase.lean) → [FixedNonvacuityProtocol.lean](FixedNonvacuityProtocol.lean) → [FixedNonvacuityOrder.lean](FixedNonvacuityOrder.lean) → [FixedNonvacuityMemory.lean](FixedNonvacuityMemory.lean) → [FixedNonvacuityProof.lean](FixedNonvacuityProof.lean) 对任意满足 `Pre` 的参数、初始内存和输入向量构造同一候选执行与一致见证，验证全部 22 项组件约束（含 `namedCountReady` 命名计数屏障规则与内存公理）及 `Complete`，导出 `Cutlass.Bug0007CtaReduce.fixed_joint_nonvacuity`。

## 9. Satisfiability of Preconditions

[Kernel.lean](Kernel.lean) 中的 `Cutlass.Bug0007CtaReduce.pre_satisfiable` 为任意 `a0, a1 : Tid → ℝ` 独立构造满足 `Pre` 的具体参数与初始内存，排除前提空洞。

## 10. Validation Results

正式检查入口为 [Proof.lean](Proof.lean) 与 [Certificate.lean](Certificate.lean)，导出以下 6 个零占位符证书（公理依赖均仅限于 `[propext, Classical.choice, Quot.sound]`）：

- `Cutlass.Bug0007CtaReduce.buggy_counterexample`
- `Cutlass.Bug0007CtaReduce.fixed_universal_correctness`
- `Cutlass.Bug0007CtaReduce.fixed_joint_nonvacuity`
- `Cutlass.Bug0007CtaReduce.pre_satisfiable`
- `Cutlass.Bug0007CtaReduce.source_buggy_counterexample`
- `Cutlass.Bug0007CtaReduce.source_fixed_certificate`

## 11. Assumptions and Limitations

本案例在统一 PTX-Lean 公共模型中采用精确实数抽象验证浮点归约（不建模 IEEE-754 舍入误差与 NaN/Inf 语义），目标固定为 2 个 warp（64 线程）的 `TGV::gqa::cta_reduce` 实例化 PTX；外部 PTX parser/serializer、编译器前端及底层硬件假设见 [TRUSTED_COMPUTING_BASE](../../Docs/TRUSTED_COMPUTING_BASE.md)，公共模型当前覆盖边界见 [STATUS](../../Docs/STATUS.md)。
