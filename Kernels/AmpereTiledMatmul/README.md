# AmpereTiledMatmul

## 1. Kernel Overview

warp 分块矩阵乘：cp.async 搬入共享内存，经 ldmatrix 与 mma.sync 累加，再写出 C。

## 2. Mathematical Specification

C[i,j]=Σq A[i,q]B[q,j]；包含原规格的 K=0 和空输出。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

每 CTA 含 W 个 warp，1≤W≤32；每 warp 输出 16×8 tile，每轮 K 前进 16，共享区每 warp 768 字节。


验证对象是本目录的独立 PTX 重建程序 [kernel.ptx](kernel.ptx)，不是作者原始 PTX 的逐字复刻。它有 109 条指令；论文所报告程序的指令数为 94。源码边界见 [源码与规格清单](../../References/ampere-source-and-contract.json)。

本 Kernel 计算

\[
C_{i,j}=\sum_{q=0}^{K-1}A_{i,q}B_{q,j}.
\]

A 按行存储，B 按列存储，二者使用 f16 的符号字节表示；C 按行存储，使用 f32 的符号字节表示。算术采用公共模型的实数语义，结论不包含 IEEE 浮点舍入误差。

### 线程与数据布局

每个 CTA 有 W 个完整 warp，原 Pre 要求 \(1\le W\le32\)。令

\[
g=\mathrm{blockIdx.x}\,W+\mathrm{warpId},\qquad
T=(M/16)(N/8).
\]

第 g 个 warp 在 \(g<T\) 时计算一个 \(16\times8\) 输出 tile，其 tile 坐标是 \((g/(N/8),g\bmod(N/8))\)。其余 warp 走原程序的提前退出分支。

每个 warp 使用 768 字节共享内存：512 字节保存 A 的 \(16\times16\) tile，256 字节保存 B 的 \(16\times8\) tile。每个 lane 分别复制 16 和 8 字节。每轮沿 K 方向前进 16：

~~~ptx
cp.async.ca.shared.global [%r12], [%rd9], 16;
cp.async.ca.shared.global [%r13], [%rd10], 8;
cp.async.commit_group;
cp.async.wait_group 0;
bar.sync 0;
ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%a0,%a1,%a2,%a3}, [%r14];
ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%b0,%b1}, [%r15];
mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32
  {%c0,%c1,%c2,%c3}, {%a0,%a1,%a2,%a3}, {%b0,%b1}, {%c0,%c1,%c2,%c3};
bar.sync 0;
~~~

第一处 barrier 配合复制完成规则发布本轮共享数据，第二处保证读取完成后才复用共享缓冲区。每个 lane 最终写回四个累加器。原 Pre 保留 M、N、K 分别整除 16、8、16，tile 覆盖、对齐、地址不溢出及输入输出缓冲区不重叠等条件；没有增加 race-free、noMixed 或正确 Oracle 等前提。K=0 和空输出仍在原规格范围内。

### 六个入口参数直接读取

参数映像共有 36 字节：

| 参数 | A 指针 | B 指针 | C 指针 | M | N | K |
| --- | --- | --- | --- | --- | --- | --- |
| 字节偏移 | 0 | 8 | 16 | 24 | 28 | 32 |
| 字节数 | 8 | 8 | 8 | 4 | 4 | 4 |

[Kernel.lean](Kernel.lean) 用本次启动的数据构造 memory p 的固定参数映像。公共解释器 [Memory.lean](../../Common/PTX/Semantics/Memory.lean) 的 readLoadValue 在 .param 分支解码这些字节；缺失或格式错误直接报错，没有 Oracle 回退。

[DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明实际六条 ld.param 读取上述参数。六次真实读取事件、程序计数器和指令时钟全部保留；外部查询游标保持 0。因此后续循环的第一个复制读取使用查询 0。普通内存读取、ldmatrix 和 MMA 的 Oracle 查询及其一致性约束仍按公共模型处理。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

C[i,j]=Σq A[i,q]B[q,j]；包含原规格的 K=0 和空输出。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. [SourceProof.lean](SourceProof.lean) 连接源 PTX、解析后的程序、公共指令准入及原始 Pre，并给出 Pre 可满足性。
2. DirectParameterProof.lean 确定入口寄存器。[DirectLaunchControlProof.lean](DirectLaunchControlProof.lean) 和 [LaunchKHistoryProof.lean](LaunchKHistoryProof.lean) 据此确定 tile 分支及完整 K/16 轮实际执行历史，不通过内存公理反推参数。
3. [CopySourceByteValueProof.lean](CopySourceByteValueProof.lean) 等文件把实际复制访问连接到原 A/B 字节。[NoMixedProof.lean](NoMixedProof.lean) 在同一执行图和关系见证上推出公共内存规则所需的全局 guard；该 guard 没有被删除或写入新的 Pre。
4. 矩阵地址与分量证明把实际 ldmatrix 读取连接到当前 tile；MMA 输入、分组及累加证明进一步把每轮实际结果连接到矩阵乘法的部分和。
5. 输出覆盖、写入唯一性、无 taint 和 Observer 证明确定最终 C 的每个字节。[CorrectnessProof.lean](CorrectnessProof.lean) 得到 Verification.original_pre_correct：

   \[
   \mathrm{Pre}(p,I,A,B)\Longrightarrow
   \forall e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
   \Longrightarrow \mathrm{Post}(p,A,B,\mathrm{observe}(e)).
   \]

6. Witness*.lean 为每个原 Pre 构造一个实际执行，并验证同一执行满足公共 Consistent 与 Complete。入口参数不由该见证的 Oracle 生成；[WitnessQueryProof.lean](WitnessQueryProof.lean) 只为每轮的 26 次复制、矩阵读取和 MMA 查询提供构造值。[WitnessJointCertificateProof.lean](WitnessJointCertificateProof.lean) 的 original_pre_joint_nonvacuity 证明：

   \[
   \mathrm{Pre}(p,I,A,B)\Longrightarrow
   \exists e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
   \land\mathrm{Post}(p,A,B,\mathrm{observe}(e)).
   \]

[Proof.lean](Proof.lean) 是公共证明入口，同时导出全称正确性、同一模型下的联合非空洞性及独立 Pre 可满足性。以上三项已在当前直接参数模型下通过 Lean 检查，依赖仅为 propext、Classical.choice、Quot.sound。源码哈希、检查范围及证明入口见 [验证记录](../../References/ampere-direct-parameter-check.json)。其他 Kernel 迁移及完整论文/ISA 语义审查仍单独记录，未由本证书宣称完成。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `AmpereTiledMatmul.Verification.original_pre_correct`。

## 8. Non-vacuity Proof

`AmpereTiledMatmul.Witness.original_pre_joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`AmpereTiledMatmul.pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/ampere-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/AmpereTiledMatmul/Proof.lean`；完整证明仍由 Lean 检查。

- `AmpereTiledMatmul.Verification.original_pre_correct`
- `AmpereTiledMatmul.Witness.original_pre_joint_nonvacuity`
- `AmpereTiledMatmul.pre_satisfiable`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
