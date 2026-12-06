# Ampere tiled matrix multiplication

验证对象是本目录的独立 PTX 重建程序 [kernel.ptx](kernel.ptx)，不是作者原始 PTX 的逐字复刻。它有 109 条指令；论文所报告程序的指令数为 94。源码边界见 [源码与规格清单](../../References/reviews/ampere-source-and-contract-inventory.json)。

本 Kernel 计算

\[
C_{i,j}=\sum_{q=0}^{K-1}A_{i,q}B_{q,j}.
\]

A 按行存储，B 按列存储，二者使用 f16 的符号字节表示；C 按行存储，使用 f32 的符号字节表示。算术采用公共模型的实数语义，结论不包含 IEEE 浮点舍入误差。

## 线程与数据布局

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

## 六个入口参数直接读取

参数映像共有 36 字节：

| 参数 | A 指针 | B 指针 | C 指针 | M | N | K |
| --- | --- | --- | --- | --- | --- | --- |
| 字节偏移 | 0 | 8 | 16 | 24 | 28 | 32 |
| 字节数 | 8 | 8 | 8 | 4 | 4 | 4 |

[Kernel.lean](Kernel.lean) 用本次启动的数据构造 memory p 的固定参数映像。公共解释器 [Memory.lean](../../Common/PTX/Memory.lean) 的 readLoadValue 在 .param 分支解码这些字节；缺失或格式错误直接报错，没有 Oracle 回退。

[DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明实际六条 ld.param 读取上述参数。六次真实读取事件、程序计数器和指令时钟全部保留；外部查询游标保持 0。因此后续循环的第一个复制读取使用查询 0。普通内存读取、ldmatrix 和 MMA 的 Oracle 查询及其一致性约束仍按公共模型处理。

## 正确性证明如何连接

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

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
