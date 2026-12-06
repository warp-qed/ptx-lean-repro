# ScalarMatmul

[kernel.ptx](kernel.ptx) 是独立重建的 42 条指令标量矩阵乘。每个线程根据二维 CTA/线程坐标计算一个 C 元素，沿完整 K 维逐项读取 A、B 并累加：

\[
C_{r,c}=\sum_{j=0}^{K-1}A_{r,j}B_{j,c}.
\]

A、B、C 均按行存储，使用 f32 符号字节；公共模型采用实数算术。越界线程执行原退出分支；K=0 时保留零累加器并写回。

## 数据和入口参数

[Kernel.lean](Kernel.lean) 保留原 Pre/Post。Pre 包括二维线程覆盖、索引不溢出、缓冲区对齐/不溢出/不重叠，以及参数和输入矩阵字节；输出和无关内存初值任意。

六条 ld.param 读取 A/B/C 三个 64 位指针和 M/N/K 三个 32 位维度，字节偏移为 0、8、16、24、28、32。参数由固定启动映像直接解码，保留实际读取事件和指令时钟，不查询或消耗 Oracle。后续第 j 轮的两个普通输入读取使用查询 2j、2j+1。

## 证明如何连接

1. [SourceProof.lean](SourceProof.lean) 检查 PTX 解码、参数布局、统一准入及 Pre 可满足性，包括单独的 K=0 实例。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明实际参数前缀。ParameterArgument 记录类型与字节编码；ThreadData.LaunchArguments 记录实际读取值和固定启动参数的对应。
3. [Proof.lean](Proof.lean) 从任意有限完成执行提取二维索引、边界分支、完整循环历史和最终写入。循环历史中的每轮数据来自实际公共解释器。
4. [CorrectnessProof.lean](CorrectnessProof.lean) 在同一执行图上推出公共内存规则的全局 mixed-size guard，连接每次实际输入读取与原始矩阵字节。对实际累加历史归纳，得到完整 K 维部分和；输出覆盖、唯一写入和 Observer 规则进一步确定 C 的所有字节，得到 universal_correctness。
5. [NonvacuityProof.lean](NonvacuityProof.lean) 为每个原 Pre 构造实际执行。其 Oracle 只提供普通矩阵读取，入口参数由固定字节独立读取。再验证同一图上的全部 22 项组件约束及完成性，得到 joint_nonvacuity。

主要结果为：

\[
\mathrm{Pre}\Rightarrow
\forall e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
\Rightarrow\mathrm{Post}(\mathrm{observe}(e)),
\]

\[
\mathrm{Pre}\Rightarrow
\exists e,\ \mathrm{Consistent}(e)\land\mathrm{Complete}(e)
\land\mathrm{Post}(\mathrm{observe}(e)).
\]

原 PTX、Pre/Post、任意完整 K 和 K=0 路径均保留；没有增加正确 Oracle 或 noMixed 等 Pre 条件。上述正确性、逐 Pre 联合非空洞性及独立 Pre 可满足性已通过当前模型的 Lean 检查，依赖仅为 propext、Classical.choice、Quot.sound。源码哈希与检查范围见 [验证记录](../../References/scalarmatmul-direct-parameter-check.json)。全项目检查及完整论文语义审查由项目总状态分别记录。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
