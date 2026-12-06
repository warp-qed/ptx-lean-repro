# TwoThreadAdd

一个 CTA 中的两个线程分别计算 \(C[t]=A[t]+B[t]\)，其中 \(t\in\{0,1\}\)，加法为 32 位模加法。每个线程读两个 4 字节输入，写一个 4 字节输出。

## 源码与启动输入

[kernel.ptx](kernel.ptx) 有 13 条指令。[Kernel.lean](Kernel.lean) 定义同一程序、字节布局及 Pre/Post。入口三条 ld.param 读取 A/B/C 三个 64 位指针，参数映像共 24 字节，偏移依次为 0、8、16。

参数字节来自固定启动数据，读取不查询或消耗 Oracle，真实读取事件及指令时钟保留。普通全局读取仍使用 Oracle；每个线程的查询 0 和 1 分别对应其 A、B 读取。程序随后根据 tid.x 计算字节偏移 4t，并完成加法、写回和退出。

Pre 约束三个 8 字节缓冲区不重叠、地址对齐且不溢出，指定参数区和两个输入数组的字节。输出及无关字节的初值任意。Post 要求 C 的每个字节对应上述 32 位加法结果。

## 证明过程

1. [SourceProof.lean](SourceProof.lean) 检查 PTX 解码、统一准入、参数地址/访问合法性，并证明任意两个输入数组都有满足 Pre 的启动实例。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 用公共参数解码规则证明三次实际 ld.param 读取固定指针，对任意 Oracle 成立。缺失或非法参数没有 Oracle 回退。
3. [Proof.lean](Proof.lean) 从任意有限完成执行提取完整轨迹。ThreadData.matchesLaunchAndQueries 分别记录已经读出的启动指针和两次普通内存查询，不包含参数 Oracle 答案。
4. 对参数区证明无写入；对普通访问证明大小为 4 且对齐，从实际事件推出公共内存规则的全局 mixed-size guard。再通过同一图上的内存规则、Pre 的不重叠条件及字节编码确定输入值。
5. 证明每个输出字节的实际写入及其到 Observer 的顺序关系，得到 universal_correctness。
6. 构造每个线程的两个真实输入读取答案及同一图上的全部组件见证，得到 joint_nonvacuity。它量化每个满足原 Pre 的启动；pre_satisfiable 独立保证 Pre 本身有实例。

主要结论为：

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

上述结果已在统一直接参数模型下通过 Lean 检查，依赖仅为 propext、Classical.choice、Quot.sound；原 Pre/Post 和 PTX 保留。入口为 Proof.lean，源码哈希与范围见 [验证记录](../../References/twothreadadd-direct-parameter-check.json)。完整论文模型的覆盖与语义对应仍由项目总状态单独记录。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_correctness_and_nonvacuity` 将原 Pre 下的源启动、全称 Post 与逐 Pre 联合见证放在同一结论中；`source_pre_satisfiable` 同时验证源构造成功和原 Pre 可满足。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
