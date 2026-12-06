# SimpleMegakernel

本例对应论文 §4.2 的 simple megakernel，使用本目录的独立 PTX 重建。两个 CTA 各有一个线程，共享 counter、x、y 三个 32 位单元。每个线程原子执行 counter += 1，返回的旧值作为 ticket：ticket=0 时写 x=1，ticket=1 时写 y=2。

Pre 要求 counter 初值为 0、三个单元对齐、互不重叠且地址不溢出，并指定入口参数字节。Post 为 counter=2、x=1、y=2。

## 程序与固定参数

[kernel.ptx](kernel.ptx) 有 15 条静态指令，包含三条 ld.param、一条带 gpu scope 的 relaxed 原子加法、ticket 分支、两个写回分支及退出。[Kernel.lean](Kernel.lean) 给出同一程序及完整字节规约。

入口读取 counter/x/y 三个 64 位指针，固定参数映像共 24 字节，偏移为 0、8、16。三次实际读取保留事件、PC 和指令时钟，不查询或消耗 Oracle。原子操作是每个线程的查询 0；它的返回值仍由公共 RMW 与内存一致性规则约束。

## 证明过程

1. [SourceProof.lean](SourceProof.lean) 检查源程序解码、统一准入和参数访问，证明 Pre 可满足。
2. [DirectParameterProof.lean](DirectParameterProof.lean) 对任意 Oracle 证明三条实际 ld.param 直接读取固定启动指针。
3. [Proof.lean](Proof.lean) 从任意完成执行提取参数前缀、RMW 和实际分支轨迹。ThreadData.matchesLaunchAndQueries 记录固定指针及真正的原子查询。
4. 在同一图和一致性见证上证明全局 mixed-size guard。参数区无执行写入，普通/RMW 访问都是对齐的 4 字节访问。
5. 利用初始 counter=0、RMW 原子性和 coherence 确定两个实际 ticket 为 0、1，进而确定两个写回分支。完成同步和 Observer 规则连接 counter、x、y 的最终字节，得到 universal_correctness。
6. 为每个原 Pre 构造实际完成执行：两个 CTA 的原子查询分别返回 0 和 1，同时构造 RF、coherence 和其他必要组件见证。joint_nonvacuity 验证这个同一执行满足公共 Consistent、Complete 及 Post。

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

全称证明不预先固定任意候选执行的 ticket 顺序；0、1 是一致性规则推出的结果。构造见证选择一个具体顺序，用于证明模型并非空洞。

以上结论及独立 Pre 可满足性已在当前直接参数模型下通过 Lean 检查，依赖仅为 propext、Classical.choice、Quot.sound。原 Pre/Post 与 PTX 保留。检查入口是 Proof.lean，源码哈希及检查范围见 [验证记录](../../References/simplemegakernel-direct-parameter-check.json)。论文来源与独立重建差异继续保存在本目录的 source.json、PAPER_AUDIT.md 等材料中。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_correctness_and_nonvacuity` 将原 Pre 下的源启动、全称 Post 与逐 Pre 联合见证放在同一结论中；`source_pre_satisfiable` 同时验证源构造成功和原 Pre 可满足。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
