# MoERouting

每个有效线程比较同一 token 的两个专家分数，输出 top-1 专家编号；相等时选专家 0。PTX、源 AST、规约及全部专用证明都在本目录。

Kernel.lean 使用公共 PTX 指令和内存模型。三个指针及 N 由固定 28 字节 host 参数映像提供，ld.param 直接读取；保留实际参数读取事件，Oracle 查询保持 0。随后两个分数读取分别使用普通数据查询 0、1。

证明顺序：

1. Proof.lean 检查源程序、ABI、准入及原始 Pre 的具体可满足实例。
2. ParameterFoundationProof.lean 定义本 Kernel 参数槽与固定参数记录；DirectParameterProof.lean 证明任意 Oracle 下实际参数前缀直接执行。
3. ParameterGraph/Dispatch/FirstScore/SecondScore/Run 系列分类任意完成轨迹；ThreadData 保存固定参数值与实际两次数据查询，不假设 Oracle 等于输入。
4. BufferAccess/ActiveAccess/InputValue 系列在同一公共 Consistent 图上从原始 Pre 推出真实输入值；CorrectnessProof.lean 经 Observer 得到原始 Post。
5. Witness 系列构造只含两个普通读取的 Oracle，证明同一候选完成并满足全部 22 项 CandidateConstraints，得到逐 Pre 联合非空洞性。
6. FrameProof.lean 证明未修改全局字节，为实际 MoE 顺序组合提供交接性质。

Certificate.lean 汇集全称正确性、逐 Pre 联合非空洞性、Pre 可满足性及 frame。入口参数的旧 Oracle 实现已删除；原始 PTX、Pre/Post 和公共内存约束未削弱。

检查记录：[直接参数模型证书](../../References/moerouting-direct-parameter-check.json)。完整论文模型及 MoE 顺序组合的新一轮端到端检查仍未完成。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
