# FlashAttention

计算 Q、K 的逐行点积，并用在线 softmax 累积 V，输出 attention 结果。每个有效线程负责一个输出元素；循环遍历全部 key 与点积维度。目录中的 kernel.ptx 是独立重建的 74 条 PTX；Lean 直接检查其源 AST 到公共指令模型的对应关系。实数运算沿用论文的数学抽象。

对于目标系数 alpha，入口 Scale 的固定字节表示 alpha / log 2，使 PTX ex2 对应目标自然指数。Kernel 的 memory 从本次 initial 的参数分配区 4 固定 48 字节。8 次 ld.param 直接解码这些字节，保留实际读取事件、PC 和指令时钟，Oracle 查询编号保持 0。之后 Q/K/V 的全局读取从 Oracle 查询 0 开始，并受公共内存规则约束。

证明顺序：

1. SourceProof.lean 检查源程序、ABI、Pre 可满足性和在线 softmax 的代数性质。
2. DirectParameterProof.lean 检查实际 ld.param 执行和字节来源；LaunchArgumentsProof.lean 从原始 Pre 证明 8 个参数的直接解码结果。
3. Proof.lean 得到任意完成执行的入口状态，ParameterValueProof.lean 确定参数寄存器；Coordinate/Dispatch/Initialization 处理线程坐标与边界分支。
4. Dot/Outer/Online 系列证明实际内外循环及 softmax 更新；CorrectnessProof.lean 通过同一图上的公共内存公理与 Observer 得到原始 Post。
5. Witness 系列构造只回答普通数据读取的 Oracle，证明实际执行完成，并为同一个最终图构造全部 22 项 CandidateConstraints。

Certificate.lean 导出 universal_correctness、joint_nonvacuity、correctness_and_nonvacuity、pre_satisfiable 和 empty_output_pre_satisfiable。全称正确性与逐 Pre 的联合非空洞性均保留原始 Pre/Post；不增加 correctOracle 等输入条件。入口参数没有 Oracle 模式或兼容回退。

检查记录：[固定参数模型检查](../../References/flashattention-direct-parameter-check.json)。这些定理证明当前公共模型下的结果；完整论文模型的语义复核及其余 Kernel 迁移仍未完成。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
