# MoECombine

对两个专家的输出矩阵逐元素求和。每个有效线程处理一个 token 和一个输出列，读取 E0、E1 并写入 Y；行或列越界时直接退出，覆盖任意符合原始 Pre 的尺寸与空输出情况。

Kernel.lean 定义实际公共 PTX 模型实例及原始 Pre/Post。三个指针、N 和 H 由固定 32 字节 host 参数映像提供。5 次 ld.param 直接读取这些字节，保留实际事件和指令时钟，Oracle 查询编号不变；两个全局数据读取随后使用查询 0、1。

证明顺序：

1. Proof/Admission/MemoryRegime/MemoryOrigin/MemoryGraph 检查源码、指令准入和任意实际轨迹的访存结构。
2. ParameterFoundationProof 定义本 Kernel 的 ABI 与唯一的参数记录；DirectParameterProof 证明任意 Oracle 下实际参数前缀；ParameterGraph 保留这些读取在实际执行图中的来源。
3. ParameterValue/Coordinate/Address/Guard/Dispatch/ActiveRun 系列将固定参数、坐标与实际计算段连接到任意完成轨迹。
4. ThreadData/BufferAccess/InputValue/Correctness 系列从同图公共内存约束恢复两项真实输入，并经 Observer 得到原始 Post。
5. Constructive 与 Witness 系列构造同一完成候选、读写来源和全部 22 项 CandidateConstraints，证明逐 Pre 联合非空洞性。
6. PreSatisfiabilityProof 给出原始 Pre 的实例；FrameProof 证明未修改全局字节，供实际 MoE 顺序组合使用。

Certificate.lean 检查全称正确性、逐 Pre 联合非空洞性、Pre 可满足性及 frame。旧参数 Oracle 恢复模块与见证 Oracle 的参数头部已删除。

检查记录：[直接参数模型证书](../../References/moecombine-direct-parameter-check.json)。公共 ordinary-real-load 辅助证明适配了新的读取来源接口；语义定义、原始 PTX 和 Pre/Post 均未修改。完整论文模型及实际 MoE 顺序组合的本轮验证仍未完成。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
