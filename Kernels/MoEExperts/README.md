# MoEExperts

每个 token 根据 route 选择两个专家中的一个。有效线程按专家、token 和输出列定位输出：选中专家计算完整内积，未选中专家写入 0。每个输出为 X 的一行与对应专家权重的一列之积；支持原始 Pre 中任意 N、D、H，包含 D=0。

实际 PTX、源 AST、公共模型实例、原始 Pre/Post 及全部专用证明保存在本目录。入口参数为 Route、X、W0、W1、E0、E1 六个指针及 N、D、H 三个维度，共 60 字节。ld.param 从固定 host 映像直接解码，保留实际事件与时钟，不消费 Oracle；路由读取使用数据查询 0，第 k 轮输入与权重读取使用 1+2*k、2+2*k。

证明顺序：

1. Proof/Admission/MemoryRegime/MemoryOrigin/MemoryGraph 检查源程序、ABI、准入及任意实际执行的访存结构。
2. ParameterFoundationProof 定义参数槽和唯一的参数记录；DirectParameterProof 证明任意 Oracle 下真实参数前缀，ParameterGraph 保留这些实际事件的图上来源。
3. Coordinate/ExpertCoordinate/Guard/Route/Initialization/Dot/Run 系列处理三维线程、边界、路由分支与全部内积轮次，分类任意完成的实际执行。
4. ThreadData/InputValue/HistoryProduct/OutputValue/Correctness 系列从同图公共内存规则恢复输入与路由，将实际输出连接到原始 Post。
5. Constructive 与 Witness 系列构造同一完成候选及全部 22 项 CandidateConstraints，证明逐原始 Pre 联合非空洞性。
6. PreSatisfiabilityProof 给出具体 Pre 实例；FrameProof 证明未修改全局字节，为顺序组合交接提供依据。

Certificate.lean 导出全称正确性、逐 Pre 联合非空洞性、联合定理及 Pre 可满足性。旧参数 Oracle 恢复模块和见证 Oracle 参数头部已删除；没有增加 Pre 条件、缩小循环长度或改变 PTX。

检查记录：[直接参数模型证书](../../References/moeexperts-direct-parameter-check.json)。完整论文模型及实际三阶段 MoE 组合的本轮验证仍未完成。

完整模块入口检查见 [ModuleAdmissionProof.lean](ModuleAdmissionProof.lean)：`ModuleAdmission.module_decoded` 证明版本、target、地址宽度、声明、参数地址及源指令检查后仍得到既有 `program`；`exact_program` 保留同一程序，`source_launch_compatible` 核对实际启动满足源码线程要求。它不增加 Kernel 正确性结论，也不替代运行时布局、硬件限制或作者源码对应审核。检查记录见 [source-module-admission-check.json](../../References/source-module-admission-check.json)。

[SourceLaunchProof.lean](SourceLaunchProof.lean) 将完整源模块实际构造成公共 `KernelLaunch`，并证明与本目录既有 `kernel` 相同。构造时检查启动维度、结构有效性、接通的地址宽度，并拒绝未接通的运行时 `.ptr` 属性；固定参数映像、初始字节、profile 和内存环境保持不变。 `ModuleAdmission.source_launch_of_admitted` 使用公共 `KernelAdmitted` 已有的几何条件；该相等证明不额外提供本 Kernel 的正确性结论。 检查记录见 [source-launch-construction-check.json](../../References/source-launch-construction-check.json)。
