# MoERouting

## 1. Kernel Overview

比较每个 token 的两个专家分数，生成 top-1 route；相等时选专家 0。

## 2. Mathematical Specification

每个 route 等于两个原始分数确定的专家编号。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[ModuleAdmissionProof.lean](ModuleAdmissionProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

一维 token 覆盖；三个指针与 N 共 28 字节入口参数。


每个有效线程比较同一 token 的两个专家分数，输出 top-1 专家编号；相等时选专家 0。PTX、源 AST、规约及全部专用证明都在本目录。

Kernel.lean 使用公共 PTX 指令和内存模型。三个指针及 N 由固定 28 字节 host 参数映像提供，ld.param 直接读取；保留实际参数读取事件，Oracle 查询保持 0。随后两个分数读取分别使用普通数据查询 0、1。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

每个 route 等于两个原始分数确定的专家编号。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. Proof.lean 检查源程序、ABI、准入及原始 Pre 的具体可满足实例。
2. ParameterFoundationProof.lean 定义本 Kernel 参数槽与固定参数记录；DirectParameterProof.lean 证明任意 Oracle 下实际参数前缀直接执行。
3. ParameterGraph/Dispatch/FirstScore/SecondScore/Run 系列分类任意完成轨迹；ThreadData 保存固定参数值与实际两次数据查询，不假设 Oracle 等于输入。
4. BufferAccess/ActiveAccess/InputValue 系列在同一公共 Consistent 图上从原始 Pre 推出真实输入值；CorrectnessProof.lean 经 Observer 得到原始 Post。
5. Witness 系列构造只含两个普通读取的 Oracle，证明同一候选完成并满足全部 22 项 CandidateConstraints，得到逐 Pre 联合非空洞性。
6. FrameProof.lean 证明未修改全局字节，为实际 MoE 顺序组合提供交接性质。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `MoERouting.universal_correctness`。

## 8. Non-vacuity Proof

`MoERouting.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`MoERouting.demo_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/moerouting-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/MoERouting/Certificate.lean`；完整证明仍由 Lean 检查。

- `MoERouting.universal_correctness`
- `MoERouting.joint_nonvacuity`
- `MoERouting.demo_pre_satisfiable`
- `MoERouting.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
