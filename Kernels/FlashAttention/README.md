# FlashAttention

## 1. Kernel Overview

逐行计算 Q/K 点积，以在线 softmax 累积 V，生成 attention 输出。

## 2. Mathematical Specification

输出为原数学 attention 规格；ex2 的参数缩放对应目标自然指数。 数学规格与实际 `Pre`/`Post` 以 [Kernel.lean](Kernel.lean) 为准。

## 3. PTX Implementation

被证明的程序为 [kernel.ptx](kernel.ptx)，[Ptx.lean](Ptx.lean) 保存通用 parser 导出的源 AST。[SourceProof.lean](SourceProof.lean) 检查源程序与公共指令的对应。

## 4. Launch and Memory Layout

每个有效线程负责一个输出元素，遍历全部 key 与点积维度；入口参数共 48 字节。


计算 Q、K 的逐行点积，并用在线 softmax 累积 V，输出 attention 结果。每个有效线程负责一个输出元素；循环遍历全部 key 与点积维度。目录中的 kernel.ptx 是独立重建的 74 条 PTX；Lean 直接检查其源 AST 到公共指令模型的对应关系。实数运算沿用论文的数学抽象。

对于目标系数 alpha，入口 Scale 的固定字节表示 alpha / log 2，使 PTX ex2 对应目标自然指数。Kernel 的 memory 从本次 initial 的参数分配区 4 固定 48 字节。8 次 ld.param 直接解码这些字节，保留实际读取事件、PC 和指令时钟，Oracle 查询编号保持 0。之后 Q/K/V 的全局读取从 Oracle 查询 0 开始，并受公共内存规则约束。

## 5. Preconditions

采用 [Kernel.lean](Kernel.lean) 中的原始 `Pre`：布局、地址范围、对齐、输入初始化及本 Kernel 需要的尺寸条件。参数由本次启动的固定映像直接读取；普通数据由 Oracle 提供。正确 Oracle、noMixed、untainted 均不作为额外输入假设。

## 6. Postconditions

输出为原数学 attention 规格；ex2 的参数缩放对应目标自然指数。 `Post` 约束的是同一次执行的 `observe`，输出初值不被当作结果。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

以下是本 Kernel 实际证明文件之间的推导顺序；从任意 `Complete` 执行提取轨迹，不预设正确的 Oracle。

1. SourceProof.lean 检查源程序、ABI、Pre 可满足性和在线 softmax 的代数性质。
2. DirectParameterProof.lean 检查实际 ld.param 执行和字节来源；LaunchArgumentsProof.lean 从原始 Pre 证明 8 个参数的直接解码结果。
3. Proof.lean 得到任意完成执行的入口状态，ParameterValueProof.lean 确定参数寄存器；Coordinate/Dispatch/Initialization 处理线程坐标与边界分支。
4. Dot/Outer/Online 系列证明实际内外循环及 softmax 更新；CorrectnessProof.lean 通过同一图上的公共内存公理与 Observer 得到原始 Post。
5. Witness 系列构造只回答普通数据读取的 Oracle，证明实际执行完成，并为同一个最终图构造全部 22 项 CandidateConstraints。

Certificate.lean 导出 universal_correctness、joint_nonvacuity、correctness_and_nonvacuity、pre_satisfiable 和 empty_output_pre_satisfiable。全称正确性与逐 Pre 的联合非空洞性均保留原始 Pre/Post；不增加 correctOracle 等输入条件。入口参数没有 Oracle 模式或兼容回退。

### 7.2 Event Structure

实际公共解释器产生参数、普通访存、控制和本 Kernel 使用的集体事件。证明分类同一候选的访问范围；事件列表顺序不代表跨线程调度。各专用文件与最终入口均在本目录。

### 7.3 Relation Reasoning

在同一个 `Consistent` 见证中使用 rf、co、因果及本 Kernel 的同步规则。先从真实访问结构推出内存公理适用条件，再排除不合法来源；不另选一套用于输出证明的关系。

### 7.4 Oracle Reasoning

[DirectParameterProof.lean](DirectParameterProof.lean) 固定入口值；普通数据或 RMW/集体结果仍取实际候选中的回答，由公共约束及 `Pre` 推导其值。

### 7.5 Computational Correctness

将上述实际值代入本 Kernel 的分支或循环证明，得到第 2 节的计算结果。存在性中构造的 Oracle 不参与此全称推导。

### 7.6 Observer Reasoning

真实输出写入通过完成同步进入 Observer 的因果关系，公共内存约束排除较早来源并确定输出字节。最终结论为 `FlashAttention.universal_correctness`。

## 8. Non-vacuity Proof

`FlashAttention.joint_nonvacuity` 对每个原始 `Pre` 构造同一个实际执行及关系/匹配见证，同时证明完整公共 `Consistent` 与 `Complete`。这不是所有执行必然终止的结论。

## 9. Satisfiability of Preconditions

`FlashAttention.pre_satisfiable、FlashAttention.empty_output_pre_satisfiable` 提供满足原始前提的具体启动，独立排除 `Pre` 不可满足的情况。

## 10. Validation Results

最终定理及证明依赖由 [当前证书](../../References/flashattention-direct-parameter-check.json) 和 [统一验证结果](../../validation.json) 记录。正式检查入口包括 `Kernels/FlashAttention/Certificate.lean`；完整证明仍由 Lean 检查。

- `FlashAttention.universal_correctness`
- `FlashAttention.joint_nonvacuity`
- `FlashAttention.pre_satisfiable`
- `FlashAttention.empty_output_pre_satisfiable`
- `FlashAttention.correctness_and_nonvacuity`

## 11. Assumptions and Limitations

这是本目录独立重建 PTX 在当前公共模型中的证明。作者源码身份及完整论文验证范围尚未确认。浮点 Kernel 采用精确实数抽象；编译器、硬件和 ISA 未定义行为假设见 [信任边界](../../Docs/TRUSTED_COMPUTING_BASE.md)。完整语义覆盖的未完成项见 [状态清单](../../Docs/STATUS.md)。
