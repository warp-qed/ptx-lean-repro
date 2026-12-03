# MoEPipeline：三阶段 MoE 的共享布局与组合

这个目录保存 MoE 三阶段之间的共享 arena、阶段绑定和组合证明。三条实际 Kernel 的 PTX、规约和专用证明分别位于 [MoERouting](../MoERouting/README.md)、[MoEExperts](../MoEExperts/README.md)、[MoECombine](../MoECombine/README.md)。

三个组件及实际顺序执行的全称正确性、逐 Pre 非空洞性和 Pre 可满足性已通过专项整合检查。公开完整隔离回归已通过（2026-12-03T19:46:32.517778+00:00）。此目录是组合层，没有第四条 PTX；三个实际 Kernel 分别计数，组合证书另行记录。

## 三阶段计算

对 N 个 token、输入宽度 D、输出宽度 H，两个预计算分数先选出 top-1 专家 rᵢ；专家阶段计算被选择专家的线性层，另一个专家对应输出为零；组合阶段相加：

\[
r_i=\operatorname{argmax}_{e\in\{0,1\}}s_{e,i},\quad
E_{e,i,j}=[e=r_i]\sum_{k=0}^{D-1}X_{i,k}W_{e,k,j},\quad
Y_{i,j}=E_{0,i,j}+E_{1,i,j}.
\]

分数相等时选择专家 0。[Arena.lean](Arena.lean) 的 combine_selected_linear 给出最后一步数学化简；实际 PTX 组合还需要下面的三个阶段合同。

## 九缓冲区 arena

| 索引 | 内容 | 形状 | 字节数 | 物理分配 |
| --- | --- | --- | --- | --- |
| 0/1 | Score0/Score1 | N | 4N | 0/1 |
| 2 | Route | N | 4N | 2 |
| 3 | X | N×D | 4ND | 4 |
| 4/5 | W0/W1 | D×H | 4DH | 5/6 |
| 6/7 | E0/E1 | N×H | 4NH | 7/8 |
| 8 | Y | N×H | 4NH | 9 |

物理分配 3 留给各 launch 的私有 ABI，不能当作共享全局缓冲区。Arena.Valid 明确要求非空缓冲区的 4 字节对齐、64 位地址不回绕和互不交叠。ArenaObservationProof 为九个缓冲区的全部已分配全局字节构造有效观察域。

## 实际阶段绑定

[ConfigurationProof.lean](ConfigurationProof.lean) 的 Config 保存共享 arena、三种线程配置和三个不同 launch 标识。三个阶段使用实际 program，参数区分别为 28、60、32 字节。actual_sequential_plan 证明它们满足公共顺序组合协议。原有 [StageBindingsProof.lean](StageBindingsProof.lean) 的静态实例继续保留。

[HandoffRulesProof.lean](HandoffRulesProof.lean) 明确证明交接规则：后一阶段的全局已分配字节来自前一阶段实际 observe；仅私有参数分配 3 按本阶段 ABI 初始化。因此中间 Route/E0/E1 是执行产生的值，不是预先指定的数学数组。

[StageSpecificationsProof.lean](StageSpecificationsProof.lean) 给出以下不变式链：

\[
InitialSpec \xrightarrow{Routing} RoutedSpec
\xrightarrow{Experts} ExpertSpec
\xrightarrow{Combine} FinalSpec.
\]

1. [RoutingPreProof.lean](RoutingPreProof.lean) 从实际阶段输入推出路由原 Pre。[RoutingContractProof.lean](RoutingContractProof.lean) 使用路由全称 Post 得到实际 Route，并用 frame 保留 X/W0/W1，形成 RoutedSpec。
2. [ExpertsContractProof.lean](ExpertsContractProof.lean) 从 RoutedSpec 和本阶段 ABI 推出专家原 Pre。专家 Post 得到实际 E0/E1，形成 ExpertSpec；任意原 Pre 的合法完成见证同时提供阶段非空洞性。
3. [CombineContractProof.lean](CombineContractProof.lean) 从 ExpertSpec 和实际输入交接推出组合原 Pre。组合 Post 得到两专家输出之和，再化简为所选专家点积，即 FinalSpec。

所有阶段仍使用同一个通用 PTX 解释器和未修改的 22 项 CandidateConstraints。没有额外固定参数 Oracle、删减约束或跳过不支持协议的组合入口。

[Proof.lean](Proof.lean) 的 actual_derivation 将三个 StageContracts 接成公共 SequentialDerivation；universal_correctness 适用于任意满足 InitialSpec 的初始内存和任意实际 SequentialExecution。joint_nonvacuity 对每个这样的初始内存给出三阶段一致且完成的实际执行，correctness_and_nonvacuity 合并两者。

~~~lean
SequentialDerivation (stages cfg profile)
  (InitialSpec cfg scores0 scores1 inputs weights)
  (FinalSpec cfg scores0 scores1 inputs weights)
~~~

[PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean) 独立构造 N=3、D=2、H=2 的合法配置，接受任意分数、输入、权重；demo_pre_satisfiable 证明 InitialSpec 可满足，demo_execution_exists 再得到完整三阶段执行。其初始内存构造不限制一般定理中的中间值。

## 与论文的对应及当前边界

依据论文的两个专家、top-1、线性专家层和三 Kernel MoE 描述独立实现。当前源码分别为 20、54、29 条指令，共 103 条；论文表中报告 120 条，作者对应源码未公开，因此不声称指令级相同。路由明确接收预计算分数，不隐含声称实现了未说明的 gate 矩阵乘。

本次完整回归验收新增三个 MoE Kernel 和一个单列的组合证书；正式统计为 8 个实际 Kernel、论文应用 5/7 类。完整论文模型、Ampere、Hopper 及 PTX 语义对应仍未完成。

~~~bash
bash scripts/check.sh
~~~
