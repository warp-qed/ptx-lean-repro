# MoEPipeline：三阶段 MoE 的共享布局与组合

这个目录只保存 MoE 三阶段之间的共享 arena、阶段绑定和组合证明。三条实际 Kernel 的 PTX、规约和专用证明分别位于 [MoERouting](../MoERouting/README.md)、[MoEExperts](../MoEExperts/README.md)、[MoECombine](../MoECombine/README.md)。

当前路由、组合两个组件各自的全称正确性、逐 Pre 非空洞性、Pre 可满足性和 frame 已专项验证；专家阶段只完成实际前缀。完整三阶段 MoE 尚无端到端定理。

## 三阶段计算

对 N 个 token、输入宽度 D、输出宽度 H，两个预计算分数先选出 top-1 专家 rᵢ；专家阶段计算被选择专家的线性层，另一个专家对应输出为零；组合阶段相加：

\[
r_i=\operatorname{argmax}_{e\in\{0,1\}}s_{e,i},\quad
E_{e,i,j}=[e=r_i]\sum_{k=0}^{D-1}X_{i,k}W_{e,k,j},\quad
Y_{i,j}=E_{0,i,j}+E_{1,i,j}.
\]

分数相等时选择专家 0。[Arena.lean](Arena.lean) 的 combine_selected_linear 证明相加的数学表达式等于所选专家的点积；它只是数学引理，不是三条 PTX 的组合正确性证明。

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

[StageBindingsProof.lean](StageBindingsProof.lean) 的 three_stage_plan 使用三条实际 program/geometry/memory，检查相同 arena、相同设备、不同 launch 标识，以及当前顺序组合协议的支持范围。

这是静态绑定证明。它尚未提供 SequentialStageContracts，也没有把前一阶段的实际 observe 自动当作后一阶段 Pre。尚需：

1. 完成专家 PTX 的全称 Post、逐 Pre 同图非空洞性和 Pre 可满足性。
2. 证明路由实际观察的 Route 满足专家输入要求，并用 frame 保留 X 和权重。
3. 在阶段之间正确初始化各自私有 ABI；共享全局字节由实际观察结果交接。
4. 证明专家输出满足组合阶段输入，再将三个实际阶段合同组合为最终 Y 规约及非空洞性。

所有阶段仍使用同一个通用 PTX 解释器和未修改的 22 项 CandidateConstraints。这里没有额外固定参数 Oracle、删减约束或跳过不支持协议的组合入口。

## 与论文的对应及当前边界

依据论文的两个专家、top-1、线性专家层和三 Kernel MoE 描述独立实现。当前源码分别为 20、54、29 条指令，共 103 条；论文表中报告 120 条，作者对应源码未公开，因此不声称指令级相同。路由明确接收预计算分数，不隐含声称实现了未说明的 gate 矩阵乘。

论文应用闭环数量仍为 4/7 类；完整 MoE、Ampere、Hopper 及完整模型语义对应仍未完成。


This integrated public checkpoint passed full isolated source/build/export/proof/axiom regression at 2026-12-03T17:27:08.886282+00:00. Complete three-kernel MoE remains pending.
