# MoE 三阶段实际执行闭环审查

## 证明对象

本次独立重建三条实际 PTX：MoERouting 20 条、MoEExperts 54 条、MoECombine 29 条。论文描述为两个专家、top-1、线性专家层、三阶段，报告 120 条；未取得作者对应 PTX，不声明源码逐条一致。输入是预计算分数、X、W0/W1；输出为选中专家的线性层结果。

## 公共模型与假设

解释器、原 Pre、Consistent = KernelAdmitted ∧ ComponentConsistent、全部 22 项 CandidateConstraints 和保留异步语义不变。全称定理量化任意 Oracle、实际有限执行和有效观察域；存在性证明才选择构造用 Oracle。参数恢复先证明任意实际完整执行的 noMixed，再使用一致性恢复 ABI，避免循环前提。

## 专家闭环

四类路径包括行越界、列越界、未选中写零、选中专家的 D 次真实循环。实际写仅位于 E0/E1；Route/X/W 读值来自原始内存。点积寄存器不变式和输出唯一写事件连接实际 Observer，得到完整 Post。每个原 Pre 有同一候选上的完整 22 项约束及 Complete 见证。独立 Pre 实例包含越界线程。frame 保持 E0/E1 外全部已分配全局字节。

## 三阶段合同

Config 绑定同一九缓冲区 arena、三条实际 program、三个不同 launch 及实际几何。SequentialStage.input 从上一阶段实际 observe 继承全部已分配全局字节，物理分配 3 仅初始化本阶段私有参数 ABI（28/60/32 字节）。路由合同保留 X/W 并提供实际 Route，专家合同提供实际 E0/E1，组合合同提供最终 Y。InitialSpec→RoutedSpec→ExpertSpec→FinalSpec 由实际 SequentialDerivation 组合；全称正确性、每个 InitialSpec 的非空洞性和独立可满足性分别证明。未将数学中间数组注入实际交接。

## 核验与统计

冻结整合 stage380 与 stage398 均已通过，全项目可见定理依赖只允许标准三公理。公开全量隔离回归已通过（2026-12-03T19:46:32.517778+00:00）。已验收新增三个实际 Kernel；组合证书另列，不重复计数。当前正式统计为 8 个实际 Kernel、论文应用 5/7 类。

## 仍未认证

完整 PTX ISA/论文模型语义对应、作者源码对应、IEEE 舍入误差、GPU/编译器正确性、UB-freedom、一般终止性仍未认证。Ampere 原 Pre 的诊断结论保留，Hopper 闭环待完成。本次成功不降低完整论文复现要求。

完整公开快照回归通过于 2026-12-03T19:46:32.517778+00:00。包含源码审计、完整构建、全新源码导出、所有既有核心证明/测试、四个 MoE 目录全部证明和 Ampere 原诊断；每阶段上限 1800 秒。所有可见项目定理经枚举审计仅依赖标准三公理。
