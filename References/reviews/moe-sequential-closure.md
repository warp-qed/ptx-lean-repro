# MoE 三阶段实际执行闭环审查

## 证明对象

本次独立重建三条实际 PTX：MoERouting 20 条、MoEExperts 54 条、MoECombine 29 条。论文描述为两个专家、top-1、线性专家层、三阶段，报告 120 条；未取得作者对应 PTX，不声明源码逐条一致。输入是预计算分数、X、W0/W1；输出为选中专家的线性层结果。

## 公共模型与假设

入口 ld.param 直接读取固定 host 参数镜像；原 Pre/Post、Consistent = KernelAdmitted ∧ ComponentConsistent、全部22项 CandidateConstraints 和异步语义保留。全称定理量化任意数据 Oracle、实际有限执行和有效观察域；存在性证明选择构造用数据 Oracle。实际参数不再依赖 noMixed 或内存公理恢复；普通数据读值仍需原同图内存规律。

## 专家闭环

四类路径包括行越界、列越界、未选中写零、选中专家的 D 次真实循环。实际写仅位于 E0/E1；Route/X/W 读值来自原始内存。点积寄存器不变式和输出唯一写事件连接实际 Observer，得到完整 Post。每个原 Pre 有同一候选上的完整 22 项约束及 Complete 见证。独立 Pre 实例包含越界线程。frame 保持 E0/E1 外全部已分配全局字节。

## 三阶段合同

Config 绑定同一九缓冲区 arena、三条实际 program、三个不同 launch 及实际几何。SequentialStage.input 从上一阶段实际 observe 继承全部已分配全局字节，物理分配 3 仅初始化本阶段私有参数 ABI（28/60/32 字节）。路由合同保留 X/W 并提供实际 Route，专家合同提供实际 E0/E1，组合合同提供最终 Y。InitialSpec→RoutedSpec→ExpertSpec→FinalSpec 由实际 SequentialDerivation 组合；全称正确性、每个 InitialSpec 的非空洞性和独立可满足性分别证明。未将数学中间数组注入实际交接。

## 核验与统计

固定参数语义的三个 Kernel 及实际组合证书见 ../moerouting-direct-parameter-check.json、../moeexperts-direct-parameter-check.json、../moecombine-direct-parameter-check.json 和 ../moepipeline-direct-parameter-check.json。实际公共入口、逐 Pre 联合见证、frame 和 Pre 可满足性已检查，仅使用标准三公理。当前正式统计为9个实际 Kernel、论文应用6/7类；MoE组合不重复计数。全项目源码与既有测试回归已通过（按精确源码哈希复用依赖）。

## 仍未认证

完整 PTX ISA/论文模型语义对应、作者源码对应、IEEE 舍入误差、GPU/编译器正确性、UB-freedom、一般终止性仍未认证。Ampere 原 Pre/Post 已在直接参数版本闭环；Hopper 仍待完成。本次成功不降低完整论文复现要求。
