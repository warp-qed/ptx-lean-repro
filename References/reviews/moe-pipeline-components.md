# MoE 组件与实际顺序组合

三个实际 Kernel（Routing、Experts、Combine）及 observe 逐阶段交接已在固定参数语义下复核，见[顺序组合审查](moe-sequential-closure.md)。预计算分数、两专家 top-1、线性专家层的独立重建共103条 PTX；论文报告120条，作者源码未取得，不声称逐条相同。

参数 ABI 在各 launch 私有 allocation3 直接解码；Routing/Experts/Combine 分别为28/60/32字节。普通 Route、X、W、E 数据仍由实际 Oracle、事件、同图内存规律恢复。完整循环、越界分支、未选中写零、输出唯一性和 frame 各由本 Kernel 的证明完成。每阶段保留同一公共 Consistent 的全部22项约束。

实际上一阶段 observe 提供下一阶段所有分配的 global 字节；私有 ABI 单独初始化。组合证书包含全称正确性、逐 Pre 的实际 SequentialExecution 及独立 Pre 可满足性，不以注入数学中间数组代替交接。组合不作为额外 Kernel 计数。
