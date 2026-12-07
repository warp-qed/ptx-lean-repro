# MoE 三阶段实际 Kernel 组合

依次运行 MoERouting、MoEExperts、MoECombine：根据两个分数选路，两个专家分别计算所选内积或写 0，最后逐元素合并。最终输出对应每个 token 所选专家的矩阵乘结果。

StageBindingsProof.lean 绑定三个实际 PTX 程序、几何配置、公共内存环境及各自私有参数区。每次阶段启动都使用固定 host 参数字节；普通全局内存读取保留公共 Oracle/内存约束。没有参数 Oracle 头部或兼容模式。

实际交接为：前一阶段的 observe 作为下一阶段的全局输入，下一阶段只初始化其私有 ABI 区。三个 ABI 的有效数据分别为 28、60、32 字节，参数区与全局 arena 区分开。

证明顺序：

1. Arena、Configuration、StageSpecifications 定义真实共享 arena、启动条件和初始/中间/最终数学规约。
2. StageBindings 和 HandoffRules 证明实际三阶段计划、全局地址兼容与私有参数初始化。
3. RoutingPre/RoutingContract 从初始规约建立实际路由 Kernel 的原始 Pre，并用其 Post 与 frame 建立 RoutedSpec。
4. ExpertsContract 从实际路由 observe 建立专家 Kernel 的原始 Pre，并由其 Post 与 frame 建立 ExpertSpec。
5. CombineContract 从实际专家 observe 建立合并 Kernel 的原始 Pre，推出 FinalSpec。
6. Proof.lean 将三个已检查的实际阶段契约组成 SequentialDerivation，得到全称正确性、逐 Pre 联合非空洞性和联合定理。
7. PreSatisfiabilityProof 给出初始规约与完整三阶段执行的实例；Certificate.lean 检查核心定理的公理依赖。

[本轮检查记录](../../References/moepipeline-direct-parameter-check.json)保存实际结论和传递源码哈希。此结果不增加 Kernel 数量；当前单流顺序模型要求TMA阶段证明全称固定入口描述符协议；可变global描述符跨启动缓存历史仍不受支持。HopperMatmulParam独立按值描述符变体已完成模型内证明；完整论文模型、作者源码和完整应用范围对应仍未完成。

公共交接先识别本次launch的入口参数物理字节，再交接持久global字节；入口参数的global别名不会覆盖本次host初值。HandoffRulesProof从既有memory布局推出参数allocation3与arena缓冲区分离，并接回原三阶段契约；没有增加Kernel Pre。此修正不意味着tensormap跨launch协议已支持。
