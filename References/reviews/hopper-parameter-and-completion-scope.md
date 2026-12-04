# Hopper 参数恢复与完成 scope 的证明边界

当前代码仍使用原始 PTX、原始 Pre/Post、原始全局 noMixed guard 和同一张图上的22项 CandidateConstraints；此处没有修改执行语义或准入条件。

## 已证明的实际路径性质

WriteSpaceBase/Entry/Loop/OutputProof覆盖入口参数读取、初始化、所有TMA、WGMMA、任意有限轮询、循环refill、输出和ret。实际Complete路径只写global/shared。公共WgmmaReadOnlyRules只描述所有WGMMA共有的“新增内存事件没有write facet”，不包含本例的矩阵、地址或目标值。

本例layout将ABI字节映射至allocation3，而global/shared写入均无法映射至该allocation。因此参数区无写入，参数读取不被taint。这些结论不假设Oracle读到正确值，也不要求先启用内存公理。

ParameterReadGraphProof定位真实四个ld.param及每个byte的映射。ParameterValueProof在同一见证的EnabledMemoryLaws明确前提下，使用source/value约束及原Pre初始化恢复MapA、MapB、C、T。ParameterPrefixValueProof将其传回真实解释器入口；OriginalPreWaitPhaseProof据原Pre的T≥2和16T≤2^31取得实际T范围，接到已有每轮wait phase=floor(g/2)结果。

## 尚未闭合的义务

当前没有从原Pre与Consistent推出全局noMixed，也没有无条件启用原本受guard限制的内存规律。条件化参数恢复不能计作完整矩阵证明。逐copy的implicit complete-tx所属phase、数据可见性/reuse、TMA/WGMMA真实输入值、矩阵Post及逐Pre同图一致完整见证仍未完成。

ArrivalWaitPhaseOrderProof与SourceBarrierSynchronizationProof证明真实匹配phase下的源release/acquire同步及CTA scope。TmaCompletionScopeProof用实际issue身份归属证明自身complete-tx的release.cluster覆盖wait的acquire.cta；它不证明该copy已经处于消费者观察的phase，也不向BC添加issue→implicit complete-tx边。

## 原始资料中的范围区别

[论文v1 §3.3](https://arxiv.org/html/2611.04447v1)描述带全局mixed-size-race guard的读值及内存约束，并给出launch条件下的模型正确性表述；其§5.3另说明真实PTX应用依赖ISA级无UB、编译器及硬件。作者[博客的验证范围与Undefined Behavior段落](https://sf-tensor.com/engineering/formalizing-ptx)明确将结果描述为consistent、complete且UB-free的执行，并将UB-freedom列为外部假设。二者不能据名称相同就视为完全相同的定理域。当前复现没有借此增加UBFree/Oracle/noMixed的Pre字段；已有原Pre反例诊断仍保留，且不被称为作者原实现的反例。

[NVIDIA固定版本PTX ISA9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)的§9.7.15.16.6–6.2用当前phase跟踪transaction完成；§8.9.1.1明确区分自身异步数据与隐式complete-tx控制的排序。scope、来源身份、byte count、实际phase及数据可见性是不同的证明义务，不能互相替代。

上述范围核对没有构成PTX语义充分性认证，完整论文复现仍未完成。
