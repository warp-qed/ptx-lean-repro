# Hopper 固定入口参数与完成 scope 的证明边界

当前代码仍使用原始 PTX、原始 Pre/Post、原始全局 noMixed guard 和同一张图上的22项 CandidateConstraints；入口 ld.param 直接解码固定启动参数，其余读值、内存规则及准入条件保持不变。

## 已证明的实际路径性质

WriteSpaceBase/Entry/Loop/OutputProof覆盖入口参数读取、初始化、所有TMA、WGMMA、任意有限轮询、循环refill、输出和ret。实际Complete路径只写global/shared。公共WgmmaReadOnlyRules只描述所有WGMMA共有的“新增内存事件没有write facet”，不包含本例的矩阵、地址或目标值。

本例layout将ABI字节映射至allocation3，而global/shared写入均无法映射至该allocation。因此参数区无写入，参数读取不被taint。这些结论不假设Oracle读到正确值，也不要求先启用内存公理。

ParameterFoundationProof 构造唯一的固定参数镜像与 ParameterArgument；DirectParameterProof 证明四次实际 ld.param 对任意数据 Oracle 均返回 MapA、MapB、C、T，不消费查询编号。ParameterReadGraphProof 保留对应的真实读事件和逐 byte 映射。ParameterValueProof 仅保留原 Pre 的参数字节条件；ParameterPrefixValueProof 直接得到真实入口寄存器值，无需 Pre、Complete、Consistent 或 EnabledMemoryLaws。OriginalPreWaitPhaseProof 据原 Pre 的 T≥2 和16T≤2^31取得实际 T 范围，接到已有每轮 wait phase=floor(g/2)结果。

## 尚未闭合的义务

NoMixedProof 已从原Pre和实际Complete推出全局noMixed；candidate_memory_laws_of_pre 因而启用同一候选的内存公理。该guard不是新增Pre条件。固定参数读取与这一guard证明仍不等于完整矩阵证明。逐copy的implicit complete-tx所属phase、数据可见性/reuse、WGMMA共享输入值、矩阵Post及逐Pre同图一致完整见证仍未完成。

ArrivalWaitPhaseOrderProof与SourceBarrierSynchronizationProof证明真实匹配phase下的源release/acquire同步及CTA scope。TmaCompletionScopeProof用实际issue身份归属证明自身complete-tx的release.cluster覆盖wait的acquire.cta；它不证明该copy已经处于消费者观察的phase，也不向BC添加issue→implicit complete-tx边。

## 原始资料中的范围区别

[论文v1 §3.3](https://arxiv.org/html/2611.04447v1)描述带全局mixed-size-race guard的读值及内存约束，并给出launch条件下的模型正确性表述；其§5.3另说明真实PTX应用依赖ISA级无UB、编译器及硬件。作者[博客的验证范围与Undefined Behavior段落](https://sf-tensor.com/engineering/formalizing-ptx)明确将结果描述为consistent、complete且UB-free的执行，并将UB-freedom列为外部假设。二者不能据名称相同就视为完全相同的定理域。当前复现没有借此增加UBFree/Oracle/noMixed的Pre字段；已有原Pre反例诊断仍保留，且不被称为作者原实现的反例。

[NVIDIA固定版本PTX ISA9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)的§9.7.15.16.6–6.2用当前phase跟踪transaction完成；§8.9.1.1明确区分自身异步数据与隐式complete-tx控制的排序。scope、来源身份、byte count、实际phase及数据可见性是不同的证明义务，不能互相替代。

上述范围核对没有构成PTX语义充分性认证，完整论文复现仍未完成。

参数迁移的编译结果按当前检查记录判断；直接参数前缀已通过，当前 Hopper 部分证明入口及全部相关模块已重检通过。原 Post 与逐 Pre 联合见证尚未闭合。


## 实际源程序与阶段连接的当前界限

AllSourceMatrixDataProof 已把每次启用回填的矩阵字节连接到同一实际循环日志的 DescriptorRegisters 与 counter 不变量。WgmmaGraphRegisterSafetyProof 已证明实际匹配组的寄存器安全；shared 输入未污染性仍未完成。

SourceWaitPhaseUniquenessProof 已证明全部实际成功等待选定 floor(counter/2)。TmaCompletionHistoryProof 恢复每个自身 complete-tx 的历史位置和 active.primary，但尚未把该 primary 绑定到 copy 所属 slice。TmaAcquiringCompletionProof 仅证明在此对应关系得到证明后，原有协议可以给出 acquiring completion；没有加入新的约束或把阶段匹配升为前置条件。

现阶段需要区分两个问题：一是能否从现有通用构造约束推出逐 copy 阶段归属，二是对复用缓冲的 async-proxy 读写是否已经包含全部必要可见性路径。正在核查这两项实际端到端依赖；尚未构造新 ABI 的完整 Consistent 反例，也尚未据此修改公共语义。不得把旧全局描述符版本的已证反例转述为本变体的反例。
