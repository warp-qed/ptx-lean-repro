# 异步基础排序的独立对照

本文核对固定 [PTX9.4 §8.9.1.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#ordering-of-memory-operations) 与 [§9.7.10.28.3](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async) 的三个异步排序分支，并连接论文 [§3.5](https://arxiv.org/html/2611.04447v1#S3.SS5) 的复制身份与完成建模。当前检查范围见 [async-ordering-check.json](../References/async-ordering-check.json)。

## 文件与阅读顺序

| 文件 | 作用 |
| --- | --- |
| [AsyncMemoryOrderingSpecification](../Common/Proof/Correspondence/AsyncMemoryOrderingSpecification.lean) | 从真实issue、异步memory、commit和wait事件直接定义独立条件；使用有限集合计数，不调用原issue/effect/group排序谓词。 |
| [AsyncMemoryOrderingCorrespondence](../Common/Proof/Correspondence/AsyncMemoryOrderingCorrespondence.lean) | 比较真实事件解码、同一复制身份、issue→data及同一cp.async的read→write；把原身份所有权约束接到独立表达。 |
| [AsyncGroupOrderingCorrespondence](../Common/Proof/Correspondence/AsyncGroupOrderingCorrespondence.lean) | 比较真实commit、首个后续commit、全部已提交组的数量，以及full/read-only完成条件。 |
| [AsyncOrderingContextRules](../Common/Proof/Correspondence/AsyncOrderingContextRules.lean) | 比较实际base闭包，并在同一single/stream见证下复用；保留真实API/output-cut和原WGMMA fence分支。 |
| [AsyncGroups](../Common/PTX/MemoryModel/Protocols/AsyncGroups.lean)、[CopyOrdering](../Common/PTX/MemoryModel/Protocols/CopyOrdering.lean) | 当前公共模型中的原身份、组及复制内部排序定义；本次对照不修改这些运行和约束。 |

## 三个独立条件

独立表达先读取实际issue的program point及record，再读取对应asynchronous memory事件中的issuer、动态instruction、agent、slot和operation。身份的issuer/instruction必须等于实际issue的线程/动态指令；该条件由原CandidateConstraints.asyncIdentities提供。事件列表的编号只用于查找，不提供线程顺序。

1. **Issue→data。** 两事件属于同一真实异步身份，目标确为memory事件，issue的completion family不是WGMMA。该分支保留普通复制的issue排序；WGMMA继续使用原专门fence规则。
2. **同一cp.async内部read→write。** 两个不同memory事件属于同一group.copy issue，前者有实际read facet、后者有实际write facet。不同复制的效果不会因此得到直接内部边；其他wait/barrier/通信仍可能使它们有序。
3. **组完成→wait。** issue由其后第一个同family commit提交，该commit在真实po中早于wait。设本组commit之前共有c个commit，wait之前共有w个，允许最近N组pending，则完成条件为c+N<w。full wait接受该issue的全部memory效果；read-only wait只接受有read facet的效果。

`ISACommittedBefore` 用有限事件索引集合的card计数，原`commitsBefore`用List.range/filter的length计数。Lean证明对任意实际图和family二者相同；首个commit也由真实event kind与po独立比较。空组的commit仍参与组编号，未提交issue不能因wait获得完成边。这里没有枚举固定执行或把期望组号作为假设。

## 接到统一模型

`async_issue_data_iff_specification`、`copy_read_write_iff_specification`和`group_completion_iff_specification`在同一图/事件编号上双向比较上述条件。除原异步身份所有权外，不增加Pre、Oracle、Complete或输出前提。

`copy_base_iff_raw_async_order` 将三个分支接到原copy-aware基础闭包。普通同步、copy acquire/release及mbarrier phase关系沿用原表达。`wgmma_base_eq_raw_async_order`继续保留原WGMMA proxy-fence生成边；它没有证明这条独立分支与硬件的全部对应，也不把普通issue排序用于WGMMA。

`CandidateConstraints.async_base_correspondence`及`Consistent.raw_async_ordering`连接**同一个**统一见证。single保留原base；stream还保留真实apiSW和逻辑outputCutSW的原外层闭包。一个见证同时处理所有事件对。逐字节proxy cause继续由原公式计算，不因base传递闭包的比较而被闭包化；非memory的异步对象控制也不进入issue→data分支。

## 本次完成与剩余范围

本次完成三个排序分支的独立事件/组计数表达及single/stream统一接入。指令运行、全部22项约束、原Kernel PTX/Pre/Post和既有异步协议保持；没有新增异步测试程序、Observer证明或存在性见证。

[访问粒度](ACCESS_GRANULARITY.md)中的cp.async、weak bulk、TMA和矩阵读取分解仍需逐指令审核。排序对应不证明任意拆分/合并事件保留rf/co、race/taint或全局mixed-size保护，也不代替普通同步、mbarrier、WGMMA fence的完整独立规范对应。完整论文/ISA/硬件认证标志仍为false。
