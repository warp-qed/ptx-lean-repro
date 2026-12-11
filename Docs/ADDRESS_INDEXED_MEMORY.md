# 保留字节覆盖的完整内存表达对应

操作因果的[任意字节投影](OPERATION_CAUSALITY.md)表示“存在某个字节使这对操作有因果关系”。核对范围受限 fence 或部分重叠访问时，还需要记录究竟是哪一个字节。当前按字节索引的表达保留这一信息，并比较原 mixed-size 保护和全部11项内存条款。

## 地址与范围

[AddressIndexedCausalitySpecification](../Common/Proof/Correspondence/AddressIndexedCausalitySpecification.lean)直接使用虚拟访问地址和[全部现有传播路径](../Common/Proof/Correspondence/OperationCausalitySpecification.lean)：

~~~text
PreservedAt byte x y :=
  ∃ ax ay,
    x 实际访问 ax ∧ y 实际访问 ay
    ∧ layout ax = some byte ∧ layout ay = some byte
    ∧ OperationPreservedRoute ax ay x y

CauseAt byte x y :=
  PreservedAt byte x y
  ∨ ∃z, Observation x z ∧ PreservedAt byte z y
~~~

源和目的地址必须映射到同一个指定 byte；方向性 acquire 的128B范围仍在路径条件中逐地址检查。没有把一次 cause 推广到整段访问，也没有加入最终 causality 的传递闭包。

cause_iff_address_indexed_specification 证明每个 byte/x/y 上的双向对应。原有任意字节操作表达恰是对这里 byte 索引的存在量化。两种表达的比较域因此明确：索引表达保留每个字节的覆盖；投影表达只记录至少一个字节上的次序。

## Race、taint 与适用保护

[AddressIndexedMemorySpecification](../Common/Proof/Correspondence/AddressIndexedMemorySpecification.lean)在同一个指定字节上检查 conflict、双向均无 CauseAt 和非 morally strong，再以存在某个这样的字节定义 data race。mixed-size 保护仍为“每对发生 data race 的操作完全重叠”，两类 taint 保留原 uniformSize 条件。

[AddressIndexedMemoryCorrespondence](../Common/Proof/Correspondence/AddressIndexedMemoryCorrespondence.lean)证明原 raceAt、dataRace、两类 taint 和 noMixedSizeRace 与这些表达逐项双向等价。这里不要求访问统一大小、不增加指令子集、Kernel Pre、正确 Oracle 或映射单射。

这没有证明任意字节操作投影的 AddressNoMixedSizeRaceSpecification 与原保护双向等价。该投影的逆向仍未认证；运行模型继续使用原保护。按字节索引的 AddressIndexedNoMixedSizeRaceSpecification 则已与原保护双向对应。

## 全部11项内存条款

比较保留同一执行图、rf/co/po、SC与协议匹配见证：

| 原条款 | 按字节索引的比较 |
| --- | --- |
| ReadSourceLaw | 相同逐字节来源存在性与唯一性，保留原 taint 例外 |
| ValueAgreement | 相同 rf 来源和值，保留原 taint 例外 |
| CoherenceStructure | 原定义原样复用 |
| CoherenceComparability | 原定义原样复用 |
| CoherenceRaceFreedom | 按指定字节上的 race 排除双向 co |
| CoherenceAxiom | 按指定字节上的 cause 约束 write/write 的 co |
| SingleCopyAtomicity | 原定义原样复用 |
| RMWAtomicity | 原定义原样复用 |
| SCPerLocation | 原定义原样复用 |
| CausalityReadBeforeWrite | 按指定字节上的 cause 排除相应 rf |
| CausalityWriteBeforeRead | 按指定字节上的 cause/co 排除更旧来源 |

enabled_memory_iff_address_indexed_specification 联合比较全部字段。memory_axioms_iff_address_indexed_specification 再连同原 mixed-size 保护一起证明整组条件约束的双向对应，没有只比较部分字段或替换为较弱的保护。

## 与统一 Consistent 的关系

[ActualAddressIndexedMemoryCorrespondence](../Common/Proof/Correspondence/ActualAddressIndexedMemoryCorrespondence.lean)从公共解释器的实际运行推导所需 fence 合法性和访存形状，对任意实际 ObservedExecution 提供上述比较。无须额外提供这些条件，也不要求 Complete 或特定 Oracle。

CandidateConstraints.address_indexed_memory 从同一已接受候选的原 memory 字段得到整组地址索引表达，适用保护包含在结果内部。Consistent.address_indexed_memory 保留同一 CandidateConstraints 见证。它们不是第二套解释器、准入或候选合法性定义。

## 验证边界

本结果认证当前完整内存记录的地址索引表达对应。五个不依赖 cause 的数学字段原样复用；各字段与全部 NVIDIA ISA 规则、基本同步/完成协议及访问分解的独立对应仍需审核。因此不能据此宣称完整论文模型或硬件行为包含关系已经认证。

没有修改解释器、准入、22项公共约束、原10个 Kernel 的 PTX/Pre/Post、实际 MoE 组合或已验证异步语义；没有新增异步程序、Observer 输出证明或存在性见证。当前检查记录见 [validation.json](../validation.json)。

[ISA 内存条款核对](ISA_MEMORY_AXIOMS.md)已把PTX9.4 §8.10.3的单拷贝/RMW禁止通信形式及§8.10.5的显式重叠切片循环形式，与原三项字段双向对应，并连接同一 CandidateConstraints/Consistent 见证及原 noMixedSizeRace 保护。端点类型与合法性来自既有约束/实际执行；基础 moral-strength、rf/co 和 communication 编码沿用原语，仍须分别完成其独立审核。

## 单启动和顺序历史共用的 cause 对应

[UnifiedProxyCausalityContextRules](../Common/Proof/Correspondence/UnifiedProxyCausalityContextRules.lean) 将同一个地址索引公式接到 `ExecutionContext.single` 和 `ExecutionContext.stream`。比较使用统一见证实际计算的 `base` 与 `synchronization`，不将顺序历史替换为孤立启动：

```text
实际线程事件 / 顺序历史快照
    → 推导内存形状和 proxy-fence 的真实来源
    → 使用同一 witness 的图、base、synchronization、mbarrier matching
    → 对每个 byte/x/y 比较原 cause 与虚拟地址传播路线
    → 在原 RF 端点条件下接入 split-facet RF/RMW Observation
    → 保留同一候选的全部 MemoryAxioms 和原 mixed-size 适用保护
```

`OperationPreservedRoute` 的十类分支共用一个带同步关系参数的定义；原单启动表达是该定义的默认实例。顺序历史的实际 API 边和逻辑输出 cut 仍按公共模型进入 base / synchronization；没有凭空补同步边，也没有把任意 base 边当作 proxy 可见性。API 分支继续排除目的 tensormap proxy，方向性 fence 仍按实际地址检查范围，alias、CTA、作用域和完成条件均保留。

`ConsistencyWitness.byte_cause_correspondence` 对任意实际上下文和任意见证给出逐字节双向比较，不要求描述符只读或局部 Consistent。`CandidateConstraints.byte_facet_cause_correspondence` 使用同一见证已有的 RF 端点约束替换通信路径。`CandidateConstraints.address_indexed_context_memory` 则通过整个 cause 的点态等价，转移原条件内存记录及全部11项字段，包含原 `noMixedSizeRace` 保护；它没有另行证明这11项字段与所有 ISA 条款的独立对应。

依据为固定 [PTX ISA §8.9.4–8.9.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-consistency-model-ordering-memory-operations)。当前结果补齐比较表达与实际统一上下文的接入；完整异步协议、访问分解和整套 ISA 对应仍需继续审核，不能将局部等价当作完整模型认证。
