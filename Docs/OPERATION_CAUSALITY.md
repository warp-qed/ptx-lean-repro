# 操作地址表达与当前完整因果关系

固定 [PTX ISA9.4 §8.9.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#causality-order) 将 causality 写成 proxy-preserved base，或 Observation 前缀加该关系；最终 causality 不因此成为传递关系。双向 proxy/alias 路径结构另参考固定 [NVlabs/mixedproxy](https://github.com/NVlabs/mixedproxy/blob/0807da29ac98d86a44179a65d430b78532e662b5/alloy/ptx.als)。这些来源与现有完成协议的逐项核对仍有未完成项，不能把下面的表达对应直接称为完整 ISA 认证。

## 为什么需要这一层

ByteUnionCause 只说“存在某个物理字节上的 cause”，不能独立解释该操作对为什么有次序。本层定义中不调用字节 cause、ByteUnionCause 或运行层的字节 *Cause 分支，而是列出真实虚拟地址、proxy、fence、scope、alias、wait 和协议匹配条件。

[OperationProxyAddressSpecification](../Common/Proof/Correspondence/OperationProxyAddressSpecification.lean)用实际访存分量包含的虚拟地址定义 OperationAccesses。两端地址通过同一 layout 的物理别名联系；没有要求 layout 单射。源端和目的端 fence 条件直接检查实际事件与虚拟地址覆盖，再列出九类双向/alias 路径。与原字节 bridge 的双向对应使用真实运行可推导的 fence 合法性与操作合法性，未增加 Kernel Pre。

## 完整现有路径

[OperationCausalitySpecification](../Common/Proof/Correspondence/OperationCausalitySpecification.lean)的 OperationPreservedRoute 包含：

| 路线 | 保留的条件 |
| --- | --- |
| 双向 proxy/alias | 实际源/目的 fence、CTA、虚拟地址及 alias 路径 |
| 方向性 generic→tensormap | release/acquire、双方作用域、实际128B范围、通信与 alias 条件 |
| API | 原 completionSW、前后可选 base 路径及目的端 tensormap 例外 |
| bulk mbarrier | 同一数据的 acquiring completion、proxy 与 CTA 条件 |
| bulk group | 实际 wait、family、group completion 与可见来源种类 |
| cp.async mbarrier | 原 acquiring completion 与 generic 路径 |
| bulk→WGMMA | 真实 WGMMA 输入、完成与本地 CTA 或显式目的 fence |
| cp.async→WGMMA | 原完成及显式 generic→async fence |
| WGMMA group | 真实输入 read、full wait、group completion 与后续 generic 路径 |
| descriptor completion | 原描述符 acquiring completion 与后续 generic 复用路径 |

在真实访问地址及其物理别名条件之外，最终表达为：

~~~text
OperationCausalitySpecification x y =
  OperationPreservedBase x y
  ∨ ∃z, Observation x z ∧ OperationPreservedBase z y
~~~

全部现有完成路线都在该表达中，没有因为只比较普通访存而省略异步路径，也没有把方向性 relay 或隐式完成加入全局 base 闭包。

operation_causality_projection_iff 证明：对操作合法且实际 fence 记录合法的图，该表达与当前完整 wgmmaAwareCause 的操作投影双向等价。任意实际 ObservedExecution 自动给出这些前提，见 [ActualOperationCausalityCorrespondence](../Common/Proof/Correspondence/ActualOperationCausalityCorrespondence.lean) 的 graph_operation_causality_iff；不要求 Pre、Consistent、Complete、正确 Oracle 或某个指令子集。

## 内存约束如何连接

[OperationAddressMemorySpecification](../Common/Proof/Correspondence/OperationAddressMemorySpecification.lean)用上述操作因果关系直接定义 race、两类 taint、读源、读值及 coherence-race 比较谓词。它们是审核用表达，不构成另一套运行 Consistent。

对不含描述符更新的程序，通用事件宽度排除统一大小冲突中的 tensor-map 端点，从而双向比较统一大小 race 与两类 taint；共享定理显式携带 `ProgramReadOnlyTensorMaps`。128B弱描述符更新不满足这个宽度前提，相关投影不对含更新的任意程序自动成立。实际更新语义和当前边界见 [TENSOR_MAP_UPDATES](TENSOR_MAP_UPDATES.md)。读源、读值、coherence-race 三项的联合比较保留原 noMixedSizeRace 条件，以及同一 rf/co 与协议见证。CandidateConstraints.address_operation_read_value_coherence 和 Consistent.address_operation_read_value_coherence 将结果连接同一已接受候选，不新增规约假设。

## 尚未完成的内容

原字节 noMixedSizeRace 蕴含 AddressNoMixedSizeRaceSpecification 已证明，逆向尚未证明。不能把该单向结论当作两种适用保护等价，也不能据此更换原公共约束。

这里认证的是现有完整模型的操作地址表达与字节投影之间的对应。基本同步/完成协议、方向性发布和 alias 条件与全部 ISA 规则的独立对应，以及其余内存公理的联合行为包含关系仍需审核。没有声称作者源码同一、全部 PTX 形式完成或完整硬件语义认证。

公共解释器与准入已增加显式描述符更新；22项约束、原10个 Kernel 的 PTX/Pre/Post、实际 MoE 组合及既有异步语义保持。验证状态见 [validation.json](../validation.json)。

[保留字节覆盖的整组内存表达](ADDRESS_INDEXED_MEMORY.md)已将当前 cause、任意大小 race、两类 taint、原 mixed-size 保护及全部11项 memory 字段与虚拟地址/协议路径双向对应，并连接同一 CandidateConstraints/Consistent 见证。这里保留指定字节的范围信息；任意字节操作投影的保护逆向仍未认证。五个不依赖 cause 的字段原样复用，基本协议/字段与完整ISA的独立对应仍需审核；没有修改运行约束或 Pre。
