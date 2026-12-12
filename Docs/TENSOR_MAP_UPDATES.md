# Tensor-map 的设备端地址更新

本页说明当前 `.tile.global_address.b1024.b64` 的实现和接入边界。依据为固定 [PTX9.4 §9.7.10.29](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-tensormap-replace)；自然对齐使用 §6.4.1 的访问大小规则。它是后续可变描述符历史所需的实际更新指令，不是完整跨启动 TMA 证书。

## 文件与调用顺序

| 文件 | 内容 |
| --- | --- |
| [TensorMapReplace](../Common/PTX/Semantics/TensorMapReplace.lean) | 指令操作数、完整128B载荷、目的空间检查、字段更新和实际事件生成。 |
| [ByteGraph](../Common/PTX/MemoryModel/ByteGraph.lean) | 完整128B对象的准备形状检查；实际执行生成普通弱 load/store 两个操作，保留 `isRMW` 的原子/归约分类。 |
| [Unified](../Common/PTX/Execution/Unified.lean)、[RegisterAccess](../Common/PTX/Execution/RegisterAccess.lean)、[Admission](../Common/PTX/Syntax/Admission.lean) | 同一公共 step 的 dispatch、地址/替换值的寄存器读取和指令形式准入。 |
| [前端解码](../Frontend/TensorMapReplace.lean)、[Memory](../Frontend/Memory.lean)、[ModuleFeatures](../Frontend/ModuleFeatures.lean)、[ProtocolRegisterTypes](../Frontend/ProtocolRegisterTypes.lean) | 严格解码并接入 whole-entry 的版本/目标/寄存器类型检查。 |
| [TensorMapReplaceDataRules](../Common/Proof/Execution/State/TensorMapReplaceDataRules.lean) | 成功执行的数据来源及逆向构造、字段保持、真实字节载荷和精确状态变化。 |
| [TensorMapReplaceEventRules](../Common/Proof/Execution/State/TensorMapReplaceEventRules.lean) | 公共访存合法性/分配映射、事件所属启动、前缀保持和不产生额外 proxy fence。 |
| [TensorMapReplaceFacetRules](../Common/Proof/Execution/State/TensorMapReplaceFacetRules.lean) | 实际双事件、内部 phase 程序序，以及在原适用保护下使用原因果法则排除后续写源。 |
| [源准入回归](../Tests/Frontend/TensorMapReplace.lean) | 正确字段/空间/类型、未知限定符拒绝，以及实际模块解码的版本/目标门限。 |

## 一条指令发生什么

支持的源形式为：

```ptx
tensormap.replace.tile.global_address.global.b1024.b64 [addr], new_val;
tensormap.replace.tile.global_address.shared::cta.b1024.b64 [addr], new_val;
tensormap.replace.tile.global_address.b1024.b64 [addr], new_val;
```

省略空间时使用 generic 地址解析。解释器依次读取实际地址和64位替换操作数、取得旧的类型化描述符，再通过原公共 `makeMemoryAccess` 检查整个128B范围的地址解析、自然对齐、越界和分配映射。目的地必须是当前设备 global 或本 CTA shared；constant、入口参数和不可写的参数别名均拒绝。

```lean
def TensorMapReplaceData.updated (data : TensorMapReplaceData) : TensorMap2D :=
  { data.old with base := data.newBase }

def TensorMapReplaceData.readOperation (data : TensorMapReplaceData) (thread : ThreadId) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread, .load, ⟨.weak, none, .generic⟩, some data.read, none⟩

def TensorMapReplaceData.writeOperation (data : TensorMapReplaceData) (thread : ThreadId) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread, .store, ⟨.weak, none, .generic⟩, none, some data.write⟩

```

旧描述符是普通可变存储的一次 Oracle 读取，受同一候选图的公共读源和值约束限制；固定 host 入口参数仍由原接口直接读取。成功时恰好消费一次普通读取 query，追加两个分别保留完整128B足迹的真实程序事件：读取为 slot/phase 0/0，写入为1/1；同一动态指令中的 phase 明确给出读先于写，并推进 PC 和动态指令计数。寄存器、状态及已有事件前缀保持。失败不会提交新状态或事件。

`updated_fields` 对所有旧描述符和64位新地址证明：只改变 base，保留元素类型、宽高、pitch、box 尺寸、步长和 swizzle。更新本身不要求新地址满足后续 TMA 的对齐/有效性，也不替调用者修正它；TMA 消费者继续执行原有检查。

## 128B 访问和原子性

规范把 replace 定义为整个1024-bit opaque对象上的弱内存操作。模型因此保留整个128B的读写足迹，并使用128B自然对齐；TMA 的64B描述符读取对齐是另一条指令的要求。

实际读取和写入各自使用独立操作编号，均不满足公共 `isRMW`；两个弱访问不产生不可分割保证，不能借用 `RMWAtomicity` 或 Observation 中的原子 RMW 中转规则。`TensorMapReplaceData.operation` 仅用于准备阶段的整对象形状检查，不作为图中的执行事件。更新也不隐含 release、acquire、proxy fence 或 TMA 完成。

通信分量到操作编号的投影保持原定义。描述符更新的读、写编号不同，其 read→write 的 from-read 边不会被内部 RMW 投影隐藏；原子/归约 RMW 的内部边分类以及准备形状上的一般关系定理见 [通信说明](COMMUNICATION_CORRESPONDENCE.md)。

## 旧宽度推导的适用范围

当前其他已表示写事件的分量不超过16B；replace 带来128B写入。原来据此前提推导的“统一大小冲突不涉及 tensormap”不能用于含 replace 的任意程序。

[UnifiedMemoryWidthRules](../Common/Proof/Execution/State/UnifiedMemoryWidthRules.lean) 现在显式使用 `ProgramReadOnlyTensorMaps`，检查程序没有 replace 指令；线程/Observer 图和依赖它的操作级 race/taint 投影保持同一适用范围。这是共享证明的程序分类，不加入 Kernel Pre、`CandidateConstraints` 或 `Consistent`。公共22项约束、逐字节 cause、mixed-size/taint保护及既有异步协议均保留。涉及可变描述符的证明必须直接处理其真实128B写入和范围受限发布。

## 已接入与未完成

当前源桥接显式支持 PTX8.3及以后、`sm_90a` 的 global-address 字段。generic、global、shared::cta 三种地址形式接入同一后端；其他字段、rank、ordinal、enum、目标架构及未知限定符明确报错。此边界不表示规范只支持这些形式。

128B符号载荷承载完整类型化 `TensorMap2D`，没有声称重建 CUDA Driver 的原生 opaque 位编码。[TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md) 已从两份真实 PTX 和公共 run 构造更新/发布/消费的同一共同历史，并证明一个共同见证满足全部22项 CandidateConstraints 及同一历史 Complete。所有读字节均有实际 W0 或先行写源；mixed-size/taint 保护和非传递 cause 保持。源/资源准入、真实输入交接、终端对齐和通用源能力已连接为同一 Consistent/Complete 联合非空洞性。原inputImage下任意Consistent/Complete候选的描述符未taint、整体noMixed及无条件新鲜度已证明；完整功能输出已证明；其他字段/模式和原生编码仍待完成。顺序流的 StreamControlPlan 采用任意成功公共TMA调用的源协议能力，允许已表示的参数/constant/global来源；该能力由同一解释器的真实 guard 和事件构造推导，不能由一个选定Oracle代替。单启动沿用原 [KernelAdmitted](../Common/PTX/Syntax/Admission.lean) 的几何、指令形式与地址窗口检查，以及公共22项约束；它没有单独的 entry-only 门限。该例已通过最终 Consistent/Complete；原inputImage下任意Consistent/Complete候选的无条件新鲜度已证明；完整功能输出已证明；硬件证书不在当前模型认证范围。

检查范围以 [validation.json](../validation.json) 和源码绑定证据为准。全称 Kernel 证书、组件定理和严格源准入各自说明其范围，不能替代完整论文模型验收。

任意候选来源证明还覆盖完整生产者：实际固定参数推出唯一更新地址和新基址，而旧对象仍由普通 Oracle 读取；任意完整候选的全部线程状态和事件可归约到其未知旧对象的五步运行。消费者从真实成功调用推导固定坐标、共享基址和 barrier，真实描述符读与 complete-tx 保留同一未知 map，字节数尚未预设为16。两侧结论都是原内存法则之前的执行来源性质，不代替全局 mixed-size/taint 适用性及新鲜度证明。见 [来源模块导读](../Tests/Execution/TensorMapHistory/README.md)。

## 内部读写顺序与原内存法则

整个任意完整消费者的源事件正规形由 [ConsumerCandidateSourceProof](../Tests/Execution/TensorMapHistory/ConsumerCandidateSourceProof.lean) 提取，真实失败轮询、成功等待、共享读、失效和退出均来自同一实际运行。

[TensorMapReplaceFacetRules](../Common/Proof/Execution/State/TensorMapReplaceFacetRules.lean) 从成功求值提取两个实际事件和明确的 phase 顺序，不靠列表编号建立语义边。`replacement_facets_reject_later_write` 在同一实际图的原 `CandidateConstraints` 及原 noMixed 适用条件下，用同地址 generic-proxy 可见性与原 `CausalityReadBeforeWrite` 排除读取后续写入作为旧对象来源。没有添加 NTA、原子保证、期望 Oracle 或 Kernel Pre。

[PublicationProof](../Tests/Execution/TensorMapHistory/PublicationProof.lean) 将该排除结论逐字节连接实际生产者，同时保留真实写入→release→API→acquire→TMA 描述符读取的128B发布路径。该共同历史的全部22项、源/资源/输入准入和同一 Consistent/Complete 联合见证均使用这两个真实读写事件。

[ReplacementSelfSourceProof](../Tests/Execution/TensorMapHistory/ReplacementSelfSourceProof.lean) 保留必要的表示边界：若将准备形状的两个分量压到同一弱操作编号，11项内存法则和 noMixed 仍可能允许自身写源。此压缩字节图不是解释器生成的执行，也不是完整 Consistent 反例；它说明不能以该投影代替真实双事件。

任意完整候选的两次描述符读取已证明未taint；原全局noMixed已从同一完整历史的所有实际访问推出，因而原inputImage下的旧/新对象已无条件恢复。实际传输预算、完成阶段/生命周期和shared字节cause均来自原协议；未增加Pre、Oracle或内存保护。最终数据值、实际R1/R2和全部已分配global输出已证明；原生位编码和完整ISA对应仍未认证。

## 任意候选的实际写入来源

[ArbitraryWriteSourceProof](../Tests/Execution/TensorMapHistory/ArbitraryWriteSourceProof.lean)已连接任意完整生产者/消费者到同一真实 stream 图：所有 global 写入来自生产者固定128B对象更新，实际历史索引为5；消费者只产生本CTA的shared TMA写入。固定位置来自公共run和原programPoints唯一性，未选定rf/co、Oracle描述符或Observer输出。该来源清单已接入整体noMixed及原inputImage下的无条件描述符新鲜度证明；该历史完整数据值/输出已证明。证明、适用条件和逐文件作用见[该目录说明](../Tests/Execution/TensorMapHistory/README.md#任意完整历史的写入来源)。


[任意历史的描述符读取](../Tests/Execution/TensorMapHistory/README.md#任意候选的描述符读取)从真实布局、唯一物理写入、内部po和完整128B定向发布推出两次读取未taint。原noMixed适用条件现已在同一原22项见证下从全部实际global/shared/API/Observer情况推出，因此原inputImage下旧/新对象的恢复不再需要额外条件。TMA数据值、实际R1/R2及全部已分配global输出均已证明。


[任意历史的控制匹配来源](../Tests/Execution/TensorMapHistory/README.md#任意候选的控制匹配来源)已连接原run的全部初始化/到达/未知字节数complete-tx/任意有限失败轮询/成功wait/失效事件，与同一原Consistent见证的实际对象历史和apply状态转移。对象仅为真实shared6:128，匹配历史是源控制投影的排列，其他对象历史为空；没有固定异步完成位置或phase。实际map.transferBytes=16及完成先于成功等待已由原协议推出；实际完成可见性与整体noMixed已接入，最终数据值、实际R1/R2和全部已分配global输出均已证明，未新增程序、Observer输出/存在性证明或修改原协议。


[实际控制预算](../Tests/Execution/TensorMapHistory/README.md#从实际协议推出完成预算)已从同一原匹配见证、programOrder、真实等待区间和有符号计数转移，推出所有实际complete-tx及其中map的传输量为16B，且完成先于成功等待。完成先于或后于arrive两种顺序均保留，不新增Pre/期望Oracle/noMixed条件，不改变原协议。实际完成观察、共同生命周期和shared读写cause已接入；整体noMixed现已由全部global/shared/API/Observer情况推出，该实际历史的端到端功能输出已证明；完整论文模型仍未认证。


[实际完成观察与 shared 竞争](../Tests/Execution/TensorMapHistory/README.md#任意候选的完成观察与-shared-竞争)已在任意完整候选、同一原22项见证下接入：完成 primary/成功 wait phase及共同生命周期、真实 issue 来源、release.cluster/acquire 作用域、全部 shared 写入的完成 acquire、全部 shared load 的后继 po，以及同物理字节的非传递 bulk-completion cause。实际 shared 读写无 race；写写由同一次实际 map 的宽度/自然对齐推出 uniform size。因此 shared 分配的 race 适用义务已完成。global/API/Observer 全部竞争情况及整体noMixed现已接入；TMA输入值、实际R1/R2及全部已分配global输出均已证明。没有新增程序、Observer/存在性见证、Pre 或模型约束。

[整体内存保护与无条件新鲜度](../Tests/Execution/TensorMapHistory/README.md#整体内存保护与无条件新鲜度)已覆盖任意完整两阶段历史：global读取清单包括生产者/消费者完整描述符、真实TMA数据读取及两个实际Observer域；真实API完成排除数据/Observer读写race，描述符128B访问保持uniform，shared竞争由实际完成协议及同一次map的宽度/对齐处理。所有真实写字节仅落在descriptor或消费者shared分配，因而整体原noMixedSizeRace成立。原inputImage加原Consistent/Complete即可在同一见证中恢复oldMap/newMap；没有新增Pre、内存保护或期望Oracle。该历史最终数据值、实际R1/R2及全部已分配global输出已证明；其他必要模型/ISA与原生接口对应仍未完成。


[可变描述符历史的完整功能证明](../Tests/Execution/TensorMapHistory/README.md#完整功能正确性与原有见证复用)已闭环：原inputImage的任意两个64位输入、任意原Consistent/Complete实际历史，都推出消费者全部实际线程的R1/R2及最终M全部160个已分配global字节的正确值。证明保留实际Oracle/有限失败轮询/完整Observer域，使用同一原22项见证；TMA输入从同一W0推出，真实数据效果、完成cause、shared读取、整数编码注入性和实际终端Observer逐步连接。既有完整Consistent/Complete候选直接复用于逐输入联合非空洞性，没有新增测试程序、Oracle/Observer候选、Pre或模型约束。该具体历史的完整功能证书不代表通用PTX模型、全部ISA形式、其他描述符字段或原生opaque编码已经完成。
