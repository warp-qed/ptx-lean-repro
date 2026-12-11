# Tensor-map 的设备端地址更新

本页说明当前 `.tile.global_address.b1024.b64` 的实现和接入边界。依据为固定 [PTX9.4 §9.7.10.29](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-tensormap-replace)；自然对齐使用 §6.4.1 的访问大小规则。它是后续可变描述符历史所需的实际更新指令，不是完整跨启动 TMA 证书。

## 文件与调用顺序

| 文件 | 内容 |
| --- | --- |
| [TensorMapReplace](../Common/PTX/Semantics/TensorMapReplace.lean) | 指令操作数、完整128B载荷、目的空间检查、字段更新和实际事件生成。 |
| [ByteGraph](../Common/PTX/MemoryModel/ByteGraph.lean) | 明确的 `tensorMapReplace` 操作种类及合法形状；保留 `isRMW` 的原子/归约分类。 |
| [Unified](../Common/PTX/Execution/Unified.lean)、[RegisterAccess](../Common/PTX/Execution/RegisterAccess.lean)、[Admission](../Common/PTX/Syntax/Admission.lean) | 同一公共 step 的 dispatch、地址/替换值的寄存器读取和指令形式准入。 |
| [前端解码](../Frontend/TensorMapReplace.lean)、[Memory](../Frontend/Memory.lean)、[ModuleFeatures](../Frontend/ModuleFeatures.lean)、[ProtocolRegisterTypes](../Frontend/ProtocolRegisterTypes.lean) | 严格解码并接入 whole-entry 的版本/目标/寄存器类型检查。 |
| [TensorMapReplaceDataRules](../Common/Proof/Execution/State/TensorMapReplaceDataRules.lean) | 成功执行的数据来源及逆向构造、字段保持、真实字节载荷和精确状态变化。 |
| [TensorMapReplaceEventRules](../Common/Proof/Execution/State/TensorMapReplaceEventRules.lean) | 公共访存合法性/分配映射、事件所属启动、前缀保持和不产生额外 proxy fence。 |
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

def TensorMapReplaceData.operation (data : TensorMapReplaceData) (thread : ThreadId) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread, .tensorMapReplace, ⟨.weak, none, .generic⟩,
    some data.read, some data.write⟩
```

旧描述符是普通可变存储的一次 Oracle 读取，受同一候选图的公共读源和值约束限制；固定 host 入口参数仍由原接口直接读取。成功时恰好消费一次普通读取 query，追加一个拥有完整 read/write 分量的真实程序事件，并推进 PC 和动态指令计数。寄存器、状态及已有事件前缀保持。失败不会提交新状态或事件。

`updated_fields` 对所有旧描述符和64位新地址证明：只改变 base，保留元素类型、宽高、pitch、box 尺寸、步长和 swizzle。更新本身不要求新地址满足后续 TMA 的对齐/有效性，也不替调用者修正它；TMA 消费者继续执行原有检查。

## 128B 访问和原子性

规范把 replace 定义为整个1024-bit opaque对象上的弱内存操作。模型因此保留整个128B的读写足迹，并使用128B自然对齐；TMA 的64B描述符读取对齐是另一条指令的要求。

双数据分量不产生原子保证。`not_atomic` 证明该操作不满足公共 `isRMW`，所以不能借用 `RMWAtomicity` 或 Observation 中的原子 RMW 中转规则。更新也不隐含 release、acquire、proxy fence 或 TMA 完成。

通信分量到操作编号的投影仍保留原定义。合法的内部 read→write 边现在可能属于原子/归约 RMW，也可能属于显式弱描述符更新；对应定理按这两个种类分类，见 [通信说明](COMMUNICATION_CORRESPONDENCE.md)。

## 旧宽度推导的适用范围

当前其他已表示写事件的分量不超过16B；replace 带来128B写入。原来据此前提推导的“统一大小冲突不涉及 tensormap”不能用于含 replace 的任意程序。

[UnifiedMemoryWidthRules](../Common/Proof/Execution/State/UnifiedMemoryWidthRules.lean) 现在显式使用 `ProgramReadOnlyTensorMaps`，检查程序没有 replace 指令；线程/Observer 图和依赖它的操作级 race/taint 投影保持同一适用范围。这是共享证明的程序分类，不加入 Kernel Pre、`CandidateConstraints` 或 `Consistent`。公共22项约束、逐字节 cause、mixed-size/taint保护及既有异步协议均保留。涉及可变描述符的证明必须直接处理其真实128B写入和范围受限发布。

## 已接入与未完成

当前源桥接显式支持 PTX8.3及以后、`sm_90a` 的 global-address 字段。generic、global、shared::cta 三种地址形式接入同一后端；其他字段、rank、ordinal、enum、目标架构及未知限定符明确报错。此边界不表示规范只支持这些形式。

128B符号载荷承载完整类型化 `TensorMap2D`，没有声称重建 CUDA Driver 的原生 opaque 位编码。[TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md) 已从两份真实 PTX 和公共 run 构造更新/发布/消费的同一共同历史，并证明一个共同见证满足全部22项 CandidateConstraints 及同一历史 Complete。所有读字节均有实际 W0 或先行写源；mixed-size/taint 保护和非传递 cause 保持。源/资源准入、真实输入交接、终端对齐和通用源能力已连接为同一 Consistent/Complete 联合非空洞性。任意候选新鲜度、其他描述符字段/模式和原生编码仍待完成。顺序流的 StreamControlPlan 采用任意成功公共TMA调用的源协议能力，允许已表示的参数/constant/global来源；该能力由同一解释器的真实 guard 和事件构造推导，不能由一个选定Oracle代替。单启动沿用原 [KernelAdmitted](../Common/PTX/Syntax/Admission.lean) 的几何、指令形式与地址窗口检查，以及公共22项约束；它没有单独的 entry-only 门限。该例已通过最终 Consistent/Complete；它仍不是任意候选新鲜度或硬件证书。

检查范围以 [validation.json](../validation.json) 和源码绑定证据为准。全称 Kernel 证书、组件定理和严格源准入各自说明其范围，不能替代完整论文模型验收。

任意候选来源证明还覆盖完整生产者：实际固定参数推出唯一更新地址和新基址，而旧对象仍由普通 Oracle 读取；任意完整候选的全部线程状态和事件可归约到其未知旧对象的五步运行。消费者从真实成功调用推导固定坐标、共享基址和 barrier，真实描述符读与 complete-tx 保留同一未知 map，字节数尚未预设为16。两侧结论都是原内存法则之前的执行来源性质，不代替全局 mixed-size/taint 适用性及新鲜度证明。见 [来源模块导读](../Tests/Execution/TensorMapHistory/README.md)。

## 任意候选证明中的读取分量边界

整个任意完整消费者的源事件正规形已由 [ConsumerCandidateSourceProof](../Tests/Execution/TensorMapHistory/ConsumerCandidateSourceProof.lean) 提取，真实失败轮询、成功等待、共享读、失效和退出均来自同一实际运行。

[ReplacementSelfSourceProof](../Tests/Execution/TensorMapHistory/ReplacementSelfSourceProof.lean) 给出了当前弱更新单事件表示的独立字节图边界：使用实际更新操作和原输入描述符，即使 noMixed 成立且全部11项内存法则启用，自身写源仍可使读取与初始化不同。该图不是完整 Consistent 反例。需要先审核并连接非原子读写分量的内部表示，才能继续从原内存规则推出任意候选新鲜度；不能将未证结论补入 Pre 或 Oracle。
