# Proxy fence 的局部语义对应

本页记录已经接入公共解释器及执行图的对应结论。固定依据为 [PTX ISA9.4 §9.7.15.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-membar)。定理检查不等于整套 proxy/硬件行为包含关系已经认证。

| 范围 | 当前结论 | 尚未认证 |
| --- | --- | --- |
| 双向路径 | [BidirectionalProxySpecification](../Common/Proof/Correspondence/BidirectionalProxySpecification.lean) 的九类路径分解与当前实际集成 base 双向对应。 | 所有端点 guard 与协议的独立 ISA 对应。 |
| 双向 async guard | [AsyncFenceGuardSpecification](../Common/Proof/Correspondence/AsyncFenceGuardSpecification.lean) 连接实际 fence 事件的方向、CTA、访问字节与限定状态空间。 | 方向性协议、隐式完成及完整硬件对应。 |
| 方向性 tensormap guard | [TensormapFenceGuardSpecification](../Common/Proof/Correspondence/TensormapFenceGuardSpecification.lean) 连接实际 release/acquire 指令的方向、相互作用域和128字节 global 范围。 | 完整发布通信链、别名路径及其他 proxy 形式。 |

## 方向性 tensormap fence

公共前端明确支持：

```ptx
fence.proxy.tensormap::generic.release.scope;
fence.proxy.tensormap::generic.acquire.scope [addr], 128;
```

方向为 generic 到 tensormap。acquire 的 addr 按 generic addressing 解析，必须落在当前设备 global 空间，范围为 [addr, addr+127]；size 必须是字面整数128。其他尚无协议实现的 restricted/fabric/反向形式会被拒绝。

独立的 TensormapFenceGuardSpecification 不调用 permits、scopeAllows 或 coversAddress，而直接要求：

1. release 的作用域包括 acquire 线程；acquire 的作用域包括 release 线程。
2. 源地址属于 release 设备的 global 空间，目的地址属于 acquire 设备的 global 空间。
3. 目的字节偏移满足 start ≤ offset < start+128。

tensormap_fence_guard_iff 对实际解析出的 release/acquire 记录证明：现有 directionalProxyFences 与上述条件双向等价。eval_tensormap_fences_context_guards 进一步从任意两个成功的公共 evalProxyFence 结果及其真实事件上下文，取得 acquire 的真实指针、成功 makeMemoryAccess、128字节 footprint 和图中的精确 fence 位置，再应用该等价。范围不会由证明调用者任意填入，也不读取 Oracle。

## 通信链与普通同步的分离

当前 directionalProxyCommunication 保留两类路径：已有 base 顺序；或 release 后的 strong generic 写入，经实际 Observation（可经 atomic RMW 中转）到 acquire 前的 strong generic 读取。双方 fence 的作用域由配对 guard 另行核对。此代理专属通信没有被加入普通 base-causality 的同步边，否则会连带发布与 tensormap 无关的 generic 数据。

[ProxyFenceSeparationRules](../Common/Proof/Relations/ProxyFenceSeparationRules.lean)将这项分离连接到任意成功公共 evalProxyFence 的真实事件：该事件不能作为普通 release pattern 的开头或普通 acquire pattern 的结尾，因此不能直接作为 ordinary acquireReleaseSW 的任一锚点。该结论不排除其他真实同步给这些事件建立 base 顺序，也不删除现有代理专属 relay。

别名路径当前允许：源端 base 前缀上的 alias fence、release/acquire 的 base 路径内的 alias fence，或同一有效 flag relay 的 producer 后缀/consumer 前缀上的 alias fence。alias fence 不能靠放在 acquire 后面取得这里的 generic→tensormap 发布效果。现有 [DirectionalProxy](../Tests/MemoryModel/DirectionalProxy.lean) 检查正确 flag、作用域、CTA、范围及别名位置；这些是关系级图，不能作为完整源程序执行或发布协议完备性证书。

## 全部实际执行中的记录来源

[ScalarProxyEventRules](../Common/Proof/Relations/ScalarProxyEventRules.lean)、[DataProxyEventRules](../Common/Proof/Relations/DataProxyEventRules.lean)、[ControlProxyEventRules](../Common/Proof/Relations/ControlProxyEventRules.lean)与[CollectiveProxyEventRules](../Common/Proof/Relations/CollectiveProxyEventRules.lean)从既有解释器的真实事件来源证明：其他指令不会生成 proxyFence 记录。TMA、bulk、cp.async、ldmatrix 和 WGMMA 的数据/控制事件沿用原实现，没有新添异步程序、Observer 或存在性见证。

[UnifiedProxyEventRules](../Common/Proof/Relations/UnifiedProxyEventRules.lean)覆盖全部当前 Opcode，并贯穿同一 step/tick/run：任意 Oracle 和任意有限前缀中的 proxyFence 都来自程序指令，记录满足 supportedFor。谓词为假、退出与故障前缀同样覆盖；无需 Pre、Consistent、Complete 或额外指令子集。[GraphProxyEventRules](../Common/Proof/Relations/GraphProxyEventRules.lean)再将它连接到任意实际线程拼接及既有观察事件。ProxyFenceEventsValid 是从运行推出的证明侧不变量，没有添加到 CandidateConstraints。

## generic 到 tensormap 的完整 cause 路径

[TensormapCauseRules](../Common/Proof/Relations/TensormapCauseRules.lean)检查最终 wgmmaAwareProxyPreserved 的每个现有分支。对于源 generic、目的 tensormap 的操作对：

- 已支持的双向 fence 只能连接 generic/async，不能伪装成双向 tensormap 刷新；
- API 同步保留原目的 proxy 例外；
- bulk、group wait、copy-mbarrier、WGMMA 和 descriptor-read 完成的源/目的 proxy 条件排除这些操作对；
- 因而唯一保留的发布路线为原 directionalProxyPreservedBase。

generic_tensormap_cause_iff 进一步覆盖最终 cause 的 Observation 前缀：前缀保留 source 的 generic proxy，后半段仍必须走同一方向性发布路线。generic_tensormap_cause_requires_acquire_range 从中提取实际 acquire 事件、其精确128字节范围、目的真实地址/物理字节及 acquire 与目的事件的同 CTA 条件。普通同步或隐式完成不能绕过该范围。ConsistencyWitness 包装定理从实际运行取得全部 fence 记录合法性，不要求调用者新增 Pre 或一致性条件。

这证明了当前完整 cause 的路径分类与必要范围，而不是方向性发布/别名协议和全部 ISA 行为的独立等价证明。原通信、scope、base 前后次序及 alias-path 条件均保留在同一个 directionalProxyPreservedBase 内，未将代理专属 relay 加入全局 base 闭包。

## 结论边界

这里的 fence-pair guard 只核对方向、作用域、空间及范围，不能单独推导描述符已经发布。当前 directionalProxyPreservedBase 还要求源 generic 与目的 tensormap 操作访问同一物理字节、目的事件与 acquire 同 CTA、实际 base 前后次序、release/acquire 之间的通信，以及必要的 alias fence 路径。上述完整 cause 分类已排除不适用的隐式完成分支绕过此路线；通信/别名协议与全部 ISA 行为的独立对应仍需继续审核。

固定 NVlabs/mixedproxy 的九路径参考不包含 tensormap release/acquire，不能把该参考对双向路径的覆盖移用于方向性规则。本批对应依据固定 PTX9.4 的指令语义及公共解释器实际记录；未声称作者原始实现同一。

本批未改变运行定义、22项约束、Kernel PTX/Pre/Post 或已验证异步协议；没有新增 Observer、非空洞见证或异步边界测试项目。当前验证范围见 [verification.json](../References/verification.json)。

## 不同启动和实际共同历史

`eval_tensormap_fences_context_guards` 的生产者和消费者现分别量化自己的 LaunchGeometry、ThreadCoord 和 MemoryEnvironment，允许不同 launch、不同参数区和不同布局。它仍从两个真实成功的公共 evaluator 结果提取 fence，不要求把两次启动改成相同上下文。

[SequentialTensorMapPublicationRules](../Common/Proof/Composition/SequentialTensorMapPublicationRules.lean) 把这些条件接到实际 `ConsistencyWitness` 的共同图、base 和 cause：

```text
实际 generic 写入 → release → 前一启动结束
                                  ↓ 真实 trace.apiSW
后继启动开始 → acquire[128字节范围] → 实际 tensormap 读取
```

`stream_tensormap_publication` 使用同一 trace 的实际 API 边连接 release/acquire；并保留同物理字节、双方 scope、消费者 CTA、真实 alias 路径及各端 base 顺序。它没有把单条 API 边直接当作 descriptor 刷新。

`TensormapCauseRules` 的完整分支分类已推广到任意实际 base/synchronization；单启动结论为这一通用证明的特例。`stream_tensormap_cause_requires_acquire_range` 从真实运行事件的来源推导共同图中每条 generic→tensormap cause 必须含有覆盖目标真实字节的128字节 acquire，包含 Observation 前缀。这个必要条件不假设该流已通过 Consistent，不依赖 entry-only 准入来排除反例；API、逻辑输出 cut 和隐式完成都不能绕过它。

同一候选的 `CandidateConstraints` 与原 noMixedSizeRace 条件成立时，`stream_published_tensormap_excludes_earlier_source` 排除任何 coherence 早于已发布写入的 rf 来源；`stream_published_tensormap_excludes_initial` 从同一内存法则取得 W0 的顺序并排除初值。结论由原 Causality 得到，没有预设正确 descriptor、重置初始化或先行过滤 cached Oracle 回答。

这些传播和来源排除定理保留各自完整前提。[TensorMapHistory](../Tests/Execution/TensorMapHistory/README.md) 已构造实际可变 global tensor-map 两阶段程序的全部源/资源准入、同候选22项约束及 Consistent/Complete 联合见证。顺序接纳使用已证明的通用TMA输入来源能力，覆盖参数和普通constant/global描述符；不把某个候选或期望读值作为能力证明。原运行定义、原 Kernel Pre/Post、22项内存保护和异步协议保持；原inputImage下任意Consistent/Complete候选的新鲜度与完整功能输出已另外证明，见同目录功能证书；它们不由存在性证书单独推出。其他字段和发布模式仍待审核。
