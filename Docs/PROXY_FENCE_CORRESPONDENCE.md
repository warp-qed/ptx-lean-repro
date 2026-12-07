# Proxy fence 的局部语义对应

本页记录已经接入公共解释器及执行图的对应结论。固定依据为 [PTX ISA9.4 §9.7.15.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-membar-fence)。定理检查不等于整套 proxy/硬件行为包含关系已经认证。

| 范围 | 当前结论 | 尚未认证 |
| --- | --- | --- |
| 双向路径 | [BidirectionalProxySpecification](../Common/PTX/BidirectionalProxySpecification.lean) 的九类路径分解与当前实际集成 base 双向对应。 | 所有端点 guard 与协议的独立 ISA 对应。 |
| 双向 async guard | [AsyncFenceGuardSpecification](../Common/PTX/AsyncFenceGuardSpecification.lean) 连接实际 fence 事件的方向、CTA、访问字节与限定状态空间。 | 方向性协议、隐式完成及完整硬件对应。 |
| 方向性 tensormap guard | [TensormapFenceGuardSpecification](../Common/PTX/TensormapFenceGuardSpecification.lean) 连接实际 release/acquire 指令的方向、相互作用域和128字节 global 范围。 | 完整发布通信链、别名路径及其他 proxy 形式。 |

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

## 结论边界

这里的 fence-pair guard 只核对方向、作用域、空间及范围，不能单独推导描述符已经发布。当前 directionalProxyPreservedBase 还要求源 generic 与目的 tensormap 操作访问同一物理字节、目的事件与 acquire 同 CTA、实际 base 前后次序、release/acquire 之间的通信，以及必要的 alias fence 路径。这些条件和隐式完成分支仍需独立逐项审核。

固定 NVlabs/mixedproxy 的九路径参考不包含 tensormap release/acquire，不能把该参考对双向路径的覆盖移用于方向性规则。本批对应依据固定 PTX9.4 的指令语义及公共解释器实际记录；未声称作者原始实现同一。

本批未改变运行定义、22项约束、Kernel PTX/Pre/Post 或已验证异步协议；没有新增 Observer、非空洞见证或异步边界测试项目。当前验证范围见 [verification.json](../References/verification.json)。
