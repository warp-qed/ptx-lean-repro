# 模型与工具测试

[TypedBitTransfer](Execution/TypedBitTransfer/README.md) 将同一位宽的原始字经 f32/f64 mov 和 store 传递，检查任意位模式的公共执行/编码性质，以及真实 PTX 源码的退出、寄存器、地址、字节和查询。该目录集中保存 PTX、固定 AST、证明和说明；范围见 [MACHINE_MOVES](../Docs/MACHINE_MOVES.md)，检查状态见 validation.json。

| 目录 | 用途 |
| --- | --- |
| Frontend/ | 语法保存、严格拒绝、源程序解码、声明与启动检查 |
| Execution/ | 统一解释器、控制流、实际事件、复制与矩阵执行 |
| MemoryModel/ | rf/co/因果、scope、race/taint、proxy、同步及特殊协议 |
| Admission/ | 同一公共模型的指令与协议支持范围 |
| Integration/ | 公共入口的基础定理/公理依赖检查 |

Allowed 检查选定执行被接受，Forbidden 检查明确禁止行为，Boundary 检查边界，Regression 防止已知语义错误再次出现。测试名称和实际定理决定检查范围；组件图或 placeholder rf/co 不能当作完整 Consistent 见证。

[GenericAlias](MemoryModel/GenericAlias.lean)覆盖实际普通别名因果路径；[StorageSourceProof](Frontend/StorageSourceProof.lean)从真实 PTX 文本连接声明与模块初始化。既有异步执行/协议测试完整保留。

统一运行见 [复现方法](../Docs/REPRODUCTION.md)。模型测试与 [Kernel 证明](../Kernels/README.md)、[基准清单](../Benchmarks/README.md)分开；通过测试不等于完整规范可靠性认证。

[测试分类清单](manifest.json)逐条引用现有定理并区分 Allowed、Forbidden、Boundary、Regression；注明组件或完整候选范围。完整 litmus 覆盖矩阵尚待审核。

[StoreBuffering](MemoryModel/StoreBuffering.lean)同时验证基础公理允许两个旧值读取、以及跨位置的 po/communication 环；其范围是 ByteGraph/MemoryAxioms，不是完整程序执行。


[Applicability](MemoryModel/Applicability.lean)区分全执行 mixed-size 保护与逐读取 taint，检查部分重叠操作有无因果顺序时的保护边界；这是显式给定 cause 的关系级测试。

[Tests.lean](../Tests.lean)是当前全部 Lean 测试的构建入口。[ModelSmoke](Integration/ModelSmoke.lean)核对公共基础声明的公理依赖；它不声称完整模型或新增 Kernel 成果。

## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [Frontend/](Frontend/) | 源 PTX 的解析、解码、目标条件与声明检查。 |
| [Execution/](Execution/) | 实际 step/run 的控制流、访存和 GPU 指令事件测试；StoreBuffering 子目录是一份完整程序测试。 |
| [MemoryModel/](MemoryModel/) | 关系、公理、race/taint 与协议边界测试；不都构造完整候选。 |
| [Admission/](Admission/) | 支持形式的接受与不支持形式的明确拒绝。 |
| [Integration/](Integration/) | 公共入口的基础集成和公理依赖检查。 |
| [manifest.json](manifest.json) | 登记测试定理、Allowed/Forbidden/Boundary/Regression 类别及范围。 |

查一个行为先看 manifest.json，打开对应定理，再确认它检查的是局部关系、实际运行还是完整 Consistent/Complete。

[SequentialInitialization](Execution/SequentialInitialization.lean)说明共同历史中私有参数 W0、持久初值和生命周期拒绝的边界；候选来自原解释器，测试不声称完整共同历史已通过22项约束。

[SequentialContext](Execution/SequentialContext.lean)检查实际启动采用局部分配编号8/18时映射到同一资源80，并按实际 Observer 导出核对后继输入，同时检查已完成 Observer 站点到实际后继启动的逻辑交接；不声称该原始候选满足完整共同历史 Consistent/Complete。

[CTABarrier](Frontend/CTABarrier.lean)检查实际源码解码及整个模块的 `.cta` PTX7.7/7.8 边界，确认不可达形式也受检查、不带 `.cta` 的 sync 保留支持；另外区分逐指令能力门限与完整源码接口的现代目标下限。它不证明所有 barrier 协议或硬件行为，范围见 [CTA barrier](../Docs/CTA_BARRIERS.md)。

[MemoryQualifierOrder](Frontend/MemoryQualifierOrder.lean) 对任意环境/操作数比较普通 ld/st 两种限定符顺序的完整解码结果，并检查真实模块准入、非法方向/空间/scope 与 local volatile 的版本边界；它不构造完整执行候选。文件和证明范围见 [普通访存源码](../Docs/MEMORY_SOURCE_FORMS.md)。

[OpaqueWordMove](Execution/OpaqueWordMove/README.md) 从实际 PTX 及固定导出 AST 检查 f64 经 b64 寄存器复制后的值、退出与零查询；另量化任意格式/字宽的真实寄存器复制，检查32位 shuffle 对应及宽度错误拒绝。它不构造完整 Consistent 候选；范围见 [MACHINE_MOVES](../Docs/MACHINE_MOVES.md)。

[BarrierExitCount](MemoryModel/BarrierExitCount.lean) 检查32线程具体协议图：一名实际到达者和31名已退出者满足全部 CTA barrier 字段；只计实际 arrival 的条件则拒绝该例。它不构造完整解释器的 Consistent/Complete 候选，范围及未认证协议见 [CTA barrier](../Docs/CTA_BARRIERS.md)。

[BarrierNamedCohort](MemoryModel/BarrierNamedCohort.lean) 以实际64线程身份及固定代际的协议图，分别检查计数冲突、返回者所在 warp 未就绪和同代实际到达者超过计数。它不把某个代际匹配的拒绝解释为整个程序无合法执行；检查状态见 validation.json。

[TypedSelection](Execution/TypedSelection/README.md) 将真实 PTX、固定 AST 和公共条件复制证明放在同一目录，检查谓词及其否定的原始字输出、退出和零查询。

[RawFloatMemory](Execution/RawFloatMemory/README.md) 将同宽符号浮点原始字的 PTX、AST 和证明放在同一目录，检查普通加载/存储、固定参数解码及完整源码的双精度链路、退出和查询计数。

[AccessCoalescing](MemoryModel/AccessCoalescing.lean)证明两次8B弱写入与一次16B弱写入具有相同的字节载荷，却可能改变全局mixed-size保护及MemoryAxioms接受性。这是显式po/cause/rf/co的关系级边界，不是完整Consistent/Complete或ISA执行反例；说明见[访问粒度](../Docs/ACCESS_GRANULARITY.md)。

[Frontend/NativeAllocations.lean](Frontend/NativeAllocations.lean) 检查有限分配视图的子区偏移/别名一致性、冲突和位宽越界拒绝，以及空视图；通用量化性质在 Frontend/NativeAllocationRules.lean，具体 Kernel 布局桥位于各自目录。

[TensorMapReplace](Frontend/TensorMapReplace.lean) 检查已表示字段的严格解码，以及实际whole-entry的PTX版本、sm_90a目标和统一准入。它不声称提供更新/发布/消费的完整Consistent历史；后端数据与事件来源推导见 [TENSOR_MAP_UPDATES](../Docs/TENSOR_MAP_UPDATES.md)。

[TensorMapHistory](Execution/TensorMapHistory/README.md) 保存两次实际启动的 PTX、固定 AST、执行、地址、完整22项同一见证、资源/输入源接纳及 Consistent/Complete 联合非空洞性证明。同一生产者的任意完整候选具有未知旧对象的完整状态/事件归约；消费者的任意完成运行具有实际描述符事件及 guard 有效性，并将描述符读取和 complete-tx 绑定到同一未知 map。该实际global-address历史的原inputImage下，任意Consistent/Complete候选的新鲜度、传输预算、寄存器结果及全部最终global字节已有全称证明，并复用同一完整见证建立逐输入联合非空洞性。原生opaque编码、其他更新字段及发布模式仍未认证。

[MessagePassing](Execution/MessagePassing/README.md) 从真实双线程 PTX 推导 ordinary release/acquire 的全称发布正确性，并在同一22项公共约束下证明实际发布候选的联合非空洞性；任意 Oracle 的全称证明与具体存在见证分开，原 mixed-size 保护保留。

[LoadBuffering](Execution/LoadBuffering/README.md) 从实际依赖读写的双线程PTX构造同一完整Consistent/Complete候选：初值均0、两次程序读取均1，全部11项内存法则直接成立，原noMixed保护启用且程序读取未taint；同一图存在po∪rf环。这检查论文明确省略NTA的边界，不是硬件或完整ISA允许性声明，也不增加应用Kernel数量。
