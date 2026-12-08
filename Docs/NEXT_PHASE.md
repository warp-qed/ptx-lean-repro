# 下一阶段目标

最终目标仍是 [REQUIREMENTS](REQUIREMENTS.md) 所要求的完整论文通用模型。当前 10 个独立 Kernel 与实际 MoE 三阶段组合是已有应用基础，不能代替完整语义覆盖和独立规范核对。

## 当前验证基础

当前统一模型包含同一个解释器、执行事件、22 项 CandidateConstraints、Consistent、Complete 与 Observer。10 个 Kernel 的原 Pre 下全称正确性、同一候选的逐 Pre 联合非空洞性、独立 Pre 可满足性以及实际 MoE 组合均按当前源码验证。固定入口参数直接读取；普通数据仍使用 Oracle 和公共内存约束。

[事件地址上下文](EVENT_ADDRESS_CONTEXTS.md)已连接公共图、proxy/mbarrier 端点和[实际顺序历史](SEQUENTIAL_HISTORY.md)。每个历史事件及其写入来源使用所属启动的原映射；单启动图保持原解释。原固定映射比较引理明确保留其表示范围；跨映射的 Observation 物理地址转移有明确的地址一致前提，该前提未加入 Kernel Pre 或22项约束。

所有当前 Lean 源码依赖闭包与全项目定理公理审计均已检查，成功且传递源码完全相同的产物可以复用。这不等于重新执行了完整冷检查或 Python 源码导出执行套件。实际范围见 [validation.json](../validation.json) 与 [verification.json](../References/verification.json)。

## 后续实施顺序

1. **完成共同历史的初始化和分配生命周期。** 保留每个启动的实际入口与私有初值，并区分持续存在的数据。当前共同图只采用首启动初始映像，后继私有初始化尚未接入。需核对 global、constant、参数别名及私有空间的持久性和分配身份；初始化按 ISA 的假想 W0 处理。所有新的元数据义务必须明确，不能通过加强原 Kernel Pre 掩盖缺口。
2. **组装共同历史的完整一致性。** 在同一执行图及同一组 rf/co/sc 中接入 API/proxy cause、原内存适用保护与全部22项约束。已有[协议上下文](PROTOCOL_CONTEXT.md)只提供五类原集体检查器的复用桥，不代替最终 Consistent。证明有效历史中的 Observation 地址保持；可变 global tensor-map 的限制在协议完成前继续明确拒绝，启动完成不自动刷新 proxy 缓存。
3. **完成论文必要机制的规范核对。** 当前 cause、race/taint、读值、原子性、SC-per-location、通信及别名已有多项局部对应，完整原语/协议的独立对应仍未认证。继续核对范围受限发布、访问分解、指令形式、限定符及目标条件。已有[16位操作对应](INTEGER16.md)、[WGMMA 图案相位](WGMMA_PATTERN_PHASE.md)和[坐标/单位比较](WGMMA_CANONICAL_LAYOUT.md)不代替完整机器行为包含关系或 producer 布局认证。
4. **补齐原生接口和描述符。** [TwoThreadAdd 原生入口](NATIVE_PARAMETERS.md)已有从真实参数和设备字节推导原 Pre 的闭环；其他 Kernel、relocation、窗口元数据来源、constant-bank、任意位重解释、原生 tensor-map 编码及设备描述符更新仍有缺口。
5. **接口和语义稳定后推进自动化与成本基准。** 共享引理按具体 Kernel 或核心模块的实际依赖补充。保留所有异步实现、证明和测试；只因核心错误、必要协议或实际阶段依赖扩充该分支。

## 验证与汇报

每批记录实际源码、量化范围、检查范围和剩余义务。普通修改检查受影响依赖，公共语义整合时扩大检查；复用产物必须有成功记录及完全相同的传递源码闭包。

Lean 仅在 hina 项目隔离环境运行，合计最多20 CPU、200 GiB，每模块1800秒。每120分钟汇报统一模型接入、必要机制覆盖、原 Kernel 证书及端到端阻碍；不以新增定理数量衡量完成度。出版或启动检查不重置私有报告时钟。完整模型和语义忠实性认证保持未完成。
