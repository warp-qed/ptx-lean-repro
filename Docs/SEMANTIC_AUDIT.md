# 语义审核与证据层级

| 证据 | 能说明什么 | 不能说明什么 |
| --- | --- | --- |
| 结构/依赖检查 | 路径有效、无循环、无 Kernel 特化进入公共层、Audit 覆盖当前源码 | 指令含义正确 |
| 前端 AST 再生成和 Lean 解码 | 当前 PTX 与当前 Lean 程序的可检查对应 | Python parser 已形式化验证 |
| Lean 构建与公理审计 | 当前定理由内核接受，仅依赖允许的标准逻辑公理 | 模型忠实于完整 PTX |
| Allowed/Forbidden/Boundary/Regression 测试 | 被检查行为的局部或端到端性质 | 全部硬件行为包含关系 |
| 当前 Kernel 最终证书 | 原 Pre 下的全称 Post、逐 Pre 联合非空洞性和 Pre 实例 | 一般终止性、IEEE 精度、作者源码身份 |

当前模型保留统一 22 项约束、mixed-size guard、taint 例外、异步来源和 guarded 矩阵结果。普通 generic 虚拟别名经过 alias fence 的因果路径已有回归测试；[GenericAlias](../Tests/MemoryModel/GenericAlias.lean) 不能单独替代完整 proxy 审核。

SC 生成关系的闭包与普通与实际集成 base-causality 表示性质由 [SCOrderRules](../Common/PTX/SCOrderRules.lean) 证明；该证明未增加论文省略的 Fence-SC 公理。固定参数读取、模块装载初始化与普通启动分开，防止启动时重置持久全局数据。

仍须完成逐定义的内存/proxy/访问分解对应、目标与 ABI 边界审核及论文应用范围核对。全部完成标志保持 false，具体缺口见 [STATUS](STATUS.md)。验证日期、检查范围与源码绑定见 [validation.json](../validation.json)；不得把历史成功或复用 artifact 写成重新编译。

源码启动入口调用 [ConstantPointers](../Frontend/ConstantPointers.lean)，依据固定 PTX9.4 §5.1.6.1：显式 .ptr.const 参数与创建 generic 常量指针的 cvta.const 组合被拒绝。检查整条程序，包括带谓词的指令；常量参数本身、其他指针空间和反向 cvta.to.const 不因此一概拒绝。该检查只覆盖显式源码组合，未认证任意 generic 输入指针、constant bank 编码或原生 ABI。

[实际 PTX fixture](../Tests/Frontend/fixtures/ConstantPointers.ptx)与[启动拒绝证明](../Tests/Frontend/ConstantPointers.lean)连接真实源码及任意启动输入；检查结果见 validation.json。

SCOrderRules 的 integrated_base_unchanged_by_explicit_sc_closure 将生成边表示的闭包等价性接到实际 copy/mbarrier/WGMMA 共用的 base-causality，而不是仅在普通子模型成立。它不增加 Fence-SC 公理，也不把字节 cause 改成传递关系；任意外部严格偏序见证的表示范围由 FenceSCSpecification 的双向定理单独检查；完整模型可靠性仍未证明。

StoreBuffering 的两个线程关系为 W(x,1);R(y,0) 与 W(y,1);R(x,0)。[符合性检查](../Tests/MemoryModel/StoreBuffering.lean)对同一 ByteGraph 构造 rf/co，证明完整 EnabledMemoryLaws 与 noMixedSizeRace，同时证明跨位置的 po∪communication 存在环。这检查 SC-per-location 没有被误写成全局 SC。该测试显式提供无同步 cause=False，是内存公理层的 Allowed/Regression 证据；没有声称已从统一 step 推出该 cause 或构造完整 Consistent/Complete 执行。

[实际源码 Store Buffering](../Tests/Execution/StoreBuffering/README.md) 在同一公共模型中证明完整源码启动、Consistent、Complete、noMixedSizeRace、两次读到 0，以及跨位置 po/communication 环。它使用公共解释器和实际计算的因果关系；plain 事件顺序边界由 [PlainCausalityRules](../Common/PTX/PlainCausalityRules.lean) 的缺席证明导出。关系级测试仍单独保留，其手工 cause 不用作完整候选证据。该测试不认证其他指令/协议的语义对应。

[SC 见证规范对应](../Common/PTX/FenceSCSpecification.lean)直接表示固定 PTX9.4 §8.9.3 的严格偏序、真实 SC fence 端点和 morally strong 配对比较义务。specification_iff_admitted_generator_closure 证明：一个关系满足该规范，当且仅当它是某个通过公共 SCStructure 的生成见证的闭包。SCStructure 不额外要求每条生成边的两端必须 morally strong；规范要求比较所有 morally strong 配对，并不排除其他 SC fence 之间的顺序。[SCWitnessRange](../Tests/MemoryModel/SCWitnessRange.lean)用不同 CTA 的两个 CTA-scope fence 检查该范围。ordinary_base_with_closed_sc、copy_base_with_closed_sc、integrated_base_with_closed_sc 和 integrated_cause_with_closed_sc 进一步证明：在实际普通/copy/mbarrier/WGMMA 基础关系以及最终计算的字节 cause 内，将 SC 生成关系替换为其闭包，关系完全相同。没有增加 Fence-SC/NTA 公理，也没有把最终字节 cause 假设为传递。该结论只认证所列 SC 关系的数学表示，不认证整套内存模型。
