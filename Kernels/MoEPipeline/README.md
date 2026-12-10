# MoE 三阶段实际 Kernel 组合

## 1. Kernel Overview

依次运行真实的 MoERouting、MoEExperts、MoECombine：比较分数选择专家，选中专家计算内积，未选专家写零，最后逐元素合并。此目录是三个 Kernel 的组合，不计作新的独立 Kernel。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [Proof.lean](Proof.lean) | 将三个实际阶段契约组合，证明原 InitialSpec 下的输出与逐 Pre 联合非空洞性；不是共同历史的22项见证。 |
| [Certificate.lean](Certificate.lean) | 集中导出最终结论并检查其公理依赖；阅读最终结果从这里开始。 |
| [PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean) | 给出合法配置/输入以及前提可满足性、执行实例。 |
| [Arena.lean](Arena.lean) | 定义三个阶段共享的 arena、配置及布局。 |
| [StageSpecificationsProof.lean](StageSpecificationsProof.lean) | 定义初始、路由、专家和最终阶段的数学断言。 |
| [StageBindingsProof.lean](StageBindingsProof.lean) | 将三个实际 Kernel 绑定为顺序执行的阶段。 |
| [ConfigurationProof.lean](ConfigurationProof.lean) | 证明实际阶段组合满足当前顺序组合的配置和能力条件。 |
| [RoutingContractProof.lean](RoutingContractProof.lean) | 从路由 Kernel 原证书得到路由阶段契约。 |
| [ExpertsContractProof.lean](ExpertsContractProof.lean) | 从专家 Kernel 原证书得到专家阶段契约。 |
| [CombineContractProof.lean](CombineContractProof.lean) | 从合并 Kernel 原证书得到最终阶段契约。 |
| [RoutingPreProof.lean](RoutingPreProof.lean) | 从组合的初始规格推导路由 Kernel 的原 Pre。 |
| [HistoryResourcePlan.lean](HistoryResourcePlan.lean) | 共同历史中九个全局缓冲区与各启动私有参数区的身份、生命周期和实际 W0 来源。 |
| [HistoryResourceAdmissionProof.lean](HistoryResourceAdmissionProof.lean) | 从实际布局、事件和输入交接推导全部七项 SourceAdmitted，再由原 Config.Valid 推出统一流上下文 Admitted；不假定局部 Consistent。 |
| [HistoryMemoryRegimeProof.lean](HistoryMemoryRegimeProof.lean) | 从实际解释器推导 generic proxy、对齐的 global32 访问、持久写入区域及参数区无竞争；不预设 Oracle 或内存法则。 |
| [HistoryObserverOrderingProof.lean](HistoryObserverOrderingProof.lean) | 建立真实线程/启动控制路径及 Observer 与同一、较早和较晚阶段写入的逐字节 cause；不对 cause 取传递闭包。 |
| [HistoryReadSourceProof.lean](HistoryReadSourceProof.lean) | 同一公共候选上的实际 Observer 读取、未来写源排除及完成后陈旧 W0 读源排除。 |
| [HistoryWriteRegionsProof.lean](HistoryWriteRegionsProof.lean) | 从原配置推导三个实际阶段的写入区域，证明只读输入无写入、无 taint，且任意阶段的实际读值等于流入口 W0。 |
| [HistoryMemoryRaceProof.lean](HistoryMemoryRaceProof.lean) | 推导整个实际共享图的原 noMixedSizeRace 保护，并在同一 CandidateConstraints 见证上启用原内存法则。 |
| [HistoryObservationProof.lean](HistoryObservationProof.lean) | 证明统一流导出的每个 arena 字节等于实际终端映像，并保持原 FinalSpec；此对应不代替共同历史正确性。 |
| [HandoffRulesProof.lean](HandoffRulesProof.lean) | 证明阶段间实际内存交接所需的性质。 |
| [ArenaObservationProof.lean](ArenaObservationProof.lean) | MoE 族专用的 arena 观察/frame 引理；仅供实际三个阶段与组合复用。 |

建议阅读顺序：`Arena.lean` → `StageSpecificationsProof.lean` → `StageBindingsProof.lean` → `ConfigurationProof.lean` → 三个阶段契约 → `Proof.lean`/`Certificate.lean`。实际 PTX 保存在三个阶段自己的目录。

同组辅助文件以实际 import 为依赖，不要求按文件名字母顺序阅读。

## 2. Mathematical Specification

对 token i，路由由两个分数确定，相等时选专家0。最终输出为所选专家权重与输入的矩阵乘结果。实际 `InitialSpec`、`RoutedSpec`、`ExpertSpec`、`FinalSpec` 定义在 [StageSpecificationsProof.lean](StageSpecificationsProof.lean)，布局与尺寸来自 [Arena.lean](Arena.lean)。

## 3. PTX Implementation

[StageBindingsProof.lean](StageBindingsProof.lean)绑定三个实际阶段及其公共模型实例：

- [MoERouting/kernel.ptx](../MoERouting/kernel.ptx)
- [MoEExperts/kernel.ptx](../MoEExperts/kernel.ptx)
- [MoECombine/kernel.ptx](../MoECombine/kernel.ptx)

本目录没有合成的第四份 PTX，也没有独立解释器。每个阶段的源码对应由各自目录的证明建立。

## 4. Launch and Memory Layout

三个阶段共享实际 global arena，私有参数区彼此分开；有效 host 参数字节分别为28、60、32。前一阶段的实际 `observe` 成为下一阶段的全局输入，下一阶段按自身启动初始化固定 ABI 图像。参数直接读取不消费 Oracle，普通数据仍使用公共 Oracle 与内存约束。

[ConfigurationProof.lean](ConfigurationProof.lean)中的 `MoEPipeline.actual_sequential_plan` 建立单设备、全局地址兼容、独立启动及当前顺序协议能力。[HandoffRulesProof.lean](HandoffRulesProof.lean)用于实际内存交接。

## 5. Preconditions

输入条件是 `Config.Valid` 与 `InitialSpec`，覆盖启动/arena 合法性及原数学输入编码。这里不假设正确 Oracle、最终输出或人为选择的 rf/co 连线。每个阶段的原 Pre 由上一阶段的真实结果与 frame 推导。

## 6. Postconditions

最终 `FinalSpec` 描述选择专家后的矩阵乘输出，见 [StageSpecificationsProof.lean](StageSpecificationsProof.lean)。它不作为执行或 Observer 的定义。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

[Proof.lean](Proof.lean)中的 `MoEPipeline.stages` 明确列出三个实际阶段。`MoEPipeline.actual_derivation` 用三个原阶段契约组成 `SequentialDerivation`，每个阶段仍执行公共 step/run。

### 7.2 Event Structure

各阶段的事件来自自身的实际公共解释器和 Observer，详见对应 Kernel README。原阶段契约组合保留每阶段统一 Consistent/Complete 的证明，不用中间数学断言替换事件。新增共同历史准入直接量化原始实际轨迹，不先用局部 Consistent 筛选它。两者均不代替完整共同历史的22项组装证书。

### 7.3 Relation Reasoning

[RoutingContractProof.lean](RoutingContractProof.lean)、[ExpertsContractProof.lean](ExpertsContractProof.lean)、[CombineContractProof.lean](CombineContractProof.lean)分别给出 `routing_contract`、`experts_contract`、`combine_contract`。它们复用三个 Kernel 从公共一致性约束得到的结论，再证明交接后的下一阶段原 Pre。

### 7.4 Oracle Reasoning

Oracle 的数值和性质由各阶段原证明从统一内存/协议约束推导；组合层只使用已证明的契约，不新增“Oracle 正确”的启动假设。

### 7.5 Computational Correctness

实际路由输出建立 `RoutedSpec`；专家阶段建立 `ExpertSpec`；合并阶段由两个实际专家输出推出 `FinalSpec`。这些中间断言仅用于契约组合。

### 7.6 Observer Reasoning

阶段间传递的是前一阶段真实 `observe`。最终 `MoEPipeline.universal_correctness` 对任意满足初始规格的 `SequentialExecution` 推出 `FinalSpec`，所用公共组合规则见 [Sequential.lean](../../Common/PTX/Composition/Sequential.lean)。

## 8. Non-vacuity Proof

[Proof.lean](Proof.lean)中的 `MoEPipeline.joint_nonvacuity` 对每个有效配置和满足初始规格的输入，构造存在的完整 `SequentialExecution` 及其最终规格。它组合各阶段同候选 Consistent/Complete 见证；不证明所有执行终止。

## 9. Satisfiability of Preconditions

[PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean)给出 `initialFor_spec`、`demo_config_valid`、`demo_pre_satisfiable`，并由 `demo_execution_exists` 得到实际三阶段执行实例。Pre 的可满足性与逐 Pre 非空洞性分别证明。

## 10. Validation Results

[Certificate.lean](Certificate.lean)检查以下真实结论的公理依赖：

- `MoEPipeline.actual_derivation`
- `MoEPipeline.universal_correctness`
- `MoEPipeline.joint_nonvacuity`
- `MoEPipeline.correctness_and_nonvacuity`
- `MoEPipeline.demo_pre_satisfiable`
- `MoEPipeline.demo_execution_exists`

[当前组合证书](../../References/moepipeline-direct-parameter-check.json)记录阶段契约证书；[共同历史准入记录](../../References/moe-history-admission-check.json)记录源准入、输出表示桥和全图内存保护推导的完整源码闭包。二者检查范围分别列明；当前源码的 pending/通过状态见 [validation.json](../../validation.json)。

## 11. Assumptions and Limitations

实际阶段契约证书保持。共同历史已从真实九缓冲区 arena、三个原阶段和实际交接证明完整 SourceAdmitted、ExecutionContext.Admitted 及终端 Observer 对应：持久分配使用原 arena 身份，三次启动的原参数分配3分别映射到10/11/12，只读取各次真实入口映像。

这里的 DirectHandoffs 是原固定布局阶段接口的真实交接条件，不是新增的 Kernel Pre，也不要求局部 Consistent、正确 Oracle、noMixed 或预设输出。通用流接口仍按 InputFraming 检查归一化交接，未被缩窄成只能使用 DirectHandoffs。

Observer 与任意阶段实际写入的顺序已在同一共享图上推导，覆盖非相邻阶段及无输出元素的中间阶段。由此和实际对齐 global32 访问、参数区无写入，已证明整个共享图的原 noMixedSizeRace，并从同一 CandidateConstraints 启用原内存法则；保护未加入 Pre。

分数、token 和权重区已由实际写入区域证明为只读；同一共同见证上的原来源/值法则因而推出它们在任意阶段的实际读值等于流入口真实 W0。较早 Observer 不能选择未来写入为读源，写入完成后的 Observer 也不能选择陈旧 W0。

仍需完成路由区和专家输出区的跨阶段读值、写者唯一性及相应 taint 推导，构造共同 rf/co/sc/匹配，证明同一候选的全部22项、Complete、原 Pre 下输出与逐 Pre 非空洞性；共同历史最终证书数为0。真实 allocator/relocation 的原生来源及可变 global tensor-map 跨启动缓存历史仍未认证。

数值沿用精确实数抽象。作者源码身份、完整论文/ISA 语义、真实 ABI、编译器和硬件行为包含关系仍未认证。所有 MoE 族特化内容留在各自目录和本组合目录，不进入 Common。
