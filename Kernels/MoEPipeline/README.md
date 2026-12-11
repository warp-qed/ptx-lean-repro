# MoE 三阶段实际 Kernel 组合

## 1. Kernel Overview

依次运行真实的 MoERouting、MoEExperts、MoECombine：比较分数选择专家，选中专家计算内积，未选专家写零，最后逐元素合并。此目录是三个 Kernel 的组合，不计作新的独立 Kernel。

### 文件与目录导读

| 文件或文件组 | 用途 |
| --- | --- |
| [NativeBuffersProof.lean](NativeBuffersProof.lean) | 五块外部有限binary32输入经原arena初始化流入口，推导原InitialSpec，证明Route/E0/E1/Y保持任意base。 |
| [NativeSourceProof.lean](NativeSourceProof.lean) | 三份实际host参数缓冲区对任意阶段输入解码为原共同历史使用的相同启动；内部不重跑设备输入初始化。 |
| [NativeCertificate.lean](NativeCertificate.lean) | 将原生流入口/host参数连接原共同图全称正确性、同候选Consistent/Complete和独立Pre可满足性。 |
| [NativeAllocationProof.lean](NativeAllocationProof.lean) | 从分配表检查接五块外部输入和三个实际host启动，再连接原SAME22共同历史；内部阶段不重新初始化设备输入，另有独立Pre实例。 |
| [ArenaNativeAllocationRules.lean](ArenaNativeAllocationRules.lean) | 本组合专用的九个持久分配视图、可变长度/空视图兼容性、查表与原arena布局对应，以及逐启动私有参数视图。 |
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
| [ArenaAddressProof.lean](ArenaAddressProof.lean) | 从本组合的实际 arena 布局恢复虚拟地址来源，证明该 arena 内映射的单射性；不限制公共 PTX 的地址别名。 |
| [HistoryWriterUniquenessProof.lean](HistoryWriterUniquenessProof.lean) | 将各阶段写事件唯一性提升到同一共同图，证明一个物理字节至多有一个实际写事件，且其载荷唯一。 |
| [HistoryObserverValueProof.lean](HistoryObserverValueProof.lean) | 在同一公共见证上推导 Observer 无 taint；写者完成后的 Observer 读实际写值，写者启动前读共同初始映像。 |
| [HistoryRawReadOrderingProof.lean](HistoryRawReadOrderingProof.lean) | 从实际线程开始、退出与阶段 API 边界推导跨阶段普通读写的双向 cause，为后续生产/消费读值证明提供顺序。 |
| [HistoryProducerReadProof.lean](HistoryProducerReadProof.lean) | 从具体 load 的原生读范围推导生产者阶段、无竞争/taint 和实际生产者读值；范围分类是调用侧必须证明的事实，不加入 Kernel Pre。 |
| [HistoryProducedInputProof.lean](HistoryProducedInputProof.lean) | 将 Experts 的 route load 和 Combine 的两个输入 load 的完整四字节访问接入同一共同图的生产者读值推导。 |
| [HistoryLocalReadProof.lean](HistoryLocalReadProof.lean) | 将真实子执行中的只读输入读取提升到共同图，读值对应流入口唯一 W0。 |
| [HistoryRoutingValueProof.lean](HistoryRoutingValueProof.lean) | 从原始分数字节推导实际 Routing 比较操作数及真实 route store 的数学值。 |
| [HistoryExpertRouteValueProof.lean](HistoryExpertRouteValueProof.lean) | 连接实际 Routing store 与 Experts 的实际 route load，推出同一共同见证下读取的原始专家选择。 |
| [HistoryExpertInputValueProof.lean](HistoryExpertInputValueProof.lean) | 从同一共同图的流入口 W0 推导 Experts 的实际 token 和权重读取值。 |
| [HistoryExpertProductProof.lean](HistoryExpertProductProof.lean) | 沿实际 HistoryValid 循环与真实 load 事件归纳，得到部分内积及完成内积。 |
| [HistoryExpertOutputValueProof.lean](HistoryExpertOutputValueProof.lean) | 结合实际 route 选择和内积，推出选中专家写内积、未选专家写零的数学值。 |
| [HistoryExpertProducerProof.lean](HistoryExpertProducerProof.lean) | 将数学结果连接到实际共同图中每个专家矩阵单元的真实 store。 |
| [HistoryCombineValueProof.lean](HistoryCombineValueProof.lean) | 证明 Combine 的真实输入 load 消费实际专家矩阵 store；不预设局部输入初始化。 |
| [HistoryCombineProducerProof.lean](HistoryCombineProducerProof.lean) | 将实际加法与原矩阵规格连接，找到每个最终输出单元的真实共同图 store。 |
| [HistorySnapshotProof.lean](HistorySnapshotProof.lean) | 从原始三阶段轨迹恢复各实际 Kernel 启动和候选；不使用局部 Consistent 筛选。 |
| [HistoryCorrectnessProof.lean](HistoryCorrectnessProof.lean) | 用同一共同见证、真实输出 store 和最终 Observer 推出原 FinalSpec，并证明统一流 Consistent 下的全称正确性。 |
| [HistoryCandidateProof.lean](HistoryCandidateProof.lean) | 为每个原始 Pre 构造真实三阶段候选、实际交接、局部构造证据和启动归属；不限制全称证明的原始轨迹。 |
| [HistoryWitnessRelationsProof.lean](HistoryWitnessRelationsProof.lean) | 在同一实际共同图上定义逐 read 的 rf、初值先于唯一 store 的 co 及原协议匹配；证明端点和内存构造连接。 |
| [HistoryWitnessProtocolsProof.lean](HistoryWitnessProtocolsProof.lean) | 保留原全部22项字段，复用实际普通事件的协议证明；程序点与内存义务由独立证明补齐。 |
| [HistoryWitnessIdentityProof.lean](HistoryWitnessIdentityProof.lean) | 从各实际候选与互异启动推出共同程序点唯一性和实际单写者性质。 |
| [HistoryWitnessOrderProof.lean](HistoryWitnessOrderProof.lean) | 证明实际共同 po、completion、API/输出切面 base 与完整 proxy/cause 公式均沿共同索引递增。 |
| [HistoryWitnessPayloadProof.lean](HistoryWitnessPayloadProof.lean) | 核对每个实际读取与根/私有出生 W0 或更早实际 store 的字节值；不把阶段间输入重新初始化。 |
| [HistoryNonvacuityProof.lean](HistoryNonvacuityProof.lean) | 组装同一实际共同候选的全部22项、Consistent、Complete 与原 FinalSpec；对每个原 Pre 证明联合非空洞性。 |
| [HistoryCorrectnessCertificate.lean](HistoryCorrectnessCertificate.lean) | 共同历史全称正确性、同候选逐 Pre 联合非空洞性及独立原 Pre 可满足性的统一检查入口。 |
| [HistoryMemoryRaceProof.lean](HistoryMemoryRaceProof.lean) | 推导整个实际共享图的原 noMixedSizeRace 保护，并在同一 CandidateConstraints 见证上启用原内存法则。 |
| [HistoryObservationProof.lean](HistoryObservationProof.lean) | 证明统一流导出的每个 arena 字节等于实际终端映像，并保持原 FinalSpec；此对应不代替共同历史正确性。 |
| [HandoffRulesProof.lean](HandoffRulesProof.lean) | 证明阶段间实际内存交接所需的性质。 |
| [ArenaObservationProof.lean](ArenaObservationProof.lean) | MoE 族专用的 arena 观察/frame 引理；仅供实际三个阶段与组合复用。 |

建议阅读顺序：`Arena.lean` → `StageSpecificationsProof.lean` → `StageBindingsProof.lean` → `ConfigurationProof.lean` → 三个阶段契约 → `Proof.lean`/`Certificate.lean`。实际 PTX 保存在三个阶段自己的目录。

若从同一共同模型的最终结论开始阅读，先看 [HistoryCorrectnessCertificate.lean](HistoryCorrectnessCertificate.lean)，再分别进入 [HistoryCorrectnessProof.lean](HistoryCorrectnessProof.lean) 的全称输出推导和 [HistoryNonvacuityProof.lean](HistoryNonvacuityProof.lean) 的逐 Pre 共同见证构造。前者从任意统一 Consistent/Complete 轨迹推导输出；后者构造一个实际轨迹并逐项证明同一见证的全部22项约束。两条证明共用原 Config.Valid、InitialSpec 和同一公共解释器。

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

流入口可由NativeBuffersProof接收Score0/Score1、X、W0/W1五块实际有限binary32数组，经原arena写入；不提交Route/E0/E1/Y作为外部输入。NativeSourceProof把28/60/32字节host参数接到原三个实际启动。内部交接仍使用原SequentialTrace与同一共同图，不重新调用设备输入初始化；因此不要求把数学中间结果重新编码为有限浮点输入。NativeCertificate检查这一入口到原共同历史证书的连接；IEEE算术、驱动和硬件仍为另行记录的边界。

## 5. Preconditions

输入条件是 `Config.Valid` 与 `InitialSpec`，覆盖启动/arena 合法性及原数学输入编码。这里不假设正确 Oracle、最终输出或人为选择的 rf/co 连线。每个阶段的原 Pre 由上一阶段的真实结果与 frame 推导。

## 6. Postconditions

最终 `FinalSpec` 描述选择专家后的矩阵乘输出，见 [StageSpecificationsProof.lean](StageSpecificationsProof.lean)。它不作为执行或 Observer 的定义。

## 7. Functional Correctness Proof

### 7.1 Execution Trace

[Proof.lean](Proof.lean)中的 `MoEPipeline.stages` 明确列出三个实际阶段。`MoEPipeline.actual_derivation` 用三个原阶段契约组成 `SequentialDerivation`，每个阶段仍执行公共 step/run。

### 7.2 Event Structure

各阶段的事件来自自身的实际公共解释器和 Observer，详见对应 Kernel README。原阶段契约组合保留每阶段统一 Consistent/Complete 的证明，不用中间数学断言替换事件。新增共同历史准入直接量化原始实际轨迹，不先用局部 Consistent 筛选它。完整共同历史的22项组装另由 `HistoryNonvacuityProof.lean` 完成，不以阶段契约代替。

### 7.3 Relation Reasoning

[RoutingContractProof.lean](RoutingContractProof.lean)、[ExpertsContractProof.lean](ExpertsContractProof.lean)、[CombineContractProof.lean](CombineContractProof.lean)分别给出 `routing_contract`、`experts_contract`、`combine_contract`。它们复用三个 Kernel 从公共一致性约束得到的结论，再证明交接后的下一阶段原 Pre。

### 7.4 Oracle Reasoning

Oracle 的数值和性质由各阶段原证明从统一内存/协议约束推导；组合层只使用已证明的契约，不新增“Oracle 正确”的启动假设。

### 7.5 Computational Correctness

实际路由输出建立 `RoutedSpec`；专家阶段建立 `ExpertSpec`；合并阶段由两个实际专家输出推出 `FinalSpec`。这些中间断言仅用于契约组合。

### 7.6 Observer Reasoning

阶段间传递的是前一阶段真实 `observe`。最终 `MoEPipeline.universal_correctness` 对任意满足初始规格的 `SequentialExecution` 推出 `FinalSpec`，所用公共组合规则见 [Sequential.lean](../../Common/PTX/Composition/Sequential.lean)。

共同图的另一条已验主线由 `actual_history_universal_correctness` 给出：直接量化原始实际轨迹，使用同一统一 Consistent 见证恢复所有阶段的真实读值、算术和写入，再约束最终 Observer；该证明不借助局部 Consistent。

## 8. Non-vacuity Proof

[Proof.lean](Proof.lean)中的 `MoEPipeline.joint_nonvacuity` 对每个有效配置和满足初始规格的输入，构造存在的完整 `SequentialExecution` 及其最终规格。它组合各阶段同候选 Consistent/Complete 见证；不证明所有执行终止。共同图的 `actual_history_joint_nonvacuity` 另为每个原 Pre 构造一个实际 raw trace，并证明同一共同见证满足全部22项、Consistent 和 Complete；其最终输出由共同图全称定理推出。构造时复用各阶段候选及已验局部证据，全称定理不要求局部 Consistent。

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

共同图的三项检查由 [HistoryCorrectnessCertificate.lean](HistoryCorrectnessCertificate.lean) 提供：`actual_history_universal_correctness`、`actual_history_joint_nonvacuity`、`actual_history_correctness_and_nonvacuity` 和原 `demo_pre_satisfiable`。同一共同图证书与阶段契约证书分别列明；源码验证范围和整合 pending 状态见验证记录。

## 11. Assumptions and Limitations

实际阶段契约证书保持。共同历史已从真实九缓冲区 arena、三个原阶段和实际交接证明完整 SourceAdmitted、ExecutionContext.Admitted 及终端 Observer 对应：持久分配使用原 arena 身份，三次启动的原参数分配3分别映射到10/11/12，只读取各次真实入口映像。

这里的 DirectHandoffs 是原固定布局阶段接口的真实交接条件，不是新增的 Kernel Pre，也不要求局部 Consistent、正确 Oracle、noMixed 或预设输出。通用流接口仍按 InputFraming 检查归一化交接，未被缩窄成只能使用 DirectHandoffs。

Observer 与任意阶段实际写入的顺序已在同一共享图上推导，覆盖非相邻阶段及无输出元素的中间阶段。由此和实际对齐 global32 访问、参数区无写入，已证明整个共享图的原 noMixedSizeRace，并从同一 CandidateConstraints 启用原内存法则；保护未加入 Pre。

分数、token 和权重区已由实际写入区域证明为只读；同一共同见证上的原来源/值法则因而推出它们在任意阶段的实际读值等于流入口真实 W0。较早 Observer 不能选择未来写入为读源，写入完成后的 Observer 也不能选择陈旧 W0。

共同图的每字节写事件及载荷唯一性、实际 Observer 的无 taint 和写入前后读值，以及跨阶段实际普通读写顺序已证明。这些推导使用同一共同候选的原程序点/内存法则，不从全图保护直接假定局部 Consistent；Experts 的存储时钟从同一次真实线程执行恢复，不预设路由结果。

具体 route load 和 Combine 输入 load 的全部四字节范围已核对，生产者/消费者的字节值对应已在同一图上推导。Routing 的真实比较操作数、route store 的原始数学值，以及 Experts 实际 route load 的选择值也已证明。它们只使用原始分数初始化，不假定任何子执行局部 Consistent。

Experts 实际内积、未选专家写零、各矩阵单元的实际生产 store，以及 Combine 对这些产物的读取和实际求和均已连接到原数学规格。最终 Observer 的值也已从同一共同图的原内存法则推出；[HistoryCorrectnessProof.lean](HistoryCorrectnessProof.lean) 已证明原 InitialSpec、统一流 Consistent 和 Complete 下的全称 FinalSpec，不假定局部 Consistent。

共同 rf/co/sc/匹配及原全部22项现已在同一个实际候选上构造；原 Config.Valid 与 InitialSpec 下的全称正确性、逐 Pre 联合非空洞性和独立 Pre 可满足性已闭环。这里选择的是实际读取之前的唯一 store，否则保留根/私有出生 W0；前向 from-read 并非空关系。共同图的完整证书已在当前公共模型下整合重验；检查范围和源码依赖见当前验证记录。真实 allocator/relocation 的原生来源及可变 global tensor-map 跨启动缓存历史仍未认证。

数值沿用精确实数抽象。作者源码身份、完整论文/ISA 语义、真实 ABI、编译器和硬件行为包含关系仍未认证。所有 MoE 族特化内容留在各自目录和本组合目录，不进入 Common。
