# 公共 PTX 模型

这里定义公共程序、局部执行、事件图和一致性。构造定义所需的底层安全引理可以与定义同处；使用侧的共享推导放在 [Common/Proof](../Proof/README.md)。目录归属不表示已接入最终 Consistent；具体接入与限制见 [状态](../../Docs/STATUS.md)。

本索引由 `scripts/generate_module_index.py` 从实际文件生成；统一结构检查验证其同步状态。

## 文件与目录导读

目录先说明证明流程中的作用；每个文件再列用途和真实 Lean 声明，便于从文档定位到代码。

| 子目录 | 内容与阅读目的 |
| --- | --- |
| [Base/](Base/) | 值、字节编解码、地址、作用域和启动参数；理解运行状态前先查这里。 |
| [Base/Layouts/](Base/Layouts/) | 矩阵 fragment、tensor-map、WGMMA 描述符与 shared-memory 布局的数学表示。 |
| [Composition/](Composition/) | 顺序启动、原始共同历史及统一一致性；阶段契约与共同图证书各自列明适用范围。 |
| [Events/](Events/) | 实际事件的数据结构；后续字节图和关系都引用这些事件。 |
| [Execution/](Execution/) | 从启动配置和线程状态出发执行指令；这里连接 step、run 和实际事件。 |
| [MemoryModel/](MemoryModel/) | 由执行生成字节图，组合组件约束，并以准入加组件约束定义最终 Consistent。 |
| [MemoryModel/Axioms/](MemoryModel/Axioms/) | 值一致、coherence、atomicity 等内存约束；具体保护条件由源码给出。 |
| [MemoryModel/Protocols/](MemoryModel/Protocols/) | barrier、异步复制、mbarrier、TMA 和矩阵集体指令的完成及同步协议。 |
| [MemoryModel/Relations/](MemoryModel/Relations/) | po、通信、因果、proxy 和 WGMMA 顺序等关系及其基础条件。 |
| [Observation/](Observation/) | 线程完成、API 完成同步与最终内存读取；Post 检查这里得到的结果。 |
| [Semantics/](Semantics/) | 各种指令的局部求值：计算寄存器结果、访存动作和协议事件。 |
| [Syntax/](Syntax/) | 公共指令及操作数类型，并明确哪些指令形式允许进入统一模型。 |

建议先看 `Syntax → Execution → Events → MemoryModel → Observation`，再按需要查布局、组合和共享引理。

## Base

值、字节编解码、地址、作用域和启动参数；理解运行状态前先查这里。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Address.lean](Base/Address.lean) | 地址空间、分配身份、字节位置与地址映射 | `LaunchId`、`ClusterId`、`CTAId` |
| [Codec.lean](Base/Codec.lean) | 标量与符号字节之间的编码和解码 | `bitBytes`、`bitBytes_injective`、`integerBytes` |
| [Finite.lean](Base/Finite.lean) | 有限字节/位向量的基础表示 | `traverseFin`、`EventOrder`、`EventOrder.identity` |
| [FixedTensorMapInput.lean](Base/FixedTensorMapInput.lean) | 固定 tensor-map 输入表示 | `readTensorMap2D`、`readTensorMapInput`、`readTensorMapInput_fixed` |
| [NativeFloatInput.lean](Base/NativeFloatInput.lean) | 原生有限浮点输入到数学数值的转换 | `encoding`、`scale`、`decodeFinite` |
| [Packing.lean](Base/Packing.lean) | 向量或寄存器分量的打包表示 | `FloatFormat.isHalf`、`packedRealBytes`、`packedHalfView` |
| [ParameterAddress.lean](Base/ParameterAddress.lean) | 固定入口参数地址与别名解析 | `parameterAliasWindows`、`parameterAliasOfGlobal`、`entryParameterAddress` |
| [ParameterImageRules.lean](Base/ParameterImageRules.lean) | 固定参数映像的构造性质 | `readBytes_image`、`readValue_image`、`decodeReal_realBytes` |
| [ParameterInput.lean](Base/ParameterInput.lean) | 入口参数映像和直接读取接口 | `EntryParameterImage`、`imageOfBytes`、`byteBits` |
| [ParameterInputRules.lean](Base/ParameterInputRules.lean) | 参数输入读取与映像之间的基础性质 | `readBytes_of_image`、`readValue_sound`、`assembleLittleEndian_getLsbD` |
| [ParameterTensorMapInput.lean](Base/ParameterTensorMapInput.lean) | 按值 tensor-map 参数的输入表示 | `decodeTensorMapFragments`、`decodeTensorMapFragments_sound`、`decodeTensorMapFragments_complete` |
| [RealFunctions.lean](Base/RealFunctions.lean) | 数学实数函数和数值计算抽象 | `RealUnary`、`realUnary`、`real_exp2_positive` |
| [Scope.lean](Base/Scope.lean) | GPU 作用域与线程/CTA 关系 | `Scope`、`Scope.includes`、`Scope.includes_self` |
| [Value.lean](Base/Value.lean) | 寄存器值、类型、符号字节和 Oracle 回答类型 | `FloatFormat`、`FloatFormat.bytes`、`FloatFormat.bytes_positive` |

## Base/Layouts

矩阵 fragment、tensor-map、WGMMA 描述符与 shared-memory 布局的数学表示。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [MmaFragments.lean](Base/Layouts/MmaFragments.lean) | MMA 寄存器 fragment 的坐标表示 | `MatrixPosition`、`mma16816A`、`mma16816B` |
| [Swizzle.lean](Base/Layouts/Swizzle.lean) | shared-memory 地址 swizzle 变换 | `Swizzle16Mode`、`Swizzle16Mode.sourceMask`、`Swizzle16Mode.targetMask` |
| [TensorMap.lean](Base/Layouts/TensorMap.lean) | tensor-map 的数学描述与地址计算 | `TensorElementType`、`TensorElementType.bytes`、`TensorElementType.transportSupported` |
| [WgmmaDescriptor.lean](Base/Layouts/WgmmaDescriptor.lean) | WGMMA shared-memory 描述符字段与解码 | `WgmmaDescriptor`、`WgmmaDescriptorFields`、`WgmmaDescriptor.fields` |
| [WgmmaFragments.lean](Base/Layouts/WgmmaFragments.lean) | WGMMA 累加器 fragment 布局 | `WgmmaN`、`WgmmaN.columns`、`WgmmaN.accumulators` |
| [WgmmaLayout.lean](Base/Layouts/WgmmaLayout.lean) | WGMMA shared-memory 地址布局 | `WgmmaMajor`、`WgmmaElementSize`、`WgmmaElementSize.bytes` |
| [WgmmaMatrices.lean](Base/Layouts/WgmmaMatrices.lean) | WGMMA 矩阵形状和数值组织 | `wgmma64AValue`、`wgmma64BValue`、`wgmmaSign` |
| [WgmmaOperandMap.lean](Base/Layouts/WgmmaOperandMap.lean) | WGMMA 操作数坐标到地址的映射 | `WgmmaN.columns_positive`、`wgmma64B`、`wgmma64BOwner` |

## Composition

顺序启动、原始共同历史及统一一致性；阶段契约与共同图证书各自列明适用范围。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [ProtocolView.lean](Composition/ProtocolView.lean) | 共同历史图的按启动协议视图 | `EventOrigin.owningLaunch`、`protocolPlaceholder`、`Event.forLaunchProtocols` |
| [Sequential.lean](Composition/Sequential.lean) | 顺序 Kernel 的执行和契约组合结构 | `SequentialHistory`、`SequentialExecution`、`SequentialStageContract` |
| [SequentialEntryProtocol.lean](Composition/SequentialEntryProtocol.lean) | 顺序启动入口协议和支持条件 | `KernelLaunch.entryParameterByte`、`KernelLaunch.EntryTensorMapOperation`、`ExecutionCandidate.ImmutableEntryTensorMaps` |
| [SequentialMemory.lean](Composition/SequentialMemory.lean) | 共同历史的分配身份、存活区间与实际初始化来源 | `SequentialInitializationSource`、`SequentialAllocationLifetime`、`SequentialAllocationLifetime.activeAt` |
| [SequentialMemoryAdmission.lean](Composition/SequentialMemoryAdmission.lean) | 资源所有权、私有/持久生命周期及实际 Observer 输入交接准入 | `StorageResourceOwner`、`MemorySpace.resourceOwner`、`StorageResourceOwner.isPrivate` |
| [SequentialMemoryGraph.lean](Composition/SequentialMemoryGraph.lean) | 把分配和初始映像接到原公共图，并显式要求实际访问覆盖 | `eventContexts`、`graph`、`Covers` |
| [SequentialStage.lean](Composition/SequentialStage.lean) | 单次启动输入、原契约计划和共同流控制准入 | `SequentialStage`、`SequentialStage.globalByte`、`SequentialStage.entryParameterByte` |
| [SequentialTrace.lean](Composition/SequentialTrace.lean) | 阶段契约历史与原始 trace 的证书、完成及直接交接转换桥 | `LocalCertificates`、`toCertifiedHistory`、`SequentialHistory.toTrace` |
| [SequentialTraceAPIRules.lean](Composition/SequentialTraceAPIRules.lean) | 顺序历史的 API 控制边性质 | `locate_snapshot`、`snapshots_length`、`locate_stage_bound` |
| [SequentialTraceCore.lean](Composition/SequentialTraceCore.lean) | 未筛选的逐启动候选、实际输入、全局事件与 API 边 | `SequentialSnapshot`、`SequentialSnapshot.events`、`SequentialSnapshot.launch` |
| [SequentialTraceGraph.lean](Composition/SequentialTraceGraph.lean) | 顺序历史到公共事件图/字节图的连接 | `firstLayout`、`eventContexts`、`graph` |
| [SequentialTraceIndexRules.lean](Composition/SequentialTraceIndexRules.lean) | 历史事件的共享编号与反向查找 | `locate_eventIndex`、`locate_injective`、`locate_at_stage` |
| [SequentialTraceRules.lean](Composition/SequentialTraceRules.lean) | 历史事件和各启动来源之间的基础性质 | `SequentialSnapshot.locations_events`、`SequentialSnapshot.locations_length`、`SequentialLocatedEvent.afterStage_event` |
| [TensorMapSourceProtocol.lean](Composition/TensorMapSourceProtocol.lean) | 公共TMA实际输入来源、合法描述符存储及完整事件构造的源协议；不指定期望map或读值 | `TensorMapSourceSpace`、`MachineState.TensorMapInputSource`、`MachineState.TmaSourceProvenance` |

## Events

实际事件的数据结构；后续字节图和关系都引用这些事件。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Event.lean](Events/Event.lean) | 访存、控制、同步和集体事件类型 | `ProgramPoint`、`ProgramPoint.before`、`ProgramPoint.before_irreflexive` |

## Execution

从启动配置和线程状态出发执行指令；这里连接 step、run 和实际事件。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Execution.lean](Execution/Execution.lean) | 线程有限运行、候选执行和原始执行图 | `KernelLaunch`、`ExecutionCandidate`、`finalState` |
| [Launch.lean](Execution/Launch.lean) | 程序、启动几何、初始内存和线程坐标 | `Dim3`、`Dim3.volume`、`Coord3` |
| [Machine.lean](Execution/Machine.lean) | 线程状态、机器错误及 Oracle 读取接口 | `MachineFault`、`MachineStatus`、`MachineState` |
| [RegisterAccess.lean](Execution/RegisterAccess.lean) | 指令使用/写入寄存器的表示 | `RegisterFootprint`、`Operand.registers`、`MemoryOperand.registers` |
| [RegisterMemory.lean](Execution/RegisterMemory.lean) | 寄存器读取和更新的公共操作 | `integerMemoryWidth`、`memoryInstructionSigned`、`RegisterScalarLoad` |
| [Unified.lean](Execution/Unified.lean) | 统一 step/run 及各指令局部求值器的连接 | `BarrierMode`、`BarrierInstruction`、`Opcode` |

## MemoryModel

由执行生成字节图，组合组件约束，并以准入加组件约束定义最终 Consistent。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [ByteGraph.lean](MemoryModel/ByteGraph.lean) | 把实际执行访问展开为字节级图 | `MemoryAccess`、`atAddress`、`atPhysical` |
| [ComponentConsistency.lean](MemoryModel/ComponentConsistency.lean) | 同一候选、同一见证下的 22 项组件约束 | `ConsistencyWitness`、`graph`、`base` |
| [Consistency.lean](MemoryModel/Consistency.lean) | 准入检查与组件约束组成的最终 Consistent | `Consistent`、`Consistent.context_components`、`Consistent.context_witness` |
| [ExecutionContext.lean](MemoryModel/ExecutionContext.lean) | 单启动和原始共同历史的统一一致性输入域 | `ExecutionContext`、`graph`、`threads` |

## MemoryModel/Axioms

值一致、coherence、atomicity 等内存约束；具体保护条件由源码给出。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [MemoryAxioms.lean](MemoryModel/Axioms/MemoryAxioms.lean) | 字节内存公理及其适用保护 | `CoherenceComparability`、`CoherenceRaceFreedom`、`EnabledMemoryLaws` |
| [MemoryLaws.lean](MemoryModel/Axioms/MemoryLaws.lean) | 内存约束供模型构造使用的基础法则 | `ReadSourceLaw`、`ValueAgreement`、`CoherenceStructure` |

## MemoryModel/Protocols

barrier、异步复制、mbarrier、TMA 和矩阵集体指令的完成及同步协议。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AsyncGroups.lean](MemoryModel/Protocols/AsyncGroups.lean) | 异步提交组和等待约束 | `EventOrigin.asyncIdentity`、`asyncIssue`、`asyncWait` |
| [Barrier.lean](MemoryModel/Protocols/Barrier.lean) | CTA barrier 的匹配与同步 | `barrierArrival`、`barrierReturn`、`BarrierUse.validCount` |
| [BulkCompletion.lean](MemoryModel/Protocols/BulkCompletion.lean) | bulk copy 完成与读完成协议 | `bulkCompleteTxOf`、`BulkCompletionProtocol`、`observesBulkCompletion` |
| [CopyMBarrierProtocol.lean](MemoryModel/Protocols/CopyMBarrierProtocol.lean) | 异步复制与 mbarrier 的联合协议 | `copyMBarrierArrivalOf`、`copyMBarrierReserveOf`、`CopyMBarrierProtocol` |
| [CopyOrdering.lean](MemoryModel/Protocols/CopyOrdering.lean) | 复制动作与访问的顺序要求 | `copyIssueOrder`、`copyReadWriteOrder`、`copyGroupCompletionOrder` |
| [LdMatrixProtocol.lean](MemoryModel/Protocols/LdMatrixProtocol.lean) | ldmatrix 线程供应者与集体匹配约束 | `ldMatrixComponentIndex`、`ldMatrixExpectedAddress`、`LdMatrixMatching` |
| [MBarrierCounts.lean](MemoryModel/Protocols/MBarrierCounts.lean) | mbarrier 计数和 transaction 预算 | `MBarrierLayout`、`MBarrierLayout.arrivalLimit`、`mbarrierTransactionLimit` |
| [MBarrierLife.lean](MemoryModel/Protocols/MBarrierLife.lean) | mbarrier 生命周期及阶段 | `MBarrierLife`、`MBarrierLife.initial`、`MBarrierLifeFault` |
| [MBarrierProtocol.lean](MemoryModel/Protocols/MBarrierProtocol.lean) | mbarrier 初始化、到达与等待的联合约束 | `MBarrierMatching`、`mbarrier`、`mbarrierPosition` |
| [MmaProtocol.lean](MemoryModel/Protocols/MmaProtocol.lean) | MMA 集体参与和数据约束 | `Mma16816Matching`、`Mma16816Group`、`mma16816` |
| [TmaCompletion.lean](MemoryModel/Protocols/TmaCompletion.lean) | TMA 搬运和完成约束 | `tmaDescriptorReadOf`、`tmaDescriptorAcquiringCompletion`、`tmaDescriptorCompletionCause` |
| [WgmmaControl.lean](MemoryModel/Protocols/WgmmaControl.lean) | WGMMA issue/commit/wait 控制结构 | `WgmmaControlMatching`、`WgmmaControlGroup`、`wgmmaControl` |
| [WgmmaProtocol.lean](MemoryModel/Protocols/WgmmaProtocol.lean) | WGMMA 联合协议条件 | `wgmmaGroupInputsUntainted`、`wgmmaGroupRegisterSafe`、`wgmmaGroupSynchronized` |
| [WgmmaProtocolCore.lean](MemoryModel/Protocols/WgmmaProtocolCore.lean) | WGMMA 协议的基础组成 | `WgmmaMatching`、`WgmmaGroup`、`wgmmaIssue` |
| [WgmmaRegisters.lean](MemoryModel/Protocols/WgmmaRegisters.lean) | WGMMA 寄存器使用和同步条件 | `WgmmaIssueRecord.accumulatorRegisters`、`WgmmaIssueRecord.fragmentRegisters`、`WgmmaIssueRecord.protectedRegisters` |

## MemoryModel/Relations

po、通信、因果、proxy 和 WGMMA 顺序等关系及其基础条件。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Communication.lean](MemoryModel/Relations/Communication.lean) | rf/co/fr 等通信关系 | `facetCommunication`、`communication`、`communication_iff_facets_of_separate` |
| [CopyAwareCausality.lean](MemoryModel/Relations/CopyAwareCausality.lean) | 带复制和完成机制的因果关系 | `copyAwareOrder`、`copyAwareBaseCausality`、`copyAwareProxyPreserved` |
| [Ordering.lean](MemoryModel/Relations/Ordering.lean) | 基础顺序与同步关系 | `scope`、`proxy`、`hasRelease` |
| [ProxyOrdering.lean](MemoryModel/Relations/ProxyOrdering.lean) | proxy fence 与跨 proxy 的顺序路径 | `accessesAddress`、`memoryProxy`、`sameCTA` |
| [RelationWellFormed.lean](MemoryModel/Relations/RelationWellFormed.lean) | 关系端点与见证的良构条件 | `rfEndpoints`、`coEndpoints`、`uniqueAsyncOrigins` |
| [Relations.lean](MemoryModel/Relations/Relations.lean) | 关系、闭包及组合的基础工具 | `Rel`、`union`、`inter` |
| [WgmmaOrdering.lean](MemoryModel/Relations/WgmmaOrdering.lean) | WGMMA 访问及完成的顺序关系 | `wgmmaReadOf`、`wgmmaProxyFenceOrder`、`wgmmaAwareBaseCausality` |

## Observation

线程完成、API 完成同步与最终内存读取；Post 检查这里得到的结果。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Completion.lean](Observation/Completion.lean) | 线程退出与完成条件 | `asynchronous_completion_sw`、`boundary_observer_completion_sw`、`asynchronous_cause_to_observer` |
| [Observation.lean](Observation/Observation.lean) | Observer 事件、观察执行和最终内存 | `GlobalObservationSite`、`GlobalObservationDomain`、`singletonFootprint` |

## Semantics

各种指令的局部求值：计算寄存器结果、访存动作和协议事件。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AddressConversion.lean](Semantics/AddressConversion.lean) | 地址空间转换的局部求值与事件生成 | `CvtaDirection`、`ordinaryCvtaSpace`、`AddressConversionInstruction` |
| [Addressing.lean](Semantics/Addressing.lean) | 访存地址解析的局部求值与事件生成 | `AddressWidth`、`AddressWidth.bits`、`AddressWidth.truncate` |
| [Arithmetic.lean](Semantics/Arithmetic.lean) | 标量算术的局部求值与事件生成 | `SignedDivisionRounding`、`Integer16Execution`、`narrow` |
| [AsyncCopy.lean](Semantics/AsyncCopy.lean) | cp.async的局部求值与事件生成 | `CopySize`、`CopySize.bytes`、`CopySize.positive` |
| [Atomic.lean](Semantics/Atomic.lean) | 原子读改写的局部求值与事件生成 | `AtomicOperator`、`ScalarAtomic`、`scalarAtomicForm` |
| [BulkCopy.lean](Semantics/BulkCopy.lean) | bulk copy的局部求值与事件生成 | `BulkCopyRoute`、`BulkCopyRoute.source`、`BulkCopyRoute.destination` |
| [CopyMBarrier.lean](Semantics/CopyMBarrier.lean) | 复制与 mbarrier 操作的局部求值与事件生成 | `CopyMBarrierInstruction`、`evalCopyMBarrier` |
| [CvtaParam.lean](Semantics/CvtaParam.lean) | 参数地址转换的局部求值与事件生成 | `CvtaParamInstruction`、`evalCvtaParam` |
| [IntegerConversion.lean](Semantics/IntegerConversion.lean) | 整数转换的局部求值与事件生成 | `IntegerConversion`、`IntegerConversion.apply`、`unsigned_32_to_64_value` |
| [LdMatrixMachine.lean](Semantics/LdMatrixMachine.lean) | ldmatrix的局部求值与事件生成 | `LdMatrixInstruction`、`checkLdMatrixAllLaneAddress`、`evalLdMatrix` |
| [MBarrierMachine.lean](Semantics/MBarrierMachine.lean) | mbarrier的局部求值与事件生成 | `MBarrierOpcode`、`MBarrierInstruction`、`MBarrierInstruction.formValid` |
| [Memory.lean](Semantics/Memory.lean) | 普通访存的局部求值与事件生成 | `MemoryOperand`、`ScalarLoad`、`ScalarStore` |
| [MmaMachine.lean](Semantics/MmaMachine.lean) | MMA的局部求值与事件生成 | `Mma16816Instruction`、`packedHalf`、`writeRegisters` |
| [ProxyFenceMachine.lean](Semantics/ProxyFenceMachine.lean) | proxy fence的局部求值与事件生成 | `AsyncFenceSpace`、`AsyncFenceSpace.domain`、`ProxyFenceInstruction` |
| [RealConversion.lean](Semantics/RealConversion.lean) | 实数转换的局部求值与事件生成 | `RealConversionInstruction`、`realConversionForm`、`evalRealConversion` |
| [Shuffle.lean](Semantics/Shuffle.lean) | warp shuffle的局部求值与事件生成 | `ShuffleInstruction`、`evalShuffle`、`Event.shuffle` |
| [SpecialRegisters.lean](Semantics/SpecialRegisters.lean) | 特殊寄存器的局部求值与事件生成 | `HardwarePlacementWitness`、`HardwarePlacementWitness.empty`、`placementRead` |
| [TensorMapReplace.lean](Semantics/TensorMapReplace.lean) | 整个128B弱描述符的global-address字段更新、空间/写保护检查及真实读写事件 | `TensorMapReplaceInstruction`、`tensorMapObjectBytes`、`tensorMapReplaceSpace` |
| [Tma2D.lean](Semantics/Tma2D.lean) | 二维 TMA的局部求值与事件生成 | `Tma2DInstruction`、`tma2DEvents`、`tma2DEvents_data_issue` |
| [VectorMemory.lean](Semantics/VectorMemory.lean) | 向量访存的局部求值与事件生成 | `OrdinaryVectorCount`、`OrdinaryVectorCount.lanes`、`OrdinaryVectorCount.positive` |
| [WgmmaMachine.lean](Semantics/WgmmaMachine.lean) | WGMMA的局部求值与事件生成 | `wgmmaScaleD`、`wgmmaReadEvent`、`wgmmaSharedRead` |

## Syntax

公共指令及操作数类型，并明确哪些指令形式允许进入统一模型。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [Admission.lean](Syntax/Admission.lean) | 支持形式、目标和协议的明确准入/拒绝 | `foundationIntegerWidth`、`foundationMemoryType`、`foundationOrdinaryMemoryType` |
| [AsyncTypes.lean](Syntax/AsyncTypes.lean) | 异步操作的公共参数和操作类型 | `AsyncFamily`、`AsyncCompletionKind`、`AsyncIdentity` |
| [Instruction.lean](Syntax/Instruction.lean) | 公共指令和操作数表示 | `Register`、`SpecialRegister`、`specialRegisterValue` |
| [LdMatrixTypes.lean](Syntax/LdMatrixTypes.lean) | ldmatrix的公共参数和操作类型 | `LdMatrixCount`、`LdMatrixCount.registers`、`LdMatrixCount.bounds` |
| [MBarrierTypes.lean](Syntax/MBarrierTypes.lean) | mbarrier的公共参数和操作类型 | `MBarrierPhaseKind`、`MBarrierWaitTarget`、`MBarrierWaitTarget.isParity` |
| [MmaTypes.lean](Syntax/MmaTypes.lean) | MMA的公共参数和操作类型 | `realFinSum`、`Mma16816Record`、`mma16816AValue` |
| [ShuffleTypes.lean](Syntax/ShuffleTypes.lean) | warp shuffle的公共参数和操作类型 | `ShuffleMode`、`ShuffleControl`、`shufflePartner` |
| [SpecialRegisterTypes.lean](Syntax/SpecialRegisterTypes.lean) | 特殊寄存器的公共参数和操作类型 | `PlacementRegister`、`PlacementReadRecord` |
| [WgmmaTypes.lean](Syntax/WgmmaTypes.lean) | WGMMA的公共参数和操作类型 | `WgmmaControlKind`、`WgmmaControlRecord`、`wgmmaThreadLane` |
