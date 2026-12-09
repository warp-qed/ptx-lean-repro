# 公共 PTX 模型

这里定义公共程序、局部执行、事件图和一致性。构造定义所需的底层安全引理可以与定义同处；使用侧的共享推导放在 [Common/Proof](../Proof/README.md)。目录归属不表示已接入最终 Consistent；具体接入与限制见 [状态](../../Docs/STATUS.md)。

本索引由 `scripts/generate_module_index.py` 从实际文件生成；统一结构检查验证其同步状态。

## Base

- [Address.lean](Base/Address.lean)
- [Codec.lean](Base/Codec.lean)
- [Finite.lean](Base/Finite.lean)
- [FixedTensorMapInput.lean](Base/FixedTensorMapInput.lean)
- [NativeFloatInput.lean](Base/NativeFloatInput.lean)
- [Packing.lean](Base/Packing.lean)
- [ParameterAddress.lean](Base/ParameterAddress.lean)
- [ParameterImageRules.lean](Base/ParameterImageRules.lean)
- [ParameterInput.lean](Base/ParameterInput.lean)
- [ParameterInputRules.lean](Base/ParameterInputRules.lean)
- [ParameterTensorMapInput.lean](Base/ParameterTensorMapInput.lean)
- [RealFunctions.lean](Base/RealFunctions.lean)
- [Scope.lean](Base/Scope.lean)
- [Value.lean](Base/Value.lean)

## Base/Layouts

- [MmaFragments.lean](Base/Layouts/MmaFragments.lean)
- [Swizzle.lean](Base/Layouts/Swizzle.lean)
- [TensorMap.lean](Base/Layouts/TensorMap.lean)
- [WgmmaDescriptor.lean](Base/Layouts/WgmmaDescriptor.lean)
- [WgmmaFragments.lean](Base/Layouts/WgmmaFragments.lean)
- [WgmmaLayout.lean](Base/Layouts/WgmmaLayout.lean)
- [WgmmaMatrices.lean](Base/Layouts/WgmmaMatrices.lean)
- [WgmmaOperandMap.lean](Base/Layouts/WgmmaOperandMap.lean)

## Composition

- [ProtocolView.lean](Composition/ProtocolView.lean)
- [Sequential.lean](Composition/Sequential.lean)
- [SequentialEntryProtocol.lean](Composition/SequentialEntryProtocol.lean)
- [SequentialTrace.lean](Composition/SequentialTrace.lean)
- [SequentialTraceAPIRules.lean](Composition/SequentialTraceAPIRules.lean)
- [SequentialTraceGraph.lean](Composition/SequentialTraceGraph.lean)
- [SequentialTraceIndexRules.lean](Composition/SequentialTraceIndexRules.lean)
- [SequentialTraceRules.lean](Composition/SequentialTraceRules.lean)

## Events

- [Event.lean](Events/Event.lean)

## Execution

- [Execution.lean](Execution/Execution.lean)
- [Launch.lean](Execution/Launch.lean)
- [Machine.lean](Execution/Machine.lean)
- [RegisterAccess.lean](Execution/RegisterAccess.lean)
- [RegisterMemory.lean](Execution/RegisterMemory.lean)
- [Unified.lean](Execution/Unified.lean)

## MemoryModel

- [ByteGraph.lean](MemoryModel/ByteGraph.lean)
- [ComponentConsistency.lean](MemoryModel/ComponentConsistency.lean)
- [Consistency.lean](MemoryModel/Consistency.lean)

## MemoryModel/Axioms

- [MemoryAxioms.lean](MemoryModel/Axioms/MemoryAxioms.lean)
- [MemoryLaws.lean](MemoryModel/Axioms/MemoryLaws.lean)

## MemoryModel/Protocols

- [AsyncGroups.lean](MemoryModel/Protocols/AsyncGroups.lean)
- [Barrier.lean](MemoryModel/Protocols/Barrier.lean)
- [BulkCompletion.lean](MemoryModel/Protocols/BulkCompletion.lean)
- [CopyMBarrierProtocol.lean](MemoryModel/Protocols/CopyMBarrierProtocol.lean)
- [CopyOrdering.lean](MemoryModel/Protocols/CopyOrdering.lean)
- [LdMatrixProtocol.lean](MemoryModel/Protocols/LdMatrixProtocol.lean)
- [MBarrierCounts.lean](MemoryModel/Protocols/MBarrierCounts.lean)
- [MBarrierLife.lean](MemoryModel/Protocols/MBarrierLife.lean)
- [MBarrierProtocol.lean](MemoryModel/Protocols/MBarrierProtocol.lean)
- [MmaProtocol.lean](MemoryModel/Protocols/MmaProtocol.lean)
- [TmaCompletion.lean](MemoryModel/Protocols/TmaCompletion.lean)
- [WgmmaControl.lean](MemoryModel/Protocols/WgmmaControl.lean)
- [WgmmaProtocol.lean](MemoryModel/Protocols/WgmmaProtocol.lean)
- [WgmmaProtocolCore.lean](MemoryModel/Protocols/WgmmaProtocolCore.lean)
- [WgmmaRegisters.lean](MemoryModel/Protocols/WgmmaRegisters.lean)

## MemoryModel/Relations

- [Communication.lean](MemoryModel/Relations/Communication.lean)
- [CopyAwareCausality.lean](MemoryModel/Relations/CopyAwareCausality.lean)
- [Ordering.lean](MemoryModel/Relations/Ordering.lean)
- [ProxyOrdering.lean](MemoryModel/Relations/ProxyOrdering.lean)
- [RelationWellFormed.lean](MemoryModel/Relations/RelationWellFormed.lean)
- [Relations.lean](MemoryModel/Relations/Relations.lean)
- [WgmmaOrdering.lean](MemoryModel/Relations/WgmmaOrdering.lean)

## Observation

- [Completion.lean](Observation/Completion.lean)
- [Observation.lean](Observation/Observation.lean)

## Semantics

- [AddressConversion.lean](Semantics/AddressConversion.lean)
- [Addressing.lean](Semantics/Addressing.lean)
- [Arithmetic.lean](Semantics/Arithmetic.lean)
- [AsyncCopy.lean](Semantics/AsyncCopy.lean)
- [Atomic.lean](Semantics/Atomic.lean)
- [BulkCopy.lean](Semantics/BulkCopy.lean)
- [CopyMBarrier.lean](Semantics/CopyMBarrier.lean)
- [CvtaParam.lean](Semantics/CvtaParam.lean)
- [IntegerConversion.lean](Semantics/IntegerConversion.lean)
- [LdMatrixMachine.lean](Semantics/LdMatrixMachine.lean)
- [MBarrierMachine.lean](Semantics/MBarrierMachine.lean)
- [Memory.lean](Semantics/Memory.lean)
- [MmaMachine.lean](Semantics/MmaMachine.lean)
- [ProxyFenceMachine.lean](Semantics/ProxyFenceMachine.lean)
- [RealConversion.lean](Semantics/RealConversion.lean)
- [Shuffle.lean](Semantics/Shuffle.lean)
- [SpecialRegisters.lean](Semantics/SpecialRegisters.lean)
- [Tma2D.lean](Semantics/Tma2D.lean)
- [VectorMemory.lean](Semantics/VectorMemory.lean)
- [WgmmaMachine.lean](Semantics/WgmmaMachine.lean)

## Syntax

- [Admission.lean](Syntax/Admission.lean)
- [AsyncTypes.lean](Syntax/AsyncTypes.lean)
- [Instruction.lean](Syntax/Instruction.lean)
- [LdMatrixTypes.lean](Syntax/LdMatrixTypes.lean)
- [MBarrierTypes.lean](Syntax/MBarrierTypes.lean)
- [MmaTypes.lean](Syntax/MmaTypes.lean)
- [ShuffleTypes.lean](Syntax/ShuffleTypes.lean)
- [SpecialRegisterTypes.lean](Syntax/SpecialRegisterTypes.lean)
- [WgmmaTypes.lean](Syntax/WgmmaTypes.lean)
