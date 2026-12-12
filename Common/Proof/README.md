# 公共证明引理

这里放所有 Kernel 可复用、且不包含固定 Kernel 布局或规约的推导。模型定义来自 [Common/PTX](../PTX/README.md)。Correspondence 中的替代表达和双向证明用于语义审核，不是第二套执行器或一致性公理。

本索引由 `scripts/generate_module_index.py` 从实际文件生成；统一结构检查验证其同步状态。

## 文件与目录导读

目录先说明证明流程中的作用；每个文件再列用途和真实 Lean 声明，便于从文档定位到代码。

| 子目录 | 内容与阅读目的 |
| --- | --- |
| [Composition/](Composition/) | 按启动投影协议视图、复用集体约束，并保持共同图的执行和内存性质。 |
| [Correspondence/](Correspondence/) | 用独立表达比较当前模型和规范条款；Specification 给出比较对象，Correspondence 给出适用范围内的推导。 |
| [Execution/Collectives/](Execution/Collectives/) | 复制、barrier、mbarrier、TMA、ldmatrix、MMA 和 WGMMA 的实际事件及数据来源推导。 |
| [Execution/Memory/](Execution/Memory/) | 实际 load/store、固定参数、普通输入、字节宽度和事件来源的推导。 |
| [Execution/State/](Execution/State/) | 状态、寄存器读写、frame、控制事件与启动归属等运行性质。 |
| [Execution/Trace/](Execution/Trace/) | 实际 run 的 PC、时钟、事件索引、源码身份和程序身份性质。 |
| [Observation/](Observation/) | 实际前缀与 Observer 读取区间性质；用于从输出写入推导最终内存。 |
| [Relations/](Relations/) | 从既有通信、cause、scope 和 proxy 条件推导顺序、读源排除及 race 性质。 |
| [Values/](Values/) | 有限数值、编码、16 位规范化、实数转换与 swizzle 范围的数学引理。 |
| [Witness/](Witness/) | 构造合法关系、次序及协议匹配时所需的通用编号/排名引理。 |

建议从具体 Kernel 的 Proof/Certificate 反向查所需引理；不必顺序读完全部证明文件。

## Composition

按启动投影协议视图、复用集体约束，并保持共同图的执行和内存性质。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [ExecutionContextRules.lean](Composition/ExecutionContextRules.lean) | 单启动定义保持、共同 API 基础因果与原 completion/proxy 规则连接 | `context_single_graph`、`context_single_base`、`context_single_cause` |
| [ProtocolViewCollectives.lean](Composition/ProtocolViewCollectives.lean) | 按启动协议视图：集体协议的通用推导 | `LaunchProtocolChecks`、`launch_protocol_checks_iff`、`launch_protocol_checks` |
| [ProtocolViewExecutionRules.lean](Composition/ProtocolViewExecutionRules.lean) | 按启动协议视图：实际执行的通用推导 | `ExecutionCandidate.events_in_launch`、`ObservedExecution.events_in_launch`、`ObservedExecution.graph_controls_in_launch` |
| [ProtocolViewMemoryRules.lean](Composition/ProtocolViewMemoryRules.lean) | 按启动协议视图：字节内存的通用推导 | `forLaunchProtocols_memory_strong`、`forLaunchProtocols_memory_race`、`forLaunchProtocols_memory_dataRace` |
| [SequentialCompletionOrderRules.lean](Composition/SequentialCompletionOrderRules.lean) | 保留实际同启动完成边的两端与严格顺序 | `completion_same_launch`、`completion_of_same_events`、`graph_completion_forward` |
| [SequentialCutOrderRules.lean](Composition/SequentialCutOrderRules.lean) | 为原实际相邻 API 和输出切面边证明严格递增索引度量 | `offset_next`、`adjacent_indices_forward`、`api_forward` |
| [SequentialHistoryOrderRules.lean](Composition/SequentialHistoryOrderRules.lean) | 将实际局部程序顺序通过共同索引提升，不从列表先后创造因果边 | `same_stage_of_launch`、`located_of_graph_event`、`graph_po_forward` |
| [SequentialIndexOrderRules.lean](Composition/SequentialIndexOrderRules.lean) | 实际快照偏移与事件所属阶段的索引界；不是新增因果规则 | `offset_monotone`、`located_index_bounds`、`index_lt_of_stage_lt` |
| [SequentialMemoryAdmissionRules.lean](Composition/SequentialMemoryAdmissionRules.lean) | 资源准入推导、实际 Observer 字节导出与持久输入前缀交接 | `SourceAdmitted.covers`、`SourceAdmitted.alias_owner`、`SourceAdmitted.persistent_address` |
| [SequentialMemoryGraphRules.lean](Composition/SequentialMemoryGraphRules.lean) | 实际历史访问/写源保持、访问覆盖和原 ValueAgreement 的初始化读源推导 | `operation_writes_iff`、`graph_event`、`graph_memory` |
| [SequentialMemoryOrderingRules.lean](Composition/SequentialMemoryOrderingRules.lean) | 实际事件重编号、线程/启动完成与任意相邻/非相邻阶段 base 路径，以及只读竞争排除 | `SequentialTrace.snapshot_complete`、`SequentialMemoryPlan.graph_event_at_stage`、`SequentialTrace.api_at_adjacent_snapshots` |
| [SequentialMemoryRules.lean](Composition/SequentialMemoryRules.lean) | 初始化来源、分配非坍缩、地址重映射及单启动恒等桥接 | `initialByte_launch`、`initialByte_incoming`、`initialImage_of_resolved_origin` |
| [SequentialPayloadTransferRules.lean](Composition/SequentialPayloadTransferRules.lean) | 把每个共同读取还原到实际快照，提升真实本阶段先行写源，保留初始映像待证分支 | `graph_read_from_snapshot`、`graph_payload_from_snapshot` |
| [SequentialPersistentPayloadRules.lean](Composition/SequentialPersistentPayloadRules.lean) | 从实际 Observer 导出与输入交接归纳前缀的根 W0 或先行 store 载荷 | `BytePrefixSource`、`fixed_global_input`、`graph_local_write_before_next` |
| [SequentialPlainProtocolRules.lean](Composition/SequentialPlainProtocolRules.lean) | 保持全部实际内存记录的逐启动协议视图与普通事件性质 | `plain_event_for_launch_protocols`、`ExecutionGraph.plain_for_launch_protocols` |
| [SequentialProgramIdentityRules.lean](Composition/SequentialProgramIdentityRules.lean) | 由真实快照程序点和互异启动归属证明共同程序点唯一性 | `program_point_owning_launch`、`graph_point_at_location`、`graph_points_of_local_evidence` |
| [SequentialProgramPointRules.lean](Composition/SequentialProgramPointRules.lean) | 把同一共同图的无条件程序点唯一性投影到实际子执行；不投影受保护内存法则或假定局部 Consistent | `graph_program_point_at_stage`、`graph_program_points_at_snapshot` |
| [SequentialSnapshotEvidenceRules.lean](Composition/SequentialSnapshotEvidenceRules.lean) | 从实际快照的构造证据推导共同图事件分类、归属及无 release；不推断局部内存法则 | `graph_event_property`、`graph_plain_of_local_evidence`、`graph_ownership_of_local_evidence` |
| [SequentialTensorMapPublicationRules.lean](Composition/SequentialTensorMapPublicationRules.lean) | tensor-map：基础性质的通用推导 | `events_proxy_fence_validity`、`stream_tensormap_publication`、`stream_published_tensormap_excludes_earlier_source` |
| [SequentialTensorMapSourceRules.lean](Composition/SequentialTensorMapSourceRules.lean) | 把对任意状态和Oracle的公共TMA来源定理接入顺序stage的通用源能力 | `tensor_map_source_protocol`、`represented_tensor_maps_supported` |
| [SequentialTraceBoundaryRules.lean](Composition/SequentialTraceBoundaryRules.lean) | 实际索引到完整启动/候选的来源、相邻 global 输入交接与终端 Observer 对齐 | `SequentialTrace.terminalAligned_of_directHandoffs`、`SequentialHistory.toTrace_terminalAligned`、`SequentialExecution.trace_terminalAligned` |
| [SequentialWriterIntervalRules.lean](Composition/SequentialWriterIntervalRules.lean) | 共同事件区间内的真实 store 与快照 store 及分配映射对应 | `graph_write_from_snapshot`、`graph_write_in_snapshot`、`no_writes_in_snapshot` |
| [TensorMapSourceProtocolRules.lean](Composition/TensorMapSourceProtocolRules.lean) | 从任意成功TMA调用证明参数/普通输入query、128B足迹及合法存储与实际事件来源 | `source_error_bind`、`source_throw`、`source_bind_success` |

## Correspondence

用独立表达比较当前模型和规范条款；Specification 给出比较对象，Correspondence 给出适用范围内的推导。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [ActualAddressIndexedMemoryCorrespondence.lean](Correspondence/ActualAddressIndexedMemoryCorrespondence.lean) | 地址索引、字节内存的规范表达与对应推导 | `graph_cause_iff_address_indexed`、`graph_dataRace_iff_address_indexed`、`graph_noMixedSizeRace_iff_address_indexed` |
| [ActualOperationCausalityCorrespondence.lean](Correspondence/ActualOperationCausalityCorrespondence.lean) | 因果关系的规范表达与对应推导 | `graph_operation_causality_iff`、`graph_uniform_dataRace_iff_address_operation_race`、`graph_tainted_iff_address_operation_taint` |
| [ActualRaceCoherenceCorrespondence.lean](Correspondence/ActualRaceCoherenceCorrespondence.lean) | race 条件、coherence的规范表达与对应推导 | `graph_uniform_dataRace_iff_operation_race`、`graph_tainted_iff_operation_taint`、`graph_read_value_coherence_race_iff` |
| [AddressIndexedCausalitySpecification.lean](Correspondence/AddressIndexedCausalitySpecification.lean) | 地址索引、因果关系的规范表达与对应推导 | `AddressIndexedPreservedForBaseAndSyncSpecification`、`AddressIndexedCausalityForBaseAndSyncSpecification`、`AddressIndexedPreservedSpecification` |
| [AddressIndexedMemoryCorrespondence.lean](Correspondence/AddressIndexedMemoryCorrespondence.lean) | 地址索引、字节内存的规范表达与对应推导 | `raceAt_iff_address_indexed_specification`、`dataRace_iff_address_indexed_specification`、`noMixedSizeRace_iff_address_indexed_specification` |
| [AddressIndexedMemorySpecification.lean](Correspondence/AddressIndexedMemorySpecification.lean) | 地址索引、字节内存的规范表达与对应推导 | `AddressIndexedRaceAtSpecification`、`AddressIndexedDataRaceSpecification`、`AddressIndexedNoMixedSizeRaceSpecification` |
| [AliasMemoryStrengthSpecification.lean](Correspondence/AliasMemoryStrengthSpecification.lean) | 强度/作用域、字节内存的规范表达与对应推导 | `startAddress`、`start_address_contained`、`ISAPhysicalLocationIdentical` |
| [AsyncFenceGuardSpecification.lean](Correspondence/AsyncFenceGuardSpecification.lean) | 异步操作：基础性质的规范表达与对应推导 | `AsyncFenceAddressSpecification`、`ParticipantInCTA`、`AsyncFenceEndpointSpecification` |
| [AsyncGroupOrderingCorrespondence.lean](Correspondence/AsyncGroupOrderingCorrespondence.lean) | 异步操作：提交组、顺序关系的规范表达与对应推导 | `async_wait_iff_raw`、`async_commit_iff_raw`、`finite_commits_count` |
| [AsyncMemoryOrderingCorrespondence.lean](Correspondence/AsyncMemoryOrderingCorrespondence.lean) | 异步操作：字节内存、顺序关系的规范表达与对应推导 | `async_issue_iff_raw`、`async_data_iff_raw`、`async_issue_data_iff_specification` |
| [AsyncMemoryOrderingSpecification.lean](Correspondence/AsyncMemoryOrderingSpecification.lean) | 异步操作：字节内存、顺序关系的规范表达与对应推导 | `ISAAsyncIssueAt`、`ISAAsyncDataAt`、`ISAAsyncIssueDataOrder` |
| [AsyncOrderingContextRules.lean](Correspondence/AsyncOrderingContextRules.lean) | 异步操作：顺序关系的规范表达与对应推导 | `ISAAsyncBaseGenerators`、`ISAAsyncBase`、`retainedCopySynchronization` |
| [AtomicMemoryCorrespondence.lean](Correspondence/AtomicMemoryCorrespondence.lean) | 字节内存的规范表达与对应推导 | `evalAtomic_fresh_memory_shape_and_mapping` |
| [AtomicityAxiomCorrespondence.lean](Correspondence/AtomicityAxiomCorrespondence.lean) | 原子性的规范表达与对应推导 | `strong_read_write_virtual_overlap`、`single_copy_atomicity_iff_isa_specification`、`rmw_atomicity_iff_isa_specification` |
| [AtomicityAxiomSpecification.lean](Correspondence/AtomicityAxiomSpecification.lean) | 原子性的规范表达与对应推导 | `ISASingleCopyForbiddenCommunications`、`ISASingleCopyAtomicitySpecification`、`ISARMWForbiddenCommunications` |
| [BidirectionalProxySpecification.lean](Correspondence/BidirectionalProxySpecification.lean) | proxy：proxy 条件的规范表达与对应推导 | `BidirectionalProxyPath`、`BidirectionalProxyPathSpecification`、`bidirectional_proxy_paths_iff` |
| [BulkElementSpecification.lean](Correspondence/BulkElementSpecification.lean) | 实际 relaxed.b128 chunk 的16字节自然对齐、scope/async proxy及公共强读写分类 | `ISARelaxedBulkElement`、`MachineState.relaxed_bulk_events_are_b128_elements`、`ISARelaxedBulkElement.strong_scope` |
| [BulkMemoryCorrespondence.lean](Correspondence/BulkMemoryCorrespondence.lean) | bulk copy：字节内存的规范表达与对应推导 | `bulkCopyChunk_memory_shape_and_mapping`、`evalBulkCopy_fresh_memory_shape_and_mapping` |
| [CausalityFacetSpecification.lean](Correspondence/CausalityFacetSpecification.lean) | 因果关系的规范表达与对应推导 | `ByteFacetCommunication`、`CausalWriteComparability`、`FacetCausalCompatibility` |
| [CoherenceOrderSpecification.lean](Correspondence/CoherenceOrderSpecification.lean) | coherence、顺序关系的规范表达与对应推导 | `ExplicitScopedMemoryStrength`、`strong_iff_explicit_scoped_memory_strength`、`ISAPerByteCoherenceSpecification` |
| [CommunicationFacetSpecification.lean](Correspondence/CommunicationFacetSpecification.lean) | 通信关系的规范表达与对应推导 | `DataFacet`、`MemoryFacetVertex`、`ISATypedFacetCommunication` |
| [CommunicationOperationSpecification.lean](Correspondence/CommunicationOperationSpecification.lean) | 通信关系的规范表达与对应推导 | `ISATable20ReadOperation`、`ISATable20Communication`、`strong_communication_iff_table20` |
| [ConflictSpecification.lean](Correspondence/ConflictSpecification.lean) | 访问冲突的规范表达与对应推导 | `allocated_of_index`、`contains_of_complete`、`value_of_contains` |
| [FenceSCSpecification.lean](Correspondence/FenceSCSpecification.lean) | 基础性质的规范表达与对应推导 | `FenceSCSpecification`、`fenceSCOrder_meets_specification`、`withSC` |
| [FullCTABarrierCorrespondence.lean](Correspondence/FullCTABarrierCorrespondence.lean) | 省略计数范围的双向 barrier 规则对应，并连接同一 single/stream 候选见证 | `arrival_view`、`return_view`、`arrived_iff` |
| [FullCTABarrierSpecification.lean](Correspondence/FullCTABarrierSpecification.lean) | 论文 full-CTA 的直接实际事件、代际、退出豁免、SW 与完整核心规则表达 | `Arrival`、`Return`、`Arrived` |
| [Integer16BinaryCorrespondence.lean](Correspondence/Integer16BinaryCorrespondence.lean) | 16 位整数：基础性质的规范表达与对应推导 | `ofInt32_low16`、`sdiv_integer`、`srem_integer` |
| [Integer16BinaryExecutionRules.lean](Correspondence/Integer16BinaryExecutionRules.lean) | 16 位整数：实际执行的规范表达与对应推导 | `binary_bind_success`、`chooseInteger_allows_and_query`、`evalScalar_canonical16_binary` |
| [Integer16ExecutionCorrespondence.lean](Correspondence/Integer16ExecutionCorrespondence.lean) | 16 位整数：实际执行的规范表达与对应推导 | `evalScalar_canonical16_product`、`evalScalar_canonical16_shift`、`evalScalar_canonical16_compare` |
| [Integer16OperationCorrespondence.lean](Correspondence/Integer16OperationCorrespondence.lean) | 16 位整数：基础性质的规范表达与对应推导 | `extend`、`extend_low`、`ofInt64_low32` |
| [Integer16ShiftSpecification.lean](Correspondence/Integer16ShiftSpecification.lean) | 16 位整数：基础性质的规范表达与对应推导 | `promotedShiftBit`、`promoted_shift_bit`、`promoted_shift_small` |
| [LdMatrixProtocolCorrespondence.lean](Correspondence/LdMatrixProtocolCorrespondence.lean) | 实际warp控制/供应者及六项匹配条件双向比较，推导真实2B弱读取并连接同一single/stream见证 | `SyncEvent`、`RowAddress`、`Group` |
| [LdMatrixSpecification.lean](Correspondence/LdMatrixSpecification.lean) | ldmatrix：基础性质的规范表达与对应推导 | `consumerLane`、`consumerHalf`、`cell_selected` |
| [MBarrierSyncContextRules.lean](Correspondence/MBarrierSyncContextRules.lean) | 把mbarrier同步对应接入同一single/stream的22项见证与实际base，不新增数据可见性假设 | `ConsistencyWitness.mbarrier_sw_into_base`、`CandidateConstraints.mbarrier_sync_correspondence`、`Consistent.mbarrier_sync_correspondence` |
| [MBarrierSyncCorrespondence.lean](Correspondence/MBarrierSyncCorrespondence.lean) | 双向比较实际mbarrier同步/完成范围，从原协议推导共同物理对象和限定符合法性 | `release_iff`、`acquire_iff`、`control_view` |
| [MBarrierSyncSpecification.lean](Correspondence/MBarrierSyncSpecification.lean) | 直接展开mbarrier更新/成功等待的release/acquire及双方作用域，保留原对象、epoch和阶段观察 | `Release`、`Acquire`、`ScopeCompatible` |
| [MemoryStrengthSpecification.lean](Correspondence/MemoryStrengthSpecification.lean) | 强度/作用域、字节内存的规范表达与对应推导 | `ISAHasStrongMemoryQualifier`、`ISADeclaredMemoryScope`、`ISAStrongMemoryScope` |
| [MmaFragmentSpecification.lean](Correspondence/MmaFragmentSpecification.lean) | MMA：基础性质的规范表达与对应推导 | `aPosition`、`bPosition`、`cPosition` |
| [MmaProtocolCorrespondence.lean](Correspondence/MmaProtocolCorrespondence.lean) | 实际warp与五项匹配条件双向比较，从任意实际输入构造矩阵，非空洞地比较原结果与ISA坐标乘加 | `SyncEvent`、`Group`、`Result` |
| [ObservationFacetSpecification.lean](Correspondence/ObservationFacetSpecification.lean) | 基础性质的规范表达与对应推导 | `ObservationFacetStep`、`FacetObservation`、`facet_path_from_write` |
| [ObserverDomainConstruction.lean](Correspondence/ObserverDomainConstruction.lean) | 最终观察的规范表达与对应推导 | `ofCandidates` |
| [ObserverDomainSpecification.lean](Correspondence/ObserverDomainSpecification.lean) | 最终观察的规范表达与对应推导 | `AllocatedGlobalByte`、`physical_mem_iff_allocated`、`unique_site` |
| [OperationAddressMemorySpecification.lean](Correspondence/OperationAddressMemorySpecification.lean) | 字节内存的规范表达与对应推导 | `AddressOperationRaceSpecification`、`AddressOperationTaintSpecification`、`AddressReadSourceSpecification` |
| [OperationCausalitySpecification.lean](Correspondence/OperationCausalitySpecification.lean) | 因果关系的规范表达与对应推导 | `OperationPreservedRoute`、`OperationPreservedBase`、`OperationCausalitySpecification` |
| [OperationProxyAddressSpecification.lean](Correspondence/OperationProxyAddressSpecification.lean) | proxy：proxy 条件的规范表达与对应推导 | `OperationAccesses`、`SourceProxyFenceAtAddress`、`DestinationProxyFenceAtAddress` |
| [OrdinaryAcquireReleaseContextRules.lean](Correspondence/OrdinaryAcquireReleaseContextRules.lean) | 从单启动/真实顺序快照推导内存形状，连接同一22项见证的split-facet通信与原base闭包 | `ExecutionContext.memory_wellFormed`、`ConsistencyWitness.ordinary_sw_into_base`、`ConsistencyWitness.ordinary_sync_correspondence` |
| [OrdinaryAcquireReleaseCorrespondence.lean](Correspondence/OrdinaryAcquireReleaseCorrespondence.lean) | 逐模式双向核对，推导po下道德强与选中完整区间/proxy条件的对应 | `memory_view`、`memory_kind`、`memory_release` |
| [OrdinaryAcquireReleaseSpecification.lean](Correspondence/OrdinaryAcquireReleaseSpecification.lean) | 用实际内存/fence字段、完整虚拟区间和proxy表达三类普通release/acquire模式 | `StrongWrite`、`StrongRead`、`ReleaseMemory` |
| [OrdinaryAnchorContextRules.lean](Correspondence/OrdinaryAnchorContextRules.lean) | 基础性质的规范表达与对应推导 | `anchor_from_memory`、`anchor_from_fence`、`release_pattern_anchor` |
| [OrdinaryAnchorCorrespondence.lean](Correspondence/OrdinaryAnchorCorrespondence.lean) | 基础性质的规范表达与对应推导 | `scope_iff`、`proxy_eq`、`event_moral_strength_iff` |
| [OrdinaryAnchorSpecification.lean](Correspondence/OrdinaryAnchorSpecification.lean) | 基础性质的规范表达与对应推导 | `Anchor`、`StrongScope`、`ProxyTag` |
| [OrdinaryRaceCorrespondence.lean](Correspondence/OrdinaryRaceCorrespondence.lean) | race 条件的规范表达与对应推导 | `proxyPreservedBaseFor_into_base_without_switches`、`wgmmaAwareCause_order_without_switches`、`uniform_conflict_common_address` |
| [RaceSpecification.lean](Correspondence/RaceSpecification.lean) | race 条件的规范表达与对应推导 | `ByteUnionCause`、`OperationRaceSpecification`、`operation_race_implies_dataRace` |
| [ReadValueSpecification.lean](Correspondence/ReadValueSpecification.lean) | 读取的规范表达与对应推导 | `PaperReadValueSpecification`、`read_source_value_iff_specification`、`CandidateConstraints.paper_read_value` |
| [SCPerLocationAxiomSpecification.lean](Correspondence/SCPerLocationAxiomSpecification.lean) | 逐位置 SC的规范表达与对应推导 | `ISASCPerLocationSpecification`、`morally_strong_memory_operations_overlap`、`sc_per_location_iff_isa_specification` |
| [ShuffleProtocolCorrespondence.lean](Correspondence/ShuffleProtocolCorrespondence.lean) | 完整匹配字段的双向对应，保持各 lane 控制字独立并连接同一 single/stream 候选 | `event_view`、`warp_iff`、`includes_iff` |
| [ShuffleProtocolSpecification.lean](Correspondence/ShuffleProtocolSpecification.lean) | 直接实际 shuffle 事件、成员就绪、代际、退出豁免和独立 ISA 选值表达 | `SyncEvent`、`SameWarp`、`Includes` |
| [ShuffleRendezvousRules.lean](Correspondence/ShuffleRendezvousRules.lean) | 从成员就绪及唯一性构造真实同限定符 peer，排除退出豁免并推出所选来源输入；保持同一统一候选 | `QualifiedPeer`、`peer_not_exempt`、`FullRules.member_peer` |
| [ShuffleSpecification.lean](Correspondence/ShuffleSpecification.lean) | 基础性质的规范表达与对应推导 | `maxLane`、`candidate`、`predicate` |
| [TensorMapConflictShape.lean](Correspondence/TensorMapConflictShape.lean) | tensor-map：访问冲突、访问形状的规范表达与对应推导 | `TensorMapWidthSeparated`、`tensorMapWidthSeparated_of_not_tensormap`、`uniform_conflicts_avoid_tensormap_of_separated_widths` |
| [TensormapFenceGuardSpecification.lean](Correspondence/TensormapFenceGuardSpecification.lean) | tensormap fence：基础性质的规范表达与对应推导 | `TensormapFenceGuardSpecification`、`global_domain_iff`、`tensormap_fence_guard_iff` |
| [UnifiedProxyCausalityContextRules.lean](Correspondence/UnifiedProxyCausalityContextRules.lean) | 从实际单启动/顺序历史推出proxy-fence来源，逐字节连接同一22项见证、split-facet通信及原整组内存保护 | `ExecutionContext.proxyFenceEventsValid`、`ConsistencyWitness.base_transitive`、`ConsistencyWitness.cause_for_base_sync` |
| [UniformRaceCoherenceCorrespondence.lean](Correspondence/UniformRaceCoherenceCorrespondence.lean) | race 条件、coherence的规范表达与对应推导 | `uniformSize_reversed`、`conflictAt_reversed`、`OperationCoherenceRaceSpecification` |
| [VectorOrderSpecification.lean](Correspondence/VectorOrderSpecification.lean) | 向量访存：顺序关系的规范表达与对应推导 | `ComponentSequence`、`rank_bijective`、`chronological` |
| [WgmmaCanonicalSpecification.lean](Correspondence/WgmmaCanonicalSpecification.lean) | WGMMA：标准坐标/布局的规范表达与对应推导 | `WgmmaCuTeAxis`、`WgmmaCuTeAxis.eval`、`wgmmaISACanonicalAxes` |
| [WgmmaFragmentSpecification.lean](Correspondence/WgmmaFragmentSpecification.lean) | 任意N的WGMMA累加器分段坐标与固定A片段坐标，对应原带符号矩阵乘加表达 | `cPosition`、`aPosition`、`c_correspondence` |
| [WgmmaMnTileLayoutCorrespondence.lean](Correspondence/WgmmaMnTileLayoutCorrespondence.lean) | MN-major任意LBO/SBO及MN/K双外层坐标的八行原子布局，连接完整实际TMA复制中的写入与WGMMA读取footprint | `wgmma_swizzled_mn_tile_offset`、`wgmmaMnProducerTileStart`、`wgmmaMnProducerTileIndex` |
| [WgmmaMnTmaLayoutCorrespondence.lean](Correspondence/WgmmaMnTmaLayoutCorrespondence.lean) | MN-major 满swizzle行宽布局的坐标交换与字节偏移，连接实际TMA写入和WGMMA转置读取的完整footprint | `wgmma_swizzled_mn_column_major_offset`、`wgmma_tma_column_major_address`、`wgmmaSharedRead_tma_column_major_footprint` |
| [WgmmaProtocolContextRules.lean](Correspondence/WgmmaProtocolContextRules.lean) | 整组协议对应接入同一22项single/stream见证，保留全部矩阵结果同步保护 | `FullRules`、`full_rules_iff`、`CandidateConstraints.paper_wgmma` |
| [WgmmaProtocolCorrespondence.lean](Correspondence/WgmmaProtocolCorrespondence.lean) | 逐字段双向核对WGMMA匹配、真实异步身份及带payload的shared输入绑定 | `issue_view`、`control_view`、`same_A_iff` |
| [WgmmaProtocolExecutionRules.lean](Correspondence/WgmmaProtocolExecutionRules.lean) | 从真实完整run恢复实际issue/匹配和下一状态目的寄存器，连接有条件矩阵结果 | `constraints_completed_run_paper_wgmma` |
| [WgmmaProtocolSpecification.lean](Correspondence/WgmmaProtocolSpecification.lean) | 实际WGMMA issue/控制/源读取事件、128lane匹配与七项group/source和三项控制规则表达 | `IssueAt`、`ControlAt`、`SameA` |
| [WgmmaRegisterContextRules.lean](Correspondence/WgmmaRegisterContextRules.lean) | 把实际寄存器与完成组条件接到同一22项single/stream结果规则，保留输入和noMixed保护 | `GuardedResult`、`guarded_result_iff`、`CandidateConstraints.wgmma_register_result` |
| [WgmmaRegisterCorrespondence.lean](Correspondence/WgmmaRegisterCorrespondence.lean) | 双向核对WGMMA寄存器fence/wait安全，连接真实源码和动态指令时钟 | `untouched_iff`、`protected_iff`、`accumulator_chain_iff` |
| [WgmmaRegisterSpecification.lean](Correspondence/WgmmaRegisterSpecification.lean) | 直接实际run/tick寄存器前缀、A/累加器保护、同形状链及真实首个提交/空组计数表达 | `Untouched`、`Protected`、`AccumulatorChain` |
| [WgmmaResultCorrespondence.lean](Correspondence/WgmmaResultCorrespondence.lean) | 从实际输入构造A/B/C以排除空洞，双向比较矩阵结果并保留同一22项见证及完整同步guard | `Result`、`result_iff`、`GuardedRule` |
| [WgmmaTmaLayoutCorrespondence.lean](Correspondence/WgmmaTmaLayoutCorrespondence.lean) | 比较TMA绝对swizzle与WGMMA图案相位，推导行主序匹配条件并连接实际生产者写入/消费者读取footprint | `wgmma_swizzled_k_row_major_offset`、`wgmma_absolute_producer_phase`、`wgmma_absolute_producer_phase_iff` |

## Execution/Collectives

复制、barrier、mbarrier、TMA、ldmatrix、MMA 和 WGMMA 的实际事件及数据来源推导。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AsyncCompletionProvenance.lean](Execution/Collectives/AsyncCompletionProvenance.lean) | 异步操作：基础性质的通用推导 | `incomingCopy_completeTxOf_in_context`、`evalBulkCopy_incoming_completeTxOf_in_context`、`evalTma2D_completeTxOf_in_context` |
| [AsyncEffectIdentityRules.lean](Execution/Collectives/AsyncEffectIdentityRules.lean) | 异步操作：身份保持的通用推导 | `async_effect_identity` |
| [AsyncIdentityBuilderRules.lean](Execution/Collectives/AsyncIdentityBuilderRules.lean) | 异步操作：身份保持的通用推导 | `issueEvents`、`issue_in_issueEvents`、`AsyncIdentityProvenance.issues_and_effects` |
| [AsyncIdentityProvenanceRules.lean](Execution/Collectives/AsyncIdentityProvenanceRules.lean) | 异步操作：身份保持的通用推导 | `IssueIn`、`AsyncIdentityProvenance`、`AsyncIdentityProvenance.of_no_async` |
| [AsyncIssueIncomingRules.lean](Execution/Collectives/AsyncIssueIncomingRules.lean) | 异步操作：基础性质的通用推导 | `event_of_async_issue`、`program_issue_no_incoming_nonpo`、`program_issue_base_has_program_predecessor` |
| [AsyncOperandOwnershipRules.lean](Execution/Collectives/AsyncOperandOwnershipRules.lean) | 异步操作：操作数、归属的通用推导 | `EventOrigin.participant_of_async_identity`、`ownership_bind_success`、`tma2DElements_ownership` |
| [AsyncOriginGraphRules.lean](Execution/Collectives/AsyncOriginGraphRules.lean) | 异步操作：事件来源的通用推导 | `state_source_async_origin_owner`、`ExecutionGraph.uniqueAsyncOrigins_of_projection_nodup`、`observed_unique_async_origins` |
| [AsyncOriginSlotRules.lean](Execution/Collectives/AsyncOriginSlotRules.lean) | 异步操作：事件来源、槽位的通用推导 | `Event.asyncOrigin`、`asyncOrigins`、`asyncOrigins_append` |
| [AsyncProgramPointRules.lean](Execution/Collectives/AsyncProgramPointRules.lean) | 异步操作：基础性质的通用推导 | `program_point_of_event`、`async_issue_program_point`、`async_wait_program_point` |
| [AsyncProtocolLookupRules.lean](Execution/Collectives/AsyncProtocolLookupRules.lean) | 把实际异步 issue 记录查找转成同一事件投影，用于保持原异步身份约束 | `asyncIssueEventRecord`、`async_issue_lookup_as_bind` |
| [AsyncWaitLookupRules.lean](Execution/Collectives/AsyncWaitLookupRules.lean) | 异步等待记录的同一事件投影；用于保持实际等待协议，不改变运行模型 | `asyncWaitEventRecord`、`async_wait_lookup_as_bind` |
| [AsyncWeakMemoryRules.lean](Execution/Collectives/AsyncWeakMemoryRules.lean) | 异步操作：字节内存的通用推导 | `Observation.first_strong`、`async_weak_not_strong`、`async_weak_no_observation` |
| [BarrierDataRules.lean](Execution/Collectives/BarrierDataRules.lean) | barrier：数据值的通用推导 | `full_cta_barrier_success`、`full_cta_barrier_event_pair`、`sync_barrier_success` |
| [BarrierGenerationRules.lean](Execution/Collectives/BarrierGenerationRules.lean) | barrier：轮次/代次的通用推导 | `barrier_generation_lists_equal` |
| [BarrierProtocolLookupRules.lean](Execution/Collectives/BarrierProtocolLookupRules.lean) | 保留实际到达/返回/退出与 po 时迁移完整 CTA barrier、退出豁免和命名参与计数 | `threadExitPoint`、`thread_exit_point_lookup_iff`、`full_cta_barrier_rules_of_lookup_eq` |
| [BulkByteTransport.lean](Execution/Collectives/BulkByteTransport.lean) | bulk copy：基础性质的通用推导 | `bulkCopyChunk_data_provenance`、`bulkCopyChunks_event_data_provenance`、`evalBulkCopy_outgoing_effects_in_context` |
| [BulkCompletionReuseRules.lean](Execution/Collectives/BulkCompletionReuseRules.lean) | bulk copy：基础性质的通用推导 | `bulk_completion_generic_iff`、`bulk_buffer_reuse_after_acquire` |
| [BulkDataRules.lean](Execution/Collectives/BulkDataRules.lean) | bulk copy：数据值的通用推导 | `except_error_bind`、`except_throw`、`except_bind_success` |
| [BulkExecutionRules.lean](Execution/Collectives/BulkExecutionRules.lean) | bulk copy：实际执行的通用推导 | `except_error_bind`、`except_throw`、`except_bind_success` |
| [BulkIssueMembershipRules.lean](Execution/Collectives/BulkIssueMembershipRules.lean) | bulk copy：基础性质的通用推导 | `Event.bulkIssueOnly`、`bulkIssueEvents_subset` |
| [BulkIssueProjectionRules.lean](Execution/Collectives/BulkIssueProjectionRules.lean) | bulk copy：投影的通用推导 | `Event.bulkIssueOnly`、`bulkIssueEvents`、`bulkIssueEvents_append` |
| [BulkUnifiedFrameRules.lean](Execution/Collectives/BulkUnifiedFrameRules.lean) | bulk copy：未修改部分保持、统一执行器的通用推导 | `bulkControl_error_bind`、`bulkControl_throw`、`bulkControl_bind_success` |
| [BulkWgmmaReadRules.lean](Execution/Collectives/BulkWgmmaReadRules.lean) | WGMMA：读取的通用推导 | `bulk_acquired_before_wgmma_read` |
| [CollectiveEventLaunchOriginRules.lean](Execution/Collectives/CollectiveEventLaunchOriginRules.lean) | 集体协议、事件来源的通用推导 | `EventOrigin.owningLaunch_of_asyncIdentity`、`origin_bind_success`、`origin_error_bind` |
| [CollectiveMemoryEventInvariantRules.lean](Execution/Collectives/CollectiveMemoryEventInvariantRules.lean) | 集体协议、字节内存的通用推导 | `invariant_bind_success`、`load_facets_mapped`、`store_facets_mapped` |
| [CollectiveMemoryWidthRules.lean](Execution/Collectives/CollectiveMemoryWidthRules.lean) | 集体协议、访问宽度的通用推导 | `widths_bind_success`、`evalLdMatrix_preserves_memory_widths`、`readWgmmaA_memory_widths` |
| [CpAsyncDataRules.lean](Execution/Collectives/CpAsyncDataRules.lean) | cp.async：数据值的通用推导 | `copyData_error_bind`、`copyData_throw`、`copyData_bind_success` |
| [CpAsyncOrdinaryDataRules.lean](Execution/Collectives/CpAsyncOrdinaryDataRules.lean) | cp.async：数据值的通用推导 | `CpAsyncDataEvidence.positive_ordinary_source` |
| [CpAsyncVisibility.lean](Execution/Collectives/CpAsyncVisibility.lean) | cp.async：基础性质的通用推导 | `evalCpAsync_full_wait_cause_in_context` |
| [LdMatrixDataRules.lean](Execution/Collectives/LdMatrixDataRules.lean) | ldmatrix：数据值的通用推导 | `ldData_throw`、`ldData_bind_success`、`evalLdMatrix_all_lane_address_check` |
| [LdMatrixDeterminacyRules.lean](Execution/Collectives/LdMatrixDeterminacyRules.lean) | ldmatrix：基础性质的通用推导 | `LdMatrixData.valid_unique`、`LdMatrixData.valid_next_unique` |
| [LdMatrixExecutionRules.lean](Execution/Collectives/LdMatrixExecutionRules.lean) | 把实际完整run发出的同一个ldmatrix数据记录接入统一图，不改Oracle/匹配见证 | `completed_run_ldMatrix_event` |
| [LdMatrixValueRules.lean](Execution/Collectives/LdMatrixValueRules.lean) | ldmatrix：基础性质的通用推导 | `LdMatrixData.component_payload` |
| [MBarrierCountFrameRules.lean](Execution/Collectives/MBarrierCountFrameRules.lean) | mbarrier：未修改部分保持、计数的通用推导 | `countFrame_bind_success`、`MBarrierCounts.finish_cases`、`MBarrierCounts.update_data` |
| [MBarrierCountTransactionRules.lean](Execution/Collectives/MBarrierCountTransactionRules.lean) | mbarrier：计数、事务预算的通用推导 | `MBarrierCounts.finish_transactions_frame`、`MBarrierCounts.arrive_transactions`、`MBarrierCounts.complete_tx_transactions` |
| [MBarrierEffectIncomingRules.lean](Execution/Collectives/MBarrierEffectIncomingRules.lean) | mbarrier：基础性质的通用推导 | `weak_async_no_acquire_pattern`、`asynchronous_no_incoming_completion`、`mbarrier_store_incoming_order_is_own_issue` |
| [MBarrierEffectOrderRules.lean](Execution/Collectives/MBarrierEffectOrderRules.lean) | mbarrier：顺序关系的通用推导 | `weak_async_no_release_pattern`、`mbarrier_write_order_is_completion`、`mbarrier_write_primitive_step_is_completion` |
| [MBarrierLifeDataRules.lean](Execution/Collectives/MBarrierLifeDataRules.lean) | mbarrier：生命周期、数据值的通用推导 | `MBarrierLife.apply_update_data`、`MBarrierLife.apply_initialize_data` |
| [MBarrierLifeFrameRules.lean](Execution/Collectives/MBarrierLifeFrameRules.lean) | mbarrier：未修改部分保持、生命周期的通用推导 | `lifeFrame_bind_success`、`lifeFrame_error_bind`、`lifeFrame_throw` |
| [MBarrierPhaseOrderRules.lean](Execution/Collectives/MBarrierPhaseOrderRules.lean) | mbarrier：顺序关系的通用推导 | `MBarrierCounts.raw_update_primary_frame`、`MBarrierCounts.update_primary_mono`、`MBarrierLife.apply_active_primary_mono` |
| [MBarrierPrimaryBoundaryRules.lean](Execution/Collectives/MBarrierPrimaryBoundaryRules.lean) | mbarrier：边界的通用推导 | `MBarrierCounts.update_primary_cases` |
| [MBarrierProjectionIdentityRules.lean](Execution/Collectives/MBarrierProjectionIdentityRules.lean) | mbarrier：投影、身份保持的通用推导 | `mem_mbarrierEvents`、`mbarrier_event_unique_of_projection_nodup` |
| [MBarrierProjectionRules.lean](Execution/Collectives/MBarrierProjectionRules.lean) | mbarrier：投影的通用推导 | `Event.mbarrierOnly`、`mbarrierEvents`、`mbarrierEvents_append` |
| [MBarrierSingleTransferRules.lean](Execution/Collectives/MBarrierSingleTransferRules.lean) | mbarrier：基础性质的通用推导 | `MBarrierCounts.arrive_positive_primary_frame`、`MBarrierCounts.single_transfer_budget` |
| [MBarrierTraceStutterRules.lean](Execution/Collectives/MBarrierTraceStutterRules.lean) | mbarrier：基础性质的通用推导 | `MBarrierProtocol.position_index_unique`、`MBarrierProtocol.wait_interval_state` |
| [MatrixProtocolLookupRules.lean](Execution/Collectives/MatrixProtocolLookupRules.lean) | 实际矩阵记录与 po 相等时迁移全部 MMA/ldmatrix 协议字段，保留结果与源约束 | `mmaEventRecord`、`ldMatrixEventRecord`、`mma_lookup_as_bind` |
| [MmaDataRules.lean](Execution/Collectives/MmaDataRules.lean) | MMA：数据值的通用推导 | `mmaData_bind_success`、`MmaData`、`MmaData.record` |
| [MmaExecutionRules.lean](Execution/Collectives/MmaExecutionRules.lean) | MMA：实际执行的通用推导 | `completed_run_mma_event`、`consistent_completed_run_mma_result` |
| [TmaAsyncIdentityRules.lean](Execution/Collectives/TmaAsyncIdentityRules.lean) | TMA：身份保持的通用推导 | `tmaElementStep_async_identity`、`tma2DElements_async_identity`、`tma2DEvents_async_provenance` |
| [TmaAsyncSlotInventoryRules.lean](Execution/Collectives/TmaAsyncSlotInventoryRules.lean) | TMA：槽位的通用推导 | `tma2DElements_slot_frame`、`TmaSlotFrame.all_async`、`TmaSlotFrame.full_origins_unique` |
| [TmaAsyncSlotRules.lean](Execution/Collectives/TmaAsyncSlotRules.lean) | TMA：槽位的通用推导 | `TmaSlotFrame`、`TmaSlotFrame.prepend`、`tmaElementStep_slot_frame` |
| [TmaBarrierEventRules.lean](Execution/Collectives/TmaBarrierEventRules.lean) | TMA：实际事件的通用推导 | `tmaElementStep_effect_memory`、`tma2DElements_effect_memory`、`evalTma2D_mbarrier_event_provenance` |
| [TmaDataRules.lean](Execution/Collectives/TmaDataRules.lean) | TMA：数据值的通用推导 | `except_error_bind`、`except_throw`、`except_bind_success` |
| [TmaElementForwardRules.lean](Execution/Collectives/TmaElementForwardRules.lean) | TMA：基础性质的通用推导 | `tmaElementStep_of_in_bounds`、`tmaElementStep_of_oob` |
| [TmaElementReachabilityRules.lean](Execution/Collectives/TmaElementReachabilityRules.lean) | TMA：基础性质的通用推导 | `tma_fold_events_preserved`、`tma_fold_selected_element`、`tma2DElements_has_actual_element` |
| [TmaEventProvenance.lean](Execution/Collectives/TmaEventProvenance.lean) | TMA：实际事件的通用推导 | `tma2DEvents_descriptor_pair_in_context`、`evalTma2D_descriptor_pair_in_context` |
| [TmaExecutionRules.lean](Execution/Collectives/TmaExecutionRules.lean) | TMA：实际执行的通用推导 | `except_error_bind`、`except_throw`、`except_bind_success` |
| [TmaProgramEventRules.lean](Execution/Collectives/TmaProgramEventRules.lean) | TMA：实际事件的通用推导 | `tmaElementStep_no_program`、`tma2DElements_no_program`、`evalTma2D_program_events` |
| [TmaRegisterBackingRules.lean](Execution/Collectives/TmaRegisterBackingRules.lean) | TMA：寄存器 backing、寄存器使用的通用推导 | `backing_error_bind`、`backing_throw`、`backing_bind_success` |
| [TmaWriteSlotRules.lean](Execution/Collectives/TmaWriteSlotRules.lean) | TMA：槽位、写入的通用推导 | `tma2DElements_write_slot` |
| [WgmmaAccessShapeRules.lean](Execution/Collectives/WgmmaAccessShapeRules.lean) | WGMMA：访问形状、实际访问的通用推导 | `accessShape_bind_success`、`wgmmaSharedRead_access_shape`、`readWgmmaA_access_shape` |
| [WgmmaActualOperandRules.lean](Execution/Collectives/WgmmaActualOperandRules.lean) | WGMMA：操作数的通用推导 | `operandSource_bind_success`、`readWgmmaA_shared_actual`、`WgmmaData.shared_a_actual` |
| [WgmmaAsyncIdentityRules.lean](Execution/Collectives/WgmmaAsyncIdentityRules.lean) | WGMMA：身份保持的通用推导 | `identity_bind_success`、`readWgmmaA_async_identity`、`WgmmaData.async_identity` |
| [WgmmaAsyncSlotRules.lean](Execution/Collectives/WgmmaAsyncSlotRules.lean) | WGMMA：槽位的通用推导 | `slot_bind_success`、`readWgmmaA_slot_frame`、`WgmmaData.source_slot_identity` |
| [WgmmaBarrierEventRules.lean](Execution/Collectives/WgmmaBarrierEventRules.lean) | WGMMA：实际事件的通用推导 | `barrierEvent_bind_success`、`readWgmmaA_memory_events`、`WgmmaData.mbarrier_events` |
| [WgmmaControlProjectionRules.lean](Execution/Collectives/WgmmaControlProjectionRules.lean) | WGMMA：投影、控制记录的通用推导 | `Event.wgmmaControlOnly`、`wgmmaControlEvents`、`wgmmaControlEvents_append` |
| [WgmmaControlSourceRules.lean](Execution/Collectives/WgmmaControlSourceRules.lean) | WGMMA：来源身份、控制记录的通用推导 | `mem_wgmmaControlEvents`、`event_of_wgmma_control` |
| [WgmmaDataRules.lean](Execution/Collectives/WgmmaDataRules.lean) | WGMMA：数据值的通用推导 | `wgmmaData_bind_success`、`WgmmaData`、`WgmmaData.record` |
| [WgmmaExecutionRules.lean](Execution/Collectives/WgmmaExecutionRules.lean) | WGMMA：实际执行的通用推导 | `completed_run_wgmma_event`、`consistent_completed_run_wgmma_group` |
| [WgmmaGenerationRules.lean](Execution/Collectives/WgmmaGenerationRules.lean) | WGMMA：轮次/代次的通用推导 | `sameWarpgroup.symm`、`sameWarpgroup.trans`、`WgmmaGroupRules.same_generation_in_thread` |
| [WgmmaGroupRecordRules.lean](Execution/Collectives/WgmmaGroupRecordRules.lean) | WGMMA：协议记录、提交组的通用推导 | `wgmma_group_issuing_record` |
| [WgmmaInputBindingRules.lean](Execution/Collectives/WgmmaInputBindingRules.lean) | WGMMA：实际输入绑定、输入的通用推导 | `wgmmaSharedRead_fixed_address_sound`、`wgmmaInputRead_of_event` |
| [WgmmaInputFacetRules.lean](Execution/Collectives/WgmmaInputFacetRules.lean) | WGMMA：输入的通用推导 | `wgmma_input_read_access` |
| [WgmmaInputOwnershipRules.lean](Execution/Collectives/WgmmaInputOwnershipRules.lean) | WGMMA：归属、输入的通用推导 | `wgmma_input_read_of` |
| [WgmmaInputShapeRules.lean](Execution/Collectives/WgmmaInputShapeRules.lean) | WGMMA：输入、访问形状的通用推导 | `inputShape_bind_success`、`readWgmmaA_form`、`WgmmaData.fragment_registers` |
| [WgmmaObservedEventRules.lean](Execution/Collectives/WgmmaObservedEventRules.lean) | WGMMA：实际事件的通用推导 | `observed_program_event_in_execution`、`event_of_wgmma_issue` |
| [WgmmaOperandRecordRules.lean](Execution/Collectives/WgmmaOperandRecordRules.lean) | WGMMA：操作数、协议记录的通用推导 | `operandRecord_bind_success`、`readWgmmaA_shared_storage`、`WgmmaData.shared_a_storage` |
| [WgmmaPatternPhaseRules.lean](Execution/Collectives/WgmmaPatternPhaseRules.lean) | WGMMA：地址图案相位的通用推导 | `Swizzle16Mode.rowPhaseMask`、`wgmmaRowPhaseAddress`、`wgmma_encoded_origin_eq_shift` |
| [WgmmaReadCompletionRules.lean](Execution/Collectives/WgmmaReadCompletionRules.lean) | WGMMA：读取完成、读取的通用推导 | `wgmma_read_no_bulk_acquiring_completion` |
| [WgmmaReadIdentityRules.lean](Execution/Collectives/WgmmaReadIdentityRules.lean) | WGMMA：读取、身份保持的通用推导 | `wgmma_read_identity` |
| [WgmmaReadOnlyRules.lean](Execution/Collectives/WgmmaReadOnlyRules.lean) | WGMMA：读取的通用推导 | `readOnly_bind_success`、`readWgmmaA_no_writes`、`WgmmaData.new_write_in_previous` |
| [WgmmaReadSlotRules.lean](Execution/Collectives/WgmmaReadSlotRules.lean) | WGMMA：槽位、读取的通用推导 | `readSlot_bind_success`、`readWgmmaA_slot_bound` |
| [WgmmaReadSourceRules.lean](Execution/Collectives/WgmmaReadSourceRules.lean) | WGMMA：来源身份、读取的通用推导 | `wgmma_read_program_source` |
| [WgmmaRecordExecutionRules.lean](Execution/Collectives/WgmmaRecordExecutionRules.lean) | WGMMA：协议记录、实际执行的通用推导 | `completed_run_wgmma_record_event`、`constraints_completed_run_wgmma_group` |
| [WgmmaRecordRules.lean](Execution/Collectives/WgmmaRecordRules.lean) | WGMMA：协议记录的通用推导 | `WgmmaData.issue_event_at`、`WgmmaData.record_unique` |
| [WgmmaSharedReadRules.lean](Execution/Collectives/WgmmaSharedReadRules.lean) | WGMMA：共享读取、读取的通用推导 | `read_bind_success`、`wgmmaSharedRead_actual_access` |

## Execution/Memory

实际 load/store、固定参数、普通输入、字节宽度和事件来源的推导。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [EntryParameterWriteRules.lean](Execution/Memory/EntryParameterWriteRules.lean) | 入口参数：写入的通用推导 | `forM_except_unit`、`checkEntryParameterWrite_global_of_no_alias` |
| [FixedInputRules.lean](Execution/Memory/FixedInputRules.lean) | 输入、固定输入的通用推导 | `readLoadValue_fixed_oracle_irrelevant`、`readMemoryBytes_fixed_oracle_irrelevant`、`evalLoad_fixed_oracle_irrelevant` |
| [GraphMemoryEventInvariantRules.lean](Execution/Memory/GraphMemoryEventInvariantRules.lean) | 字节内存、实际事件的通用推导 | `events_memory_ready`、`graph_memory_ready`、`graph_conflict_iff_virtual` |
| [GraphMemoryWidthRules.lean](Execution/Memory/GraphMemoryWidthRules.lean) | 访问宽度、字节内存的通用推导 | `events_memory_widths`、`graph_memory_widths`、`graph_uniform_conflicts_avoid_tensormap` |
| [LoadSourceRules.lean](Execution/Memory/LoadSourceRules.lean) | 来源身份的通用推导 | `readLoadValue_oracle_of_nonparam` |
| [MemoryAccessRules.lean](Execution/Memory/MemoryAccessRules.lean) | 字节内存、实际访问的通用推导 | `makeMemoryAccess_sound`、`readOracleBytes_sound`、`makeMemoryAccess_input_span` |
| [MemoryDataRules.lean](Execution/Memory/MemoryDataRules.lean) | 字节内存、数据值的通用推导 | `memoryData_error_bind`、`memoryData_throw`、`memoryData_bind_success` |
| [MemoryEventInvariantRules.lean](Execution/Memory/MemoryEventInvariantRules.lean) | 字节内存、实际事件的通用推导 | `MemoryEventsWellFormedAndMapped`、`memory_events_ready_of_fresh`、`memory_events_ready_of_equal` |
| [MemoryEventLaunchOriginRules.lean](Execution/Memory/MemoryEventLaunchOriginRules.lean) | 事件来源、字节内存的通用推导 | `origin_bind_success`、`origin_error_bind`、`origin_throw` |
| [MemorySpaceRules.lean](Execution/Memory/MemorySpaceRules.lean) | 字节内存的通用推导 | `evalLoad_illegal_resolved_semantics`、`evalStore_readonly_resolved_destination`、`evalStore_illegal_resolved_semantics` |
| [OrdinaryByteInputRules.lean](Execution/Memory/OrdinaryByteInputRules.lean) | 输入的通用推导 | `readMemoryBytes_ordinary_success` |
| [OrdinaryFenceEventRules.lean](Execution/Memory/OrdinaryFenceEventRules.lean) | 实际事件的通用推导 | `evalFence_event_in_context`、`evalReleaseFence_ordinary_pattern`、`evalAcquireFence_ordinary_pattern` |
| [OrdinaryInputRules.lean](Execution/Memory/OrdinaryInputRules.lean) | 输入的通用推导 | `forM_ok_unit` |
| [OrdinaryLoadCursorRules.lean](Execution/Memory/OrdinaryLoadCursorRules.lean) | 基础性质的通用推导 | `loadNextQuery_of_ordinary` |
| [ParameterAddressRules.lean](Execution/Memory/ParameterAddressRules.lean) | 入口参数：基础性质的通用推导 | `entryParameterAddress_single_window`、`parameterToGeneric_single_window`、`parameterSpanCompatible_single_window` |
| [ParameterLoadSourceRules.lean](Execution/Memory/ParameterLoadSourceRules.lean) | 入口参数：来源身份的通用推导 | `readLoadValue_parameter_source` |
| [ParameterTensorMapRules.lean](Execution/Memory/ParameterTensorMapRules.lean) | tensor-map：基础性质的通用推导 | `readTensorMap_of_image` |
| [RealMemoryForwardRules.lean](Execution/Memory/RealMemoryForwardRules.lean) | 实数：字节内存的通用推导 | `actual_load`、`actual_store` |
| [RealMemoryRules.lean](Execution/Memory/RealMemoryRules.lean) | 实数：字节内存的通用推导 | `load`、`store`、`readResult` |
| [ScalarMemoryGraphRules.lean](Execution/Memory/ScalarMemoryGraphRules.lean) | 标量执行：字节内存的通用推导 | `GraphContext`、`graph_memory_cases`、`raw_memory_facts` |
| [ScalarMemoryOriginRules.lean](Execution/Memory/ScalarMemoryOriginRules.lean) | 标量执行：事件来源、字节内存的通用推导 | `retiredClock`、`MemoryOriginsBefore`、`retired_clock_le` |
| [ScalarMemoryRegimeRules.lean](Execution/Memory/ScalarMemoryRegimeRules.lean) | 标量执行：字节内存的通用推导 | `dataProfile`、`MemoryRegime`、`StateMemoryRegime` |
| [ScalarMemoryStartRules.lean](Execution/Memory/ScalarMemoryStartRules.lean) | 从实际标量执行推导内存与完成晚于初始 threadStart，保留真实入口事件 | `MemoryOriginsAfterStart`、`evalOpcode_preserves_memory_after_start`、`step_preserves_memory_after_start` |
| [ScalarMemoryThreadRules.lean](Execution/Memory/ScalarMemoryThreadRules.lean) | 从实际事件记录与程序点线程身份恢复写事件所在的真实线程事件列表 | `store_event_thread_member` |
| [ScalarMemoryWellFormedRules.lean](Execution/Memory/ScalarMemoryWellFormedRules.lean) | 标量执行：良构条件、字节内存的通用推导 | `StateMemoryWellFormed`、`evalOpcode_preserves_memory_well_formed`、`step_preserves_memory_well_formed` |
| [ScalarMemoryWidthRules.lean](Execution/Memory/ScalarMemoryWidthRules.lean) | 标量执行：访问宽度、字节内存的通用推导 | `tensorMapWidthSeparated_of_generic`、`MemoryEventsTensorMapWidthSeparated`、`memory_widths_of_fresh` |
| [VectorComponentProvenance.lean](Execution/Memory/VectorComponentProvenance.lean) | 向量访存：基础性质的通用推导 | `component_bind_success`、`component_error_bind`、`component_pure_bind` |
| [VectorMemoryRules.lean](Execution/Memory/VectorMemoryRules.lean) | 向量访存：字节内存的通用推导 | `vector_bind_success`、`vector_error_bind`、`vector_throw` |
| [VectorMemoryWidthRules.lean](Execution/Memory/VectorMemoryWidthRules.lean) | 向量访存：访问宽度、字节内存的通用推导 | `width_error_bind`、`width_throw`、`vectorLoad_proxy` |

## Execution/State

状态、寄存器读写、frame、控制事件与启动归属等运行性质。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AddressConversionRules.lean](Execution/State/AddressConversionRules.lean) | 数值转换的通用推导 | `cvta_bind_success`、`cvta_error_bind`、`cvta_throw` |
| [AtomicCopyMemoryWidthRules.lean](Execution/State/AtomicCopyMemoryWidthRules.lean) | 访问宽度、字节内存的通用推导 | `ScalarType.memoryBytes_le_sixteen`、`encoded_memory_value_le_sixteen`、`evalAtomic_preserves_memory_widths` |
| [AtomicDataRules.lean](Execution/State/AtomicDataRules.lean) | 数据值的通用推导 | `atomicData_bind_success`、`atomicData_throw`、`atomicData_error_bind` |
| [ByteGraphFacetRules.lean](Execution/State/ByteGraphFacetRules.lean) | 基础性质的通用推导 | `all_facet_shapes`、`conflictAt_access_endpoints` |
| [ConflictEventRules.lean](Execution/State/ConflictEventRules.lean) | 访问冲突、实际事件的通用推导 | `evalLoad_conflict_prerequisites`、`evalStore_conflict_prerequisites`、`evalStore_load_conflict_iff_virtual` |
| [ControlEventLaunchOriginRules.lean](Execution/State/ControlEventLaunchOriginRules.lean) | 事件来源、实际事件的通用推导 | `origin_bind_success`、`origin_error_bind`、`origin_throw` |
| [ControlMemoryEventInvariantRules.lean](Execution/State/ControlMemoryEventInvariantRules.lean) | 字节内存、实际事件的通用推导 | `control_bind_success`、`control_error_bind`、`control_throw` |
| [CopyMBarrierDataRules.lean](Execution/State/CopyMBarrierDataRules.lean) | mbarrier：数据值的通用推导 | `copyMBarrierControlEvents`、`evalCopyMBarrier_event_provenance`、`copyMBarrierControlEvents_length` |
| [CvtaParamRules.lean](Execution/State/CvtaParamRules.lean) | 基础性质的通用推导 | `cvtaData_bind_success`、`cvtaData_error_bind`、`cvtaData_throw` |
| [EventLaunchOriginRules.lean](Execution/State/EventLaunchOriginRules.lean) | 事件来源、实际事件的通用推导 | `EventsInLaunch`、`EventsInLaunch.append`、`events_in_launch_of_equal` |
| [ExecutionInitialMemory.lean](Execution/State/ExecutionInitialMemory.lean) | 字节内存、实际执行的通用推导 | `KernelLaunch.withInitial`、`rebaseInitial`、`rebaseInitial_finalState` |
| [MatrixRegisterFrameRules.lean](Execution/State/MatrixRegisterFrameRules.lean) | 未修改部分保持、寄存器使用的通用推导 | `writeRegisters_register_frame`、`LdMatrixData.next_register_frame`、`MmaData.next_register_frame` |
| [MatrixRegisterRules.lean](Execution/State/MatrixRegisterRules.lean) | 寄存器使用的通用推导 | `registerFold_unchanged`、`registerFold_value`、`writeRegisters_lookup` |
| [ObservedMemorySourceRules.lean](Execution/State/ObservedMemorySourceRules.lean) | 来源身份、字节内存的通用推导 | `memory_event_source` |
| [ObservedReadSourceRules.lean](Execution/State/ObservedReadSourceRules.lean) | 来源身份、读取的通用推导 | `non_global_read_event_in_execution` |
| [ObservedWriteSourceRules.lean](Execution/State/ObservedWriteSourceRules.lean) | 来源身份、写入的通用推导 | `write_event_in_execution` |
| [Observer.lean](Execution/State/Observer.lean) | 最终观察的通用推导 | `observer_source_of_latest`、`observer_value_of_latest`、`observer_value_of_no_write` |
| [OrderedMemoryPatternRules.lean](Execution/State/OrderedMemoryPatternRules.lean) | 字节内存、顺序关系的通用推导 | `ordered_memory_strength_iff`、`memory_not_release_fence`、`memory_not_acquire_fence` |
| [PlainEventRules.lean](Execution/State/PlainEventRules.lean) | 实际事件、普通事件的通用推导 | `PlainEvent`、`PlainEvents`、`PlainEvents.no_asyncIssue` |
| [RegisterFootprintBounds.lean](Execution/State/RegisterFootprintBounds.lean) | 寄存器使用的通用推导 | `Opcode.staticOrdinaryRegisterFootprint`、`ordinary_register_footprint_static`、`Instruction.ordinaryReadUpper` |
| [RegisterMemoryRules.lean](Execution/State/RegisterMemoryRules.lean) | 字节内存、寄存器使用的通用推导 | `register_bind_success`、`register_throw`、`register_ok_bind` |
| [RegisterUseProvenance.lean](Execution/State/RegisterUseProvenance.lean) | 寄存器使用的通用推导 | `registerUseAt_source` |
| [ScalarMatrixEventRules.lean](Execution/State/ScalarMatrixEventRules.lean) | 证明任意成功标量指令不能新增ldmatrix控制事件，保持已有事件来源 | `NoNewLdMatrixEvents`、`frame_bind_success`、`scalar_error_bind` |
| [ScalarRegisterRules.lean](Execution/State/ScalarRegisterRules.lean) | 标量执行：寄存器使用的通用推导 | `scalar_error_bind`、`scalar_throw`、`register_bind_success` |
| [ScalarStateRules.lean](Execution/State/ScalarStateRules.lean) | 标量执行：基础性质的通用推导 | `scalar_error_bind`、`scalar_throw`、`NoNewMemoryEvents` |
| [TensorMapReplaceDataRules.lean](Execution/State/TensorMapReplaceDataRules.lean) | 实际旧描述符/替换操作数来源、字段保持、字节载荷和精确状态变化 | `replace_bind_success`、`replace_error_bind`、`replace_throw` |
| [TensorMapReplaceEventRules.lean](Execution/State/TensorMapReplaceEventRules.lean) | 描述符更新的分配/合法性、事件启动归属、前缀保持和无隐式proxy fence | `evalTensorMapReplace_preserves_memory_ready`、`evalTensorMapReplace_events_in_launch`、`evalTensorMapReplace_no_new_proxy_fences` |
| [TensorMapReplaceFacetRules.lean](Execution/State/TensorMapReplaceFacetRules.lean) | tensor-map：基础性质的通用推导 | `evalTensorMapReplace_separate_facets`、`replacement_facets_program_order`、`replacement_facets_reject_later_write` |
| [UnifiedEventLaunchOriginRules.lean](Execution/State/UnifiedEventLaunchOriginRules.lean) | 事件来源、实际事件的通用推导 | `evalOpcode_preserves_events_in_launch`、`step_preserves_events_in_launch`、`tick_preserves_events_in_launch` |
| [UnifiedMemoryEventInvariantRules.lean](Execution/State/UnifiedMemoryEventInvariantRules.lean) | 字节内存、实际事件的通用推导 | `emitKinds_preserves_memory_ready`、`evalOpcode_preserves_memory_ready`、`step_preserves_memory_ready` |
| [UnifiedMemoryWidthRules.lean](Execution/State/UnifiedMemoryWidthRules.lean) | 访问宽度、字节内存的通用推导 | `TensorMapReadOnlyOpcode`、`ProgramReadOnlyTensorMaps`、`memory_widths_of_no_new` |

## Execution/Trace

实际 run 的 PC、时钟、事件索引、源码身份和程序身份性质。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [EventIndexRules.lean](Execution/Trace/EventIndexRules.lean) | 事件索引、实际事件的通用推导 | `indexOfEvent`、`eventAt_indexOfEvent` |
| [FilteredPrefixLookupRules.lean](Execution/Trace/FilteredPrefixLookupRules.lean) | 追加投影不可见的事件后，保留全部原事件 ID 的投影查找，包括前缀之外的 ID | `projected_lookup_append_of_tail_none` |
| [FilteredRangePrefixRules.lean](Execution/Trace/FilteredRangePrefixRules.lean) | 后缀不能满足谓词时有限历史计数保持；用于真实提交组计数 | `filter_range_eq_prefix` |
| [InstructionClockRules.lean](Execution/Trace/InstructionClockRules.lean) | 指令时钟的通用推导 | `clock_error_bind`、`clock_throw`、`clock_bind_success` |
| [OpcodeClockRules.lean](Execution/Trace/OpcodeClockRules.lean) | 指令时钟的通用推导 | `opcodeClock_bind_success`、`opcodeClock_error_bind`、`opcodeClock_throw` |
| [OpcodePCRules.lean](Execution/Trace/OpcodePCRules.lean) | 程序计数器的通用推导 | `opcodePC_bind_success`、`opcodePC_error_bind`、`opcodePC_throw` |
| [ProgramIdentityAsyncRules.lean](Execution/Trace/ProgramIdentityAsyncRules.lean) | 异步操作：身份保持的通用推导 | `programPoints_empty_of_no_program`、`program_identity_after_tma`、`WgmmaData.program_identity` |
| [ProgramIdentityControlRules.lean](Execution/Trace/ProgramIdentityControlRules.lean) | 身份保持、控制记录的通用推导 | `initial_program_identity`、`emit_one_program_identity`、`emit_two_program_identity` |
| [ProgramIdentityGraphRules.lean](Execution/Trace/ProgramIdentityGraphRules.lean) | 身份保持的通用推导 | `observed_unique_program_points` |
| [ProgramIdentityRules.lean](Execution/Trace/ProgramIdentityRules.lean) | 身份保持的通用推导 | `programPoints`、`StateProgramIdentity`、`programPoints_append` |
| [RunClockBoundRules.lean](Execution/Trace/RunClockBoundRules.lean) | 指令时钟、有限运行的通用推导 | `step_instruction_le_next`、`tick_instruction_le_next`、`run_instruction_le_steps` |
| [RunClockRules.lean](Execution/Trace/RunClockRules.lean) | 指令时钟、有限运行的通用推导 | `step_instruction_of_running`、`tick_instruction_of_running`、`run_instruction_of_running` |
| [RunEventRules.lean](Execution/Trace/RunEventRules.lean) | 实际事件、有限运行的通用推导 | `scalar_error_bind`、`scalar_throw`、`bind_success` |
| [RunPCBoundRules.lean](Execution/Trace/RunPCBoundRules.lean) | 程序计数器、有限运行的通用推导 | `step_pc_lower_bound`、`tick_pc_lower_bound`、`run_pc_lower_bound` |
| [RunRules.lean](Execution/Trace/RunRules.lean) | 有限运行的通用推导 | `exited_run_no_fault_prefix`、`run_unconditional_opcode_success_of_exit`、`run_unconditional_load_success_of_exit` |
| [SourceIdentityGraphRules.lean](Execution/Trace/SourceIdentityGraphRules.lean) | 来源身份、身份保持的通用推导 | `observed_async_event_in_execution`、`observed_async_identity_rules` |
| [SourceIdentityRules.lean](Execution/Trace/SourceIdentityRules.lean) | 来源身份、身份保持的通用推导 | `StateSourceIdentity`、`state_source_identity_of_events_equal`、`initial_source_identity` |
| [UniformEventLookupRules.lean](Execution/Trace/UniformEventLookupRules.lean) | 实际事件的通用推导 | `flatMap_finRange_getElem` |

## Observation

实际前缀与 Observer 读取区间性质；用于从输出写入推导最终内存。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [NonObserverProjectionRules.lean](Observation/NonObserverProjectionRules.lean) | 仅用于证明的非 Observer 事件投影及查找反射；完整观察图仍用于一致性验证 | `nonObserverEvent`、`non_observer_event_lookup_iff` |
| [ObservationIntervalRules.lean](Observation/ObservationIntervalRules.lean) | 读取区间的通用推导 | `Observation.same_interval`、`Observation.same_proxy`、`Observation.endpoints` |
| [ObservedPrefixEventRules.lean](Observation/ObservedPrefixEventRules.lean) | 实际事件、执行前缀的通用推导 | `observed_event_of_prefix` |

## Relations

从既有通信、cause、scope 和 proxy 条件推导顺序、读源排除及 race 性质。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AsyncSameProxyRules.lean](Relations/AsyncSameProxyRules.lean) | 异步操作：proxy 条件的通用推导 | `same_cta_async_base_into_cause` |
| [AtomicOrderingRules.lean](Relations/AtomicOrderingRules.lean) | 顺序关系的通用推导 | `strong_communication_two_cycle_forbidden` |
| [BaseCausalityPathRules.lean](Relations/BaseCausalityPathRules.lean) | 因果关系、关系路径的通用推导 | `TC.first_step`、`wgmma_base_primitive_path`、`primitive_path_wgmma_base` |
| [BulkCompletionCoherenceRules.lean](Relations/BulkCompletionCoherenceRules.lean) | bulk copy：coherence的通用推导 | `async_effect_same_cta_self`、`bulk_acquiring_wait_not_before_own_issue` |
| [CausalityAbsenceRules.lean](Relations/CausalityAbsenceRules.lean) | 因果关系的通用推导 | `wgmmaAwareProxyPreserved_iff_without_completions`、`wgmmaAwareCause_iff_without_completions` |
| [CausalityOrderingEvidence.lean](Relations/CausalityOrderingEvidence.lean) | 因果关系、顺序关系的通用推导 | `CausalityOrderingEvidence`、`CausalityProtocolEvidence.orderingEvidence`、`CandidateConstraints.causalityOrderingEvidence` |
| [CausalityProtocolEvidence.lean](Relations/CausalityProtocolEvidence.lean) | 因果关系的通用推导 | `CausalityProtocolEvidence`、`CandidateConstraints.causalityProtocolEvidence` |
| [CauseEndpointRules.lean](Relations/CauseEndpointRules.lean) | 因果端点/路径的通用推导 | `wgmmaAwareProxyPreserved_accesses`、`wgmmaAwareCause_accesses`、`accessesAddress_has_actual_payload` |
| [CollectiveProxyEventRules.lean](Relations/CollectiveProxyEventRules.lean) | proxy：集体协议、实际事件的通用推导 | `bind_success`、`evalLdMatrix_no_new_proxy_fences`、`readWgmmaA_no_proxy_fences` |
| [ControlProxyEventRules.lean](Relations/ControlProxyEventRules.lean) | proxy：实际事件、控制记录的通用推导 | `control_bind_success`、`control_error_bind`、`control_throw` |
| [CopyWaitCausalityRules.lean](Relations/CopyWaitCausalityRules.lean) | 因果关系、等待的通用推导 | `wgmmaAwareProxyPreserved_iff_copy_waits_only`、`wgmmaAwareCause_iff_copy_waits_only` |
| [DataProxyEventRules.lean](Relations/DataProxyEventRules.lean) | proxy：数据值、实际事件的通用推导 | `bind_success`、`error_bind`、`throw_fault` |
| [GraphProxyEventRules.lean](Relations/GraphProxyEventRules.lean) | proxy：实际事件、proxy 条件的通用推导 | `events_proxy_fence_validity`、`graph_proxy_fence_metadata` |
| [PlainAcquireReleaseRules.lean](Relations/PlainAcquireReleaseRules.lean) | 普通事件的通用推导 | `PlainEvents.copy_acquire_release_iff`、`PlainEvents.copy_order_iff_ordinary`、`PlainEvents.integrated_base_eq_ordinary` |
| [PlainCausalityRules.lean](Relations/PlainCausalityRules.lean) | 因果关系、普通事件的通用推导 | `PlainEvents.copy_order_is_completion`、`PlainEvents.base_into`、`PlainEvents.proxy_base_into` |
| [PlainSynchronizationOrderRules.lean](Relations/PlainSynchronizationOrderRules.lean) | 在实际普通事件范围对完整 base/synchronization/proxy/cause 公式证明递增，不删除未证缺席的完成分支 | `PlainEvents.proxy_sync_forward`、`PlainEvents.cause_sync_forward` |
| [ProxyBasePathRules.lean](Relations/ProxyBasePathRules.lean) | proxy：关系路径、proxy 条件的通用推导 | `genericProxyLeg_base`、`bidirectionalProxyPreservedBase_base`、`proxyPreservedBaseFor_base_of_not_generic` |
| [ProxyFenceSeparationRules.lean](Relations/ProxyFenceSeparationRules.lean) | proxy：proxy 条件的通用推导 | `proxyFence_event`、`proxy_fence_not_ordinary_release`、`proxy_fence_not_ordinary_acquire` |
| [ProxyFenceUnifiedFrameRules.lean](Relations/ProxyFenceUnifiedFrameRules.lean) | proxy：未修改部分保持、proxy 条件的通用推导 | `proxyFence_bind_success`、`evalProxyFence_data_provenance`、`evalProxyFence_control_frame` |
| [ProxyMeasureRules.lean](Relations/ProxyMeasureRules.lean) | 从既有完整 alias/proxy/同步路径推导严格索引度量；不生成新因果边、不添加模型公理 | `generic_proxy_leg_lt`、`source_proxy_bridge_lt`、`destination_proxy_bridge_lt` |
| [RMWCommunicationRules.lean](Relations/RMWCommunicationRules.lean) | 通信关系的通用推导 | `moral_memory_strength_symm`、`rmw_read_has_write`、`sc_per_location_forbids_two_strong_communications` |
| [ReadIntervalRules.lean](Relations/ReadIntervalRules.lean) | 读取、读取区间的通用推导 | `read_source_between_writes`、`read_value_between_writes` |
| [ReadWriteRaceRules.lean](Relations/ReadWriteRaceRules.lean) | race 条件、读取的通用推导 | `readonly_no_race_of_comparable` |
| [SCOrderRules.lean](Relations/SCOrderRules.lean) | 顺序关系的通用推导 | `fenceSCOrder`、`fenceSCOrder_irreflexive`、`fenceSCOrder_transitive` |
| [ScalarProxyEventRules.lean](Relations/ScalarProxyEventRules.lean) | 标量执行：实际事件、proxy 条件的通用推导 | `rawProxyFence`、`scalar_error_bind`、`scalar_throw` |
| [TensorMapProxyRules.lean](Relations/TensorMapProxyRules.lean) | tensor-map：proxy 条件的通用推导 | `proxy_bind_success`、`readWgmmaA_memory_proxy`、`WgmmaData.tensormap_in_previous` |
| [TensormapCauseRules.lean](Relations/TensormapCauseRules.lean) | tensormap fence：因果端点/路径的通用推导 | `wgmmaReadOf_memoryProxy`、`supported_bidirectional_not_tensormap`、`no_bidirectional_tensormap_destination` |
| [UnifiedProxyEventRules.lean](Relations/UnifiedProxyEventRules.lean) | proxy：实际事件、proxy 条件的通用推导 | `ProxyFenceEventsValid`、`proxy_fences_valid_of_no_new`、`proxy_fences_valid_of_equal` |
| [UniformCauseTransferRules.lean](Relations/UniformCauseTransferRules.lean) | 因果端点/路径的通用推导 | `wgmmaAwareProxyPreserved_transfer_without_tensormap_destination`、`wgmmaAwareCause_transfer_without_tensormap_destination`、`uniform_cause_transfer_without_tensormap_destination` |
| [UniformProxyTransferRules.lean](Relations/UniformProxyTransferRules.lean) | proxy：proxy 条件的通用推导 | `covers_of_same_space_no_range`、`accessesAddress_same_space`、`sourceProxyBridge_transfer` |
| [WriteonlyRaceRules.lean](Relations/WriteonlyRaceRules.lean) | race 条件、写入的通用推导 | `writeonly_no_race_of_comparable` |

## Values

有限数值、编码、16 位规范化、实数转换与 swizzle 范围的数学引理。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [BitVectorPerturbation.lean](Values/BitVectorPerturbation.lean) | 向量访存：位向量扰动的通用推导 | `xor_low_seven_change`、`add_relative_xor_eq_change`、`nat_and_eq_of_same_low` |
| [CodecSizeRules.lean](Values/CodecSizeRules.lean) | 编解码长度的通用推导 | `encodeBitScalar_size`、`encodeRawScalar_size`、`encodeMemoryValue_memoryBytes` |
| [ContiguousArrayRules.lean](Values/ContiguousArrayRules.lean) | 基础性质的通用推导 | `finRange_values`、`finRange_flatMap_offsets`、`finRange_flatMap_uniform_length` |
| [FiniteRealSumRules.lean](Values/FiniteRealSumRules.lean) | 实数：有限和、有限值的通用推导 | `realFinSum_eq_sum`、`realFinSum_eq_sum_range` |
| [FiniteRules.lean](Values/FiniteRules.lean) | 有限值的通用推导 | `traverseFin_success`、`traverseFin_of_success` |
| [Integer16FrameRules.lean](Values/Integer16FrameRules.lean) | 16 位整数：未修改部分保持的通用推导 | `input_bind_success`、`writeInputValue_frame`、`writeIntegerResult_frame` |
| [Integer16MaskingRules.lean](Values/Integer16MaskingRules.lean) | 16 位整数：数值掩码的通用推导 | `integer16ArithmeticWord_masked`、`integer16ArithmeticWord_retained`、`integer16Result_preserves_nominal_low_half` |
| [IntegerTypedMemorySourceRules.lean](Values/IntegerTypedMemorySourceRules.lean) | 来源身份、字节内存的通用推导 | `unsigned_memory_word` |
| [RankedKeyOrderRules.lean](Values/RankedKeyOrderRules.lean) | 有限事件索引的分层 key 顺序与长度变化保持；只做编号算术，不新增 PTX 次序 | `ranked_key_lt_iff`、`ranked_key_lt_stride_invariant`、`ranked_key_le_stride_invariant` |
| [RealConversionRules.lean](Values/RealConversionRules.lean) | 实数：数值转换的通用推导 | `realCvt_bind_success`、`evalRealConversion_provenance`、`evalRealConversion_control_frame` |
| [SwizzleRangeRules.lean](Values/SwizzleRangeRules.lean) | swizzle 范围的通用推导 | `swizzle32_sector`、`swizzle32_aligned_interval`、`swizzle32_even` |

## Witness

构造合法关系、次序及协议匹配时所需的通用编号/排名引理。

| 文件 | 用途 | 源码声明示例 |
| --- | --- | --- |
| [AsyncGroupRankRules.lean](Witness/AsyncGroupRankRules.lean) | 异步操作：见证次序、提交组的通用推导 | `commits_before_strict`、`first_commit_before_wait`、`required_group_zero_of_commit` |
| [BarrierSourceOrdinalRules.lean](Witness/BarrierSourceOrdinalRules.lean) | barrier：来源身份、来源序号的通用推导 | `FullCTASourceInventory`、`ordinal`、`ordinal_at` |
| [ForwardSingleWriterCandidateRules.lean](Witness/ForwardSingleWriterCandidateRules.lean) | 写入的通用推导 | `baseGraph`、`Evidence`、`witness` |
| [ForwardSingleWriterSourceRules.lean](Witness/ForwardSingleWriterSourceRules.lean) | 按实际读取身份选择已先行的唯一写源或 W0，保留全部访问/映像，并由实际载荷与顺序证据证明原内存字段；不是最终 Consistent 证书 | `selectedSource`、`rf`、`co` |
| [IndependentWriterObservationRules.lean](Witness/IndependentWriterObservationRules.lean) | 从实际候选的逐读证据推出真实 Observer 的初值或实际 store 来源 | `observed_payload`、`allocated_observed_payload` |
| [IndependentWriterWitnessRules.lean](Witness/IndependentWriterWitnessRules.lean) | 写入、独立写入者的通用推导 | `baseGraph`、`Evidence`、`selectedSource` |
| [WgmmaSourceOrdinalRules.lean](Witness/WgmmaSourceOrdinalRules.lean) | WGMMA：来源身份、来源序号的通用推导 | `WgmmaSourceSequence`、`generation_strictMono`、`generation_range` |
