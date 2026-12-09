import Common.Proof

/-! Check the foundational lemmas only. This file does not assert completion
of the PTX model or migration of either kernel. -/
#print axioms PTX.Model.Rel.tc_trans
#print axioms PTX.Model.Footprint.at_mem
#print axioms PTX.Model.Scope.includes_trans
#print axioms PTX.Model.represented_real_unique
#print axioms PTX.Model.ByteGraph.rmw_cannot_read_own_write
#print axioms PTX.Model.ByteGraph.initial_not_after_write
#print axioms PTX.Model.ByteGraph.observer_source_of_latest
#print axioms PTX.Model.ByteGraph.observer_value_of_latest
#print axioms PTX.Model.ByteGraph.observer_value_of_no_write

#print axioms PTX.Model.ExecutionGraph.po_acyclic
#print axioms PTX.Model.Coord3.linear_lt
#print axioms PTX.Model.LaunchGeometry.threadCoord_mem
#print axioms PTX.Model.ExecutionGraph.generic_cause_from_barrier_chain
#print axioms PTX.Model.ExecutionGraph.completion_cause_from_exit
#print axioms PTX.Model.ExecutionGraph.nonexempt_thread_synchronizes

#print axioms PTX.Model.bitBytes_injective
#print axioms PTX.Model.integerBytes_injective

#print axioms PTX.Model.div_zero_allows_every_word
#print axioms PTX.Model.rem_zero_allows_every_word
#print axioms PTX.Model.MachineState.stepScalar_false_guard
#print axioms PTX.Model.MachineState.runScalar_after_exit

#print axioms PTX.Model.MachineState.step_false_guard
#print axioms PTX.Model.MachineState.run_after_exit
#print axioms PTX.Model.MachineState.step_scalar
#print axioms PTX.Model.ExecutionCandidate.complete_faultFree
#print axioms PTX.Model.ExecutionCandidate.event_mem
#print axioms PTX.Model.ObservedExecution.observe_allocated
#print axioms PTX.Model.ObservedExecution.observer_reads_site
#print axioms PTX.Model.ExecutionGraph.shuffle_self_value
#print axioms PTX.Model.ExecutionGraph.async_not_in_po

#print axioms PTX.Model.shuffle_up_underflow
#print axioms PTX.Model.shuffle_down_overflow
#print axioms PTX.Model.shuffle_index_broadcast_zero

#print axioms PTX.Model.MBarrierCounts.finish_with_transactions
#print axioms PTX.Model.MBarrierCounts.advance_valid
#print axioms PTX.Model.MBarrierCounts.early_complete_tx_retains_negative

#print axioms PTX.Model.MBarrierCounts.update_valid
#print axioms PTX.Model.MBarrierLife.uninitialized_update
#print axioms PTX.Model.MBarrierLife.current_phase_cannot_succeed
#print axioms PTX.Model.MBarrierLife.successful_primary_wait_precedes_current
#print axioms PTX.Model.ExecutionGraph.mbarrier_history_initialized
#print axioms PTX.Model.ExecutionGraph.successful_primary_wait_has_completed_phase
#print axioms PTX.Model.real_exp2_positive
#print axioms PTX.Model.real_exp2_zero
#print axioms PTX.Model.ByteGraph.strong_writes_co_comparable
#print axioms PTX.Model.ByteGraph.racing_writes_not_co

#print axioms PTX.Model.zero_fill_represents_real_zero
#print axioms PTX.Model.paddedBytes_prefix
#print axioms PTX.Model.paddedBytes_zero
#print axioms PTX.Model.ExecutionGraph.copy_cause_after_group_wait
#print axioms PTX.Model.ExecutionGraph.copy_cause_after_cta_barrier
#print axioms PTX.Model.ExecutionGraph.copy_buffer_reuse_after_wait

#print axioms PTX.Model.packedRealBytes_injective
#print axioms PTX.Model.mma16816A_covers
#print axioms PTX.Model.mma16816B_covers
#print axioms PTX.Model.mma16816C_covers
#print axioms PTX.Model.mma16816A_owner_unique
#print axioms PTX.Model.mma16816B_owner_unique
#print axioms PTX.Model.mma16816C_owner_unique
#print axioms PTX.Model.mma16816Expected_is_product
#print axioms PTX.Model.ExecutionGraph.mma16816_result_from_actual_group

#print axioms PTX.Model.EventOrder.compare
#print axioms PTX.Model.ldMatrix_nontrans_selection
#print axioms PTX.Model.ldMatrix_trans_selection
#print axioms PTX.Model.ExecutionGraph.ldMatrix_source_has_actual_supplier

#print axioms PTX.Model.ExecutionGraph.bulk_complete_tx_count
#print axioms PTX.Model.ExecutionGraph.bulk_completion_wait_is_true
#print axioms PTX.Model.ExecutionGraph.bulk_completion_cause_has_actual_effect
#print axioms PTX.Model.ExecutionGraph.required_group_respects_family
#print axioms PTX.Model.ExecutionGraph.read_wait_does_not_complete_write
#print axioms PTX.Model.ExecutionGraph.async_release_has_real_issue
#print axioms PTX.Model.ExecutionGraph.async_acquire_has_observed_completion
#print axioms PTX.Model.ExecutionGraph.mbarrier_is_not_async_issue_order
#print axioms PTX.Model.ExecutionGraph.relaxed_wait_does_not_publish_bulk
#print axioms PTX.Model.ExecutionGraph.copy_mbarrier_tracks_only_earlier_copy
#print axioms PTX.Model.ExecutionGraph.copy_mbarrier_needs_acquiring_wait

#print axioms PTX.Model.swizzle16_involution
#print axioms PTX.Model.swizzle16_injective
#print axioms PTX.Model.swizzle16_keeps_byte_within_sector
#print axioms PTX.Model.wgmma_descriptor_fields_roundtrip
#print axioms PTX.Model.descriptor_byte_unit_roundtrip
#print axioms PTX.Model.wgmma_canonical_origin
#print axioms PTX.Model.wgmma_unswizzled_origin

#print axioms PTX.Model.tensor_map_negative_column_zero_fills
#print axioms PTX.Model.tensor_map_stride_two_ceil
#print axioms PTX.Model.ExecutionGraph.async_effect_has_unique_issue
#print axioms PTX.Model.ExecutionGraph.mbarrier_effect_not_group_completed

#print axioms PTX.Model.ExecutionGraph.causeForBase_mono
#print axioms PTX.Model.ExecutionGraph.ordinary_cause_subset_copy_aware_cause
#print axioms PTX.Model.ExecutionGraph.copy_cause_subset_copy_aware_cause
#print axioms PTX.Model.ExecutionGraph.bulk_publication_into_copy_aware_cause
#print axioms PTX.Model.ExecutionGraph.copy_mbarrier_publication_into_copy_aware_cause

#print axioms PTX.Model.wgmma64C_covers
#print axioms PTX.Model.wgmma64C_owner_unique
#print axioms PTX.Model.wgmma64A_covers
#print axioms PTX.Model.wgmma64A_owner_unique
#print axioms PTX.Model.wgmma_address_base_zero
#print axioms PTX.Model.wgmma_address_none
#print axioms PTX.Model.wgmma_pattern_permutation_involution
#print axioms PTX.Model.register_use_false_guard
#print axioms PTX.Model.operand_register_frame
#print axioms PTX.Model.ExecutionGraph.wgmma_control_has_all_actual_lanes

#print axioms PTX.Model.wgmma64B_covers
#print axioms PTX.Model.wgmma64B_owner_unique
#print axioms PTX.Model.wgmma64Expected_is_product
#print axioms PTX.Model.ExecutionGraph.wgmma_input_read_is_outside_po
#print axioms PTX.Model.ExecutionGraph.wgmma_has_no_automatic_issue_order

#print axioms PTX.Model.async_proxy_fence_has_both_directions
#print axioms PTX.Model.shared_cta_proxy_fence_excludes_global
#print axioms PTX.Model.ExecutionGraph.fenced_wgmma_has_no_intervening_ordinary_touch
#print axioms PTX.Model.ExecutionGraph.safe_wgmma_wait_has_no_early_ordinary_access

#print axioms PTX.Model.ExecutionGraph.bulk_acquire_from_implicit_release
#print axioms PTX.Model.ExecutionGraph.bulk_acquiring_completion_has_scoped_release
#print axioms PTX.Model.ExecutionGraph.unsuccessful_wait_does_not_publish_bulk

#print axioms PTX.Model.warpgroup_lane_identifies_thread
#print axioms PTX.Model.ExecutionGraph.copy_aware_cause_subset_wgmma_cause
#print axioms PTX.Model.ExecutionGraph.wgmma_control_is_not_memory_proxy_fence
#print axioms PTX.Model.ExecutionGraph.generic_write_to_wgmma_from_proxy_fence
#print axioms PTX.Model.ExecutionGraph.bulk_to_wgmma_into_cause
#print axioms PTX.Model.ExecutionGraph.wgmma_completion_into_cause
#print axioms PTX.Model.ExecutionGraph.wgmma_group_contains_issuing_thread
#print axioms PTX.Model.ExecutionGraph.wgmma_result_from_synchronized_actual_group
#print axioms PTX.Model.ExecutionGraph.synchronized_wgmma_has_actual_register_wait

#print axioms PTX.Model.ExecutionGraph.asynchronous_completion_sw
#print axioms PTX.Model.ExecutionGraph.asynchronous_cause_to_observer
#print axioms PTX.Model.ExecutionGraph.completion_proxy_does_not_refresh_tensormap

#print axioms PTX.Model.ExecutionGraph.completed_tensor_map_read_before_generic_reuse

#print axioms PTX.Model.ExecutionGraph.observation_has_actual_endpoints
#print axioms PTX.Model.ExecutionGraph.no_observation_from_nonwrite
#print axioms PTX.Model.CandidateConstraints.enabled_memory_laws
#print axioms PTX.Model.CandidateConstraints.observation_endpoints
#print axioms PTX.Model.ComponentConsistent.fault_free

#print axioms PTX.Model.ExecutionGraph.source_proxy_bridge_same_cta
#print axioms PTX.Model.ExecutionGraph.destination_proxy_bridge_same_cta

#print axioms PTX.Model.ExecutionGraph.directionalProxyPreservedBase_mono
#print axioms PTX.Model.ExecutionGraph.explicitProxyPreservedBase_mono

#print axioms PTX.Model.MachineState.explicit_mbarrier_invalid_form
#print axioms PTX.Model.MachineState.explicit_mbarrier_remote_token_rejected

#print axioms PTX.Model.cpAsyncEvents_issue
#print axioms PTX.Model.cpAsyncEvents_write
#print axioms PTX.Model.cpAsyncEvents_read
#print axioms PTX.Model.cpAsyncEvents_size
#print axioms PTX.Model.MachineState.evalCpAsync_nonempty
#print axioms PTX.Model.MachineState.evalCpAsync_zero_source
#print axioms PTX.Model.MachineState.cpAsyncSourceCount_ignore_true
#print axioms PTX.Model.MachineState.cpAsyncSourceCount_ignore_false
#print axioms PTX.Model.MachineState.evalCpAsync_zero_oracle_independent
#print axioms PTX.Model.ExecutionGraph.primary_mbarrier_sw_into_phase_sw
#print axioms PTX.Model.ExecutionGraph.mbarrier_phase_sw_requires_success

#print axioms PTX.Model.Coord3.linear_injective
#print axioms PTX.Model.Coord3.enumerate_nodup
#print axioms PTX.Model.LaunchGeometry.threadId_injective
#print axioms PTX.Model.LaunchGeometry.threadCoords_nodup
#print axioms PTX.Model.LaunchGeometry.threads_nodup
#print axioms PTX.Model.ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup

#print axioms PTX.Model.ExecutionGraph.bulk_to_wgmma_cross_cta_needs_proxy_fence
#print axioms PTX.Model.ExecutionGraph.bulkToWgmmaCause_mono
#print axioms PTX.Model.MachineState.evalCpAsync_inputs_and_data_provenance
#print axioms PTX.Model.ExecutionGraph.evalCpAsync_effects_in_context
#print axioms PTX.Model.ExecutionGraph.evalCpAsync_full_wait_in_context
#print axioms PTX.Model.MemoryAccess.payload_apply_of_heq
#print axioms PTX.Model.MachineState.CpAsyncDataEvidence.positive_byte_transport
#print axioms PTX.Model.MachineState.CpAsyncDataEvidence.zero_byte_transport
#print axioms PTX.Model.MachineState.evalCpAsync_byte_transport
#print axioms PTX.Model.MemoryAccess.atPhysical_iff_index
#print axioms PTX.Model.ExecutionGraph.wgmmaAwareCause_iff_without_completions
