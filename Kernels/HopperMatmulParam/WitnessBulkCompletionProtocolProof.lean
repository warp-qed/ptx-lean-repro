import Kernels.HopperMatmulParam.WitnessRefillObjectProvenanceProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_bulk_completion_provenance
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (record : MBarrierRecord) (bytes : Nat)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record)
    (operation : record.operation = .update (.completeTx bytes) none) :
    ∃ issue, (w.graph (matrixObserved p profile initial a b pre)).bulkCompleteTxOf issue id := by
  obtain ⟨event,here,kind,family⟩ := matrix_graph_object_event_family p profile initial a b pre w id record found
  cases family with
  | «initialize» stage =>
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | arrive tile =>
    rw [matrix_tile_arrival_kind] at kind
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | wait thread tile =>
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | completeCopy tile role =>
    let e := matrixObserved p profile initial a b pre
    have complete := matrix_observed_complete p profile initial a b pre
    by_cases early : tile.val < 2
    · let stage : Fin 2 := ⟨tile.val,early⟩
      obtain ⟨entry,rest⟩ := complete_entry p initial profile a b pre (coord p 0)
        (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0))
      obtain ⟨issue,completion,issueHere,completionHere,own⟩ :=
        source_prefill_completion_at_clock p profile initial a b pre e w complete entry stage role
      have sourceHere : (w.graph e).event? completion = some
          (copyObjectEvent p (coord p 0) (14+3*stage.val+role.val) (inputMap p role)
            (objectAddress p (coord p 0) stage)) := by
        simpa only [copyObjectEvent,input_map_transfer_bytes] using completionHere
      have actualHere : (w.graph e).event? id = some
          (copyObjectEvent p (coord p 0) (14+3*stage.val+role.val) (inputMap p role)
            (objectAddress p (coord p 0) stage)) := by
        simpa only [matrixTileCopyEvent,early,↓reduceDIte,matrixPrefillCopyEvent] using here
      exact copy_object_completion_at_event p profile initial a b pre e w complete (coord p 0)
        (14+3*stage.val+role.val) (inputMap p role) (objectAddress p (coord p 0) stage)
        issue completion id sourceHere own actualHere
    · let source := refillSourceIndex p tile early
      have inside : source.val+2 < p.slices.toNat := by
        dsimp only [source,refillSourceIndex]
        have bound := tile.isLt
        omega
      have eventEq : matrixTileCopyEvent p profile initial a b pre tile role =
          matrixRefillCopyEvent p profile initial a b pre source role := by
        simp only [matrixTileCopyEvent,early,↓reduceDIte]
        rfl
      have active := matrix_refill_active p profile initial a b pre source inside
      have member : matrixTileCopyEvent p profile initial a b pre tile role ∈
          (matrixObjectIteration p profile initial a b pre (coord p 0) source).refills := by
        rw [(matrixRefillSource p profile initial a b pre source).refills]
        simp only [canonicalRefillObjectEvents,active,show producerFlag p (coord p 0) = true from rfl,
          Bool.true_and,↓reduceIte]
        rw [eventEq]
        fin_cases role <;> simp [matrixRefillCopyEvent,matrixRefillClock,matrixRefillStage]
      obtain ⟨index,entry,snapshot,maps,single,clock,log⟩ :=
        matrix_object_iteration_source p profile initial a b pre (coord p 0) source
      exact matrix_refill_object_provenance p profile initial a b pre w (coord p 0) index
        (matrixObjectIteration p profile initial a b pre (coord p 0) source).counter p.slices
        (producerFlag p (coord p 0)) entry snapshot
        (matrixObjectIteration p profile initial a b pre (coord p 0) source).refills log _ id record bytes
        member here kind operation

theorem matrix_bulk_completion_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    (w.graph (matrixObserved p profile initial a b pre)).BulkCompletionProtocol := by
  refine ⟨matrix_bulk_completion_present p profile initial a b pre w,
    matrix_bulk_completion_unique p profile initial a b pre w,?_⟩
  intro id event record bytes here asynchronous kind operation
  have found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record := by
    simp only [ExecutionGraph.mbarrier?,here,kind]
  exact matrix_bulk_completion_provenance p profile initial a b pre w id record bytes found operation

#print axioms matrix_bulk_completion_provenance
#print axioms matrix_bulk_completion_protocol
end HopperMatmulParam.Witness
