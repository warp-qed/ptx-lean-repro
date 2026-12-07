import Kernels.HopperMatmulParam.WitnessWgmmaProtocolProof
import Kernels.HopperMatmulParam.WitnessMBarrierProtocolProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- This half-input kernel's implicit complete-tx control has its actual
data-slot count. The bound is recovered from real events and fixed maps. -/
theorem matrix_complete_tx_fixed_slot
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (record : MBarrierRecord) (bytes : Nat)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record)
    (operation : record.operation = .update (.completeTx bytes) none) :
    ∃ (event : Event SymbolicByte) (thread : ThreadId) (clock agent : Nat),
      (w.graph (matrixObserved p profile initial a b pre)).event? id = some event ∧
      event.origin = .asynchronous thread clock agent (bytes+1) := by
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
    rw [matrix_tile_copy_kind] at kind
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
    refine ⟨_,(geometry p).threadId (coord p 0),
      matrixTileCopyClock p profile initial a b pre tile role,0,here,?_⟩
    rw [matrix_tile_copy_origin]
    have slots : 2*(inputMap p role).elements+1 = (inputMap p role).transferBytes+1 := by
      rw [original_map_element_count,original_map_transfer_bytes]
      fin_cases role <;> rfl
    rw [slots]

#print axioms matrix_complete_tx_fixed_slot
end HopperMatmulParam.Witness
