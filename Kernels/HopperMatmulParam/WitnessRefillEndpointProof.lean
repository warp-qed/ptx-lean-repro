import Kernels.HopperMatmulParam.WitnessObjectEndpointProof
import Kernels.HopperMatmulParam.LoopArithmeticProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

structure OriginalObjectSnapshot
    (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (item : ObjectIteration) where
  index : Nat
  entry : MachineState
  snapshot : IterationSnapshot p initial profile thread O index item.counter p.slices
    (producerFlag p thread) entry
  single : snapshot.computed.steps=19
  clock : item.clock=(stagePrefix item.counter entry 8).instruction
  refills : item.refills=canonicalRefillObjectEvents p thread item.counter p.slices
    (producerFlag p thread) snapshot.computed.final

noncomputable def matrixRefillSource
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) :
    OriginalObjectSnapshot p initial profile (coord p 0) (matrixOracle p initial a b (coord p 0))
      (matrixObjectIteration p profile initial a b pre (coord p 0) tile) := by
  classical
  apply Classical.choice
  have actual:=matrix_object_iteration_source p profile initial a b pre (coord p 0) tile
  obtain ⟨index,entry,snapshot,single,clock,refills⟩:=
    object_iteration_original_refill p initial profile a b pre (coord p 0)
      (matrixOracle p initial a b (coord p 0)) p.slices (producerFlag p (coord p 0))
        (matrixObjectIteration p profile initial a b pre (coord p 0) tile) actual
  exact ⟨⟨index,entry,snapshot,single,clock,refills⟩⟩

noncomputable def matrixRefillClock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Nat :=
  (refillDispatch (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter
    p.slices true (matrixRefillSource p profile initial a b pre tile).snapshot.computed.final).instruction

noncomputable def matrixRefillStage
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Fin 2 :=
  stageIndex (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter

noncomputable def matrixRefillArrivalEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Event SymbolicByte :=
  expectObjectAt p (coord p 0) (matrixRefillStage p profile initial a b pre tile)
    (matrixRefillClock p profile initial a b pre tile)

noncomputable def matrixRefillCopyEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) : Event SymbolicByte :=
  copyObjectEvent p (coord p 0) (matrixRefillClock p profile initial a b pre tile+1+role.val)
    (inputMap p role) (objectAddress p (coord p 0) (matrixRefillStage p profile initial a b pre tile))

theorem matrix_refill_active
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val+2<p.slices.toNat) :
    refillFlag (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter p.slices=true := by
  have counter:=matrix_object_iteration_counter p profile initial a b pre (coord p 0) tile
  apply (refill_continues_nat _ p.slices (pre_slice_bound p initial a b pre) (by rw [counter];exact tile.isLt)).mpr
  rw [counter]
  exact inside

theorem matrix_refill_source_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (event : Event SymbolicByte)
    (member : event∈canonicalRefillObjectEvents p (coord p 0)
      (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter p.slices true
        (matrixRefillSource p profile initial a b pre tile).snapshot.computed.final) :
    event∈(matrixObserved p profile initial a b pre).events := by
  apply source_object_event_mem_observed p profile initial
    (matrixObserved p profile initial a b pre) (coord p 0)
  rw [(matrix_object_log_spec p profile initial a b pre (coord p 0)).2.2.2]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨matrixObjectIteration p profile initial a b pre (coord p 0) tile,List.getElem_mem _,?_⟩
  apply List.mem_append_right
  rw [(matrixRefillSource p profile initial a b pre tile).refills]
  exact member

theorem matrix_refill_arrival_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val+2<p.slices.toNat) :
    matrixRefillArrivalEvent p profile initial a b pre tile∈
      (matrixObserved p profile initial a b pre).events := by
  apply matrix_refill_source_event_mem p profile initial a b pre tile
  have active:=matrix_refill_active p profile initial a b pre tile inside
  simp only [canonicalRefillObjectEvents,active,Bool.true_and,↓reduceIte]
  exact List.mem_cons_self

theorem matrix_refill_copy_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val+2<p.slices.toNat) (role : Fin 2) :
    matrixRefillCopyEvent p profile initial a b pre tile role∈
      (matrixObserved p profile initial a b pre).events := by
  apply matrix_refill_source_event_mem p profile initial a b pre tile
  have active:=matrix_refill_active p profile initial a b pre tile inside
  simp only [canonicalRefillObjectEvents,active,Bool.true_and,↓reduceIte]
  fin_cases role <;>
    simp [matrixRefillCopyEvent,matrixRefillClock,matrixRefillStage]

#print axioms matrix_refill_arrival_event_mem
#print axioms matrix_refill_copy_event_mem
end HopperMatmulParam.Witness
