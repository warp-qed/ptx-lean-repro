import Kernels.HopperMatmulParam.WitnessTileClockProof
import Kernels.HopperMatmulParam.WitnessPhaseSlotProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_event_id_list_lookup
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte)
    (member : event ∈ (matrixObserved p profile initial a b pre).events) :
    (matrixObserved p profile initial a b pre).events[
      matrixEventId p profile initial a b pre event]? = some event := by
  classical
  have found := List.mem_iff_getElem?.mp member
  simp only [matrixEventId,dif_pos found]
  exact Classical.choose_spec found

theorem matrix_event_ids_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (first last : Event SymbolicByte)
    (firstHere : first ∈ (matrixObserved p profile initial a b pre).events)
    (lastHere : last ∈ (matrixObserved p profile initial a b pre).events)
    (same : matrixEventId p profile initial a b pre first =
      matrixEventId p profile initial a b pre last) : first = last := by
  have firstLookup := matrix_event_id_list_lookup p profile initial a b pre first firstHere
  have lastLookup := matrix_event_id_list_lookup p profile initial a b pre last lastHere
  rw [same] at firstLookup
  exact Option.some.inj (firstLookup.symm.trans lastLookup)

theorem matrix_arrival_ids_injective
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    Function.Injective (matrixTileArrivalId p profile initial a b pre) := by
  intro first last same
  have events := matrix_event_ids_equal p profile initial a b pre _ _
    (matrix_tile_arrival_event_mem p profile initial a b pre first)
    (matrix_tile_arrival_event_mem p profile initial a b pre last) same
  have origins := congrArg Event.origin events
  rw [matrix_tile_arrival_origin,matrix_tile_arrival_origin] at origins
  have clocks := congrArg ProgramPoint.instruction (EventOrigin.program.inj origins)
  exact (matrix_tile_arrival_clock_strictMono p profile initial a b pre).injective clocks

theorem matrix_copy_ids_injective
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (role : Fin 2) :
    Function.Injective (fun tile => matrixTileCopyId p profile initial a b pre tile role) := by
  intro first last same
  have events := matrix_event_ids_equal p profile initial a b pre _ _
    (matrix_tile_copy_event_mem p profile initial a b pre first role)
    (matrix_tile_copy_event_mem p profile initial a b pre last role) same
  have origins := congrArg Event.origin events
  rw [matrix_tile_copy_origin,matrix_tile_copy_origin] at origins
  have clocks := (EventOrigin.asynchronous.inj origins).2.1
  exact (matrix_tile_copy_clock_strictMono p profile initial a b pre role).injective clocks

/-- Equal selected wait IDs identify both the actual issuing thread and the
actual source tile. Parity equality alone supplies neither identification. -/
theorem matrix_wait_ids_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (firstThread lastThread : ThreadCoord (geometry p))
    (first last : Fin p.slices.toNat)
    (same : matrixWaitId p profile initial a b pre firstThread first =
      matrixWaitId p profile initial a b pre lastThread last) :
    firstThread = lastThread ∧ first = last := by
  have events := matrix_event_ids_equal p profile initial a b pre _ _
    (matrix_wait_event_mem p profile initial a b pre firstThread first)
    (matrix_wait_event_mem p profile initial a b pre lastThread last) same
  have origins := congrArg Event.origin events
  change EventOrigin.program _ = .program _ at origins
  have points := EventOrigin.program.inj origins
  have owners := congrArg ProgramPoint.thread points
  have clocks := congrArg ProgramPoint.instruction points
  have threadEq : firstThread = lastThread := (geometry p).threadId_injective owners
  refine ⟨threadEq,?_⟩
  change (matrixObjectIteration p profile initial a b pre firstThread first).clock =
    (matrixObjectIteration p profile initial a b pre lastThread last).clock at clocks
  rw [threadEq] at clocks
  exact (matrix_object_clock_strictMono p profile initial a b pre lastThread).injective clocks

#print axioms matrix_arrival_ids_injective
#print axioms matrix_copy_ids_injective
#print axioms matrix_wait_ids_equal
end HopperMatmulParam.Witness
