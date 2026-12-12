import Kernels.AmpereTiledMatmul.NativeWitnessProgramRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessBarrierRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Cross-thread synchronization is checked using the actual matched barrier
generation. It is not inferred from event-list order or a sequential scheduler. -/
theorem actual_barrier_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).barrierSW
      (sourceBarrierMatching (observed p profile initial a b pre larger domain bytes)) first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co sc
  obtain ⟨firstEvent,secondEvent,firstPoint,secondPoint,firstUse,secondUse,
    firstHere,secondHere,firstOrigin,secondOrigin,firstKind,secondKind,_,_,sameGeneration⟩:=ordered
  change g.event? first=some firstEvent at firstHere
  change g.event? second=some secondEvent at secondHere
  have arrived : g.barrierArrival? first=some (firstPoint,firstUse):=by
    simp only [ExecutionGraph.barrierArrival?,firstHere,Option.bind_some,
      Event.barrierArrival?,firstOrigin,firstKind]
  have returned : g.barrierReturn? second=some (secondPoint,secondUse):=by
    simp only [ExecutionGraph.barrierReturn?,secondHere,Option.bind_some,
      Event.barrierReturn?,secondOrigin,secondKind]
  have oldArrived : ((Witness.observed p profile initial a b pre).toGraph rf co sc).barrierArrival? first=some (firstPoint,firstUse):=by
    rw [←barrier_arrival_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc]
    exact arrived
  have oldReturned : ((Witness.observed p profile initial a b pre).toGraph rf co sc).barrierReturn? second=some (secondPoint,secondUse):=by
    rw [←barrier_return_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc]
    exact returned
  obtain ⟨firstThread,_,firstSlice,firstSide,firstEq,_⟩:=
    graph_barrier_source false p profile initial a b pre rf co sc first firstPoint firstUse oldArrived
  obtain ⟨secondThread,_,secondSlice,secondSide,secondEq,_⟩:=
    graph_barrier_source true p profile initial a b pre rf co sc second secondPoint secondUse oldReturned
  have firstGeneration:=source_barrier_generation e false rf co sc first firstPoint firstUse
    firstSlice.val firstSide arrived (by rw [firstEq];rfl)
  have secondGeneration:=source_barrier_generation e true rf co sc second secondPoint secondUse
    secondSlice.val secondSide returned (by rw [secondEq];rfl)
  have numeric : 2*firstSlice.val+(if firstSide then 1 else 0)=
      2*secondSlice.val+(if secondSide then 1 else 0):=
    firstGeneration.symm.trans (sameGeneration.trans secondGeneration)
  obtain ⟨sliceEq,sideEq⟩:=ld_index_injective firstSlice.val secondSlice.val firstSide secondSide numeric
  have rankLess : 16*(firstPoint.instruction+1)+firstPoint.phase<
      16*(secondPoint.instruction+1)+secondPoint.phase:=by
    rw [firstEq,secondEq]
    simp only [sourceBarrierPoint,barrierSlot,Bool.false_eq_true,ite_false,ite_true,sliceEq,sideEq]
    omega
  have firstProgram:=barrier_program_point g false first firstPoint firstUse arrived
  have secondProgram:=barrier_program_point g true second secondPoint secondUse returned
  rw [witness_key_program p e rf co sc first firstPoint firstProgram,
    witness_key_program p e rf co sc second secondPoint secondProgram]
  exact key_block_strict e.events.length first second _ _
    (program_event_id_bound g first firstPoint firstProgram) rankLess

#print axioms actual_barrier_key_forward
end AmpereTiledMatmul.NativeWitness
