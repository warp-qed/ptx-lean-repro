import Kernels.HopperMatmul.RefillPointerDataProof
import Kernels.HopperMatmul.RefillMapValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem original_refill_slice_bound
    (p : Params) (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (counter tripCount : BitVec 32) (producer : Bool)
    (tripOriginal : tripCount=p.slices) (before : counter.toNat<tripCount.toNat)
    (active : (refillFlag counter tripCount && producer)=true) : counter.toNat+2<p.slices.toNat := by
  have range : tripCount.toNat≤2^27:=by rw [tripOriginal];exact pre_slice_bound p initial a b pre
  have enabled : refillFlag counter tripCount=true:=by
    cases flag : refillFlag counter tripCount <;> cases producing : producer <;> simp_all
  have more:=(refill_continues_nat counter tripCount range before).mp enabled
  simpa only [tripOriginal] using more

theorem IterationSnapshot.refill_events_in_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p profile thread (e.execution.oracle thread) index counter tripCount producer entry) :
    snapshot.refilled.events⊆e.execution.threadEvents thread := by
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) (e.execution.steps thread)
    (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer) (complete thread)
    (by
      change (runState p profile thread (e.execution.oracle thread)
        (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer)).status=.running
      rw [snapshot.refillRun]
      exact snapshot.refillRunning)
  intro event member
  have earlierEvent : event∈(runState p profile thread (e.execution.oracle thread)
      (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer)).events:=by
    rw [snapshot.refillRun]
    exact member
  exact MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) admission.instructions _ (e.execution.steps thread) (by omega) event earlierEvent

/-- Actual enabled refill calls copy slice counter+2 into the actual source
stage buffers. The original inputs, real descriptor queries and same graph
are retained. Consumer RF/visibility and copy completion phase remain separate. -/
theorem IterationSnapshot.refill_matrix_writes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p profile thread (e.execution.oracle thread) index counter tripCount producer entry)
    (registers : ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role))))
    (tripOriginal : tripCount=p.slices) (before : counter.toNat<tripCount.toNat)
    (active : (refillFlag counter tripCount && producer)=true) :
    ∃ first second,
      first=expectResult p thread (stageIndex counter)
        (refillDispatch counter tripCount producer snapshot.computed.final) ∧
      TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
      TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
      ATileWrites p thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        a second.events ∧
      BTileWrites p thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        b snapshot.refilled.events := by
  rcases snapshot.refillData with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · have maps:=snapshot.refill_source_maps_of_enabled_laws p profile initial a b pre e admission complete w laws
      thread index counter tripCount producer entry registers first second firstEq da db
    have bound:=original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active
    have range : tripCount.toNat≤2^27:=by rw [tripOriginal];exact pre_slice_bound p initial a b pre
    have signed : (refillX counter).toInt=16*((counter.toNat+2:Int)):=by
      rw [refill_x_word counter tripCount range before]
      exact signed_tile_coordinate p initial a b pre (counter.toNat+2) bound
    have firstX : first.registers 10=some (.bits 32 (refillX counter)):=by
      rw [firstEq]
      exact active_refill_x_register counter tripCount producer snapshot.computed.final active
    have secondX : second.registers 10=some (.bits 32 (refillX counter)):=
      (congrFun da.registers 10).trans firstX
    have firstPointer (role : Fin 2) :
        first.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=by
      rw [firstEq]
      exact (refill_dispatch_pointer_register counter tripCount producer snapshot.computed.final role).trans
        (snapshot.computed.tma_pointer_register role)
    have secondPointer (role : Fin 2) :
        second.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=
      (congrFun da.registers (11+role.val)).trans (firstPointer role)
    have refilledInThread:=snapshot.refill_events_in_thread p profile initial e admission complete thread
      index counter tripCount producer entry
    have secondInThread : second.events⊆e.execution.threadEvents thread:=
      fun _ member=>refilledInThread (db.events_subset member)
    have coordsA:=refill_tma_coordinates p thread first 0 (refillX counter) firstX
    have coordsB:=refill_tma_coordinates p thread second 1 (refillX counter) secondX
    have aValues : ATileWrites p thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) bound a second.events:=by
      obtain ⟨destination,destinationRead,values⟩:=da.a_element_values_of_enabled_laws p profile initial a b pre
        e admission complete w laws thread first second (refillTmaSpec 0) (counter.toNat+2) bound
        (refillX counter) maps.1 coordsA.1 coordsA.2 signed secondInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread first counter 0 (firstPointer 0)))
      subst destination
      exact values
    have bValues : BTileWrites p thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) bound b snapshot.refilled.events:=by
      obtain ⟨destination,destinationRead,values⟩:=db.b_element_values_of_enabled_laws p profile initial a b pre
        e admission complete w laws thread second snapshot.refilled (refillTmaSpec 1) (counter.toNat+2) bound
        (refillX counter) maps.2 coordsB.1 coordsB.2 signed refilledInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread second counter 1 (secondPointer 1)))
      subst destination
      exact values
    exact ⟨first,second,firstEq,da,db,aValues,bValues⟩
  · rw [disabled] at active
    cases active

#print axioms original_refill_slice_bound
#print axioms IterationSnapshot.refill_events_in_thread
#print axioms IterationSnapshot.refill_matrix_writes_of_enabled_laws
end HopperMatmul
