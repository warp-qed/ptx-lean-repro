import Kernels.AmpereTiledMatmul.ProgramReadAllocationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_output_store_prefix_clock (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (count : Nat) (bound : count≤4) :
    (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).status=.running ∧
    (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).instruction=
      92+15*(p.k.toNat/16)+count := by
  obtain ⟨s,last,runStart,pc,status,first,second,accumulators,_⟩:=
    consistent_active_output_addresses p profile initial a b pre e consistent complete w constraints thread active
  obtain ⟨_,running,_,_,_,_⟩:=actual_output_store_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (91+15*(p.k.toNat/16)) (complete thread) s last
    runStart pc status first second accumulators count bound
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) consistent.1.instructions (91+15*(p.k.toNat/16)+count) running
  refine ⟨running,?_⟩
  change (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).instruction=
    91+15*(p.k.toNat/16)+count+1 at clock
  convert clock using 1 <;> omega

/-- The real source ret follows all four stores in the same observed graph.
No synthetic scheduling point is substituted for the thread's exit. -/
theorem consistent_active_ret_event (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∃ id,(w.graph e).event? id=some
      ⟨.program ⟨(geometry p).threadId thread,96+15*(p.k.toNat/16),0,0⟩,.threadExit⟩ := by
  obtain ⟨_,_,final,_,_⟩:=consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have clock:=(consistent_output_store_prefix_clock p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)).2
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at clock
  have normalized : (runState p profile thread (e.execution.oracle thread) (95+15*(p.k.toNat/16))).instruction=
      96+15*(p.k.toNat/16):=by omega
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId thread,96+15*(p.k.toNat/16),0,0⟩,.threadExit⟩
  have member : event∈e.execution.threadEvents thread:=by
    change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events
    rw [final]
    change event∈(runState p profile thread (e.execution.oracle thread) (95+15*(p.k.toNat/16))).events++[_]
    apply List.mem_append_right
    simp only [List.mem_singleton]
    change event=⟨.program ⟨(geometry p).threadId thread,
      (runState p profile thread (e.execution.oracle thread) (95+15*(p.k.toNat/16))).instruction,0,0⟩,.threadExit⟩
    rw [normalized]
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,member⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  exact ⟨id,here⟩

#print axioms consistent_output_store_prefix_clock
#print axioms consistent_active_ret_event
end AmpereTiledMatmul.Verification
