import Kernels.AmpereTiledMatmul.BarrierHistoryProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem arrival_records_exit (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    arrivalRecords (exitResult p thread s).events=arrivalRecords s.events := by
  simp [arrivalRecords,exitResult,MachineState.advance,List.filterMap_append,
    List.filterMap_cons,Event.barrierArrival?]

theorem arrival_records_global_store (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    arrivalRecords ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance).events=
        arrivalRecords s.events := by
  simp [arrivalRecords,MachineState.emitMemory,MachineState.advance,List.filterMap_append,
    List.filterMap_cons,Event.barrierArrival?]

theorem consistent_inactive_complete_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events=[] := by
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have exit21 : runState p profile thread (e.execution.oracle thread) 21=
      exitResult p thread (afterTileGuard p thread p.m p.n
        (runState p profile thread (e.execution.oracle thread) 6)):=by
    rcases paths with exited | entered
    · exact exited.2
    · rw [inactive] at entered
      cases entered.1
  have status21 : (runState p profile thread (e.execution.oracle thread) 21).status=.exited:=by
    rw [exit21]
    rfl
  rw [exited_run_states_equal p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) 21 (complete thread) status21,exit21,arrival_records_exit,
    (dispatch_frame p thread p.m p.n _).2.2.1]
  exact complete_parameter_arrival_records p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)

theorem consistent_active_output_entry_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨next,last,runNext,pc,status,regs,_,_⟩:=
    consistent_active_full_k_history p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_full_loop_arrival_records p profile initial a b pre e consistent complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regs runNext pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change arrivalRecords (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k).events=_
  rw [(loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1]
  exact records

theorem consistent_active_store_entry_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,_,_⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_output_entry_arrival_records p profile initial a b pre e consistent complete w constraints thread active
  rw [runEntry] at records
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [run,(output_address_frame p thread p.n p.c entry 14 (by decide)).2.2.2.2]
  exact records

theorem consistent_active_store_prefix_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → arrivalRecords
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).events=
        loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact consistent_active_store_entry_arrival_records p profile initial a b pre e consistent complete w constraints thread active
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨access,nextEq,_⟩:=
      consistent_actual_output_allocations p profile initial a b pre e consistent complete w constraints thread active i
    have step : arrivalRecords
        (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+(count+1))).events=
        arrivalRecords (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).events:=by
      change arrivalRecords
        (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1)).events=
        arrivalRecords (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val)).events
      rw [nextEq]
      exact arrival_records_global_store p thread _ access
    exact step.trans old

theorem consistent_active_complete_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨_,_,final,_,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_store_prefix_arrival_records p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final,arrival_records_exit]
  exact stores

/-- Completeness of the arrival inventory for the whole actual thread trace.
No additional barrier arrivals can hide outside the verified K slices. -/
theorem consistent_complete_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    arrivalRecords (e.execution.threadEvents thread)=
      if tileInactive p thread p.m p.n then [] else loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  change arrivalRecords
    (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events=_
  cases active : tileInactive p thread p.m p.n with
  | false=>
    simpa [active] using
      consistent_active_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread active
  | true=>
    simpa [active] using
      consistent_inactive_complete_arrival_records p profile initial a b pre e consistent complete thread active

theorem consistent_active_arrival_count (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    (arrivalRecords (e.execution.threadEvents thread)).length=2*(p.k.toNat/16) := by
  rw [consistent_complete_arrival_records p profile initial a b pre e consistent complete w constraints thread]
  simp only [active,Bool.false_eq_true,reduceIte,loop_arrival_records_length]

#print axioms consistent_inactive_complete_arrival_records
#print axioms consistent_active_complete_arrival_records
#print axioms consistent_complete_arrival_records
#print axioms consistent_active_arrival_count
end AmpereTiledMatmul.Verification
