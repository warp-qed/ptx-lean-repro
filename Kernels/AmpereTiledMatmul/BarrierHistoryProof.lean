import Kernels.AmpereTiledMatmul.BarrierRecordProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Expected actual program points, not a choice of synchronization generations. -/
def loopArrivalRecords (p : Params) (thread : ThreadCoord (geometry p)) (index : Nat) :
    Nat → List (ProgramPoint × BarrierUse)
  | 0=>[]
  | count+1=>loopArrivalRecords p thread index count++
      [(⟨(geometry p).threadId thread,index+15*count+7,0,0⟩,⟨0,none,true⟩),
       (⟨(geometry p).threadId thread,index+15*count+11,0,0⟩,⟨0,none,true⟩)]

theorem loop_arrival_records_length (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) : (loopArrivalRecords p thread index count).length=2*count := by
  induction count with
  | zero=>rfl
  | succ count ih=>simp [loopArrivalRecords,ih] <;> omega

theorem parameter_result_arrival_records (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) :
    arrivalRecords (parameterResult p thread s slot value encoded size).events=arrivalRecords s.events := by
  simp [arrivalRecords,parameterResult,MachineState.emitMemory,MachineState.advance,
    MachineState.write,List.filterMap_append,Event.barrierArrival?]

theorem parameter_prefix_arrival_records (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → arrivalRecords (parameterPrefix p thread answers count).events=[] := by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have active : count<6:=by omega
    simp only [parameterPrefix,active,reduceDIte,parameter_result_arrival_records]
    exact ih (by omega)

theorem complete_parameter_arrival_records (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    arrivalRecords (runState p profile thread O 6).events=[] := by
  obtain ⟨answers,_,normalForm⟩:=complete_parameter_normal_form p profile thread O steps complete
  rw [normalForm 6 (by decide)]
  exact parameter_prefix_arrival_records p thread answers 6 (by decide)

theorem consistent_active_entry_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) 75).events=[] := by
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have entry : runState p profile thread (e.execution.oracle thread) 75=
      sharedInitPrefix p thread p.m p.n p.k p.a p.b
        (runState p profile thread (e.execution.oracle thread) 6) 29:=by
    rcases paths with exited | entered
    · rw [active] at exited
      cases exited.1
    · exact entered.2
  rw [entry]
  let s6:=runState p profile thread (e.execution.oracle thread) 6
  rw [(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2,
    (copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2,
    (tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2]
  exact complete_parameter_arrival_records p profile thread (e.execution.oracle thread) (e.execution.steps thread) (complete thread)

/-- Lift actual per-iteration barrier records over the actual accumulator
history; the existing admitted-run clock theorem identifies program points. -/
theorem actual_history_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      arrivalRecords (runState p profile thread (e.execution.oracle thread) (index+15*count)).events=
        arrivalRecords s.events++loopArrivalRecords p thread index count := by
  intro count
  induction count with
  | zero=>
    intro _
    simp only [Nat.mul_zero,Nat.add_zero,hstart,loopArrivalRecords,List.append_nil]
  | succ count ih=>
    intro active
    have earlierActive : ∀ earlier,earlier<count →
        loopInactive (counterAt counter earlier) inputs.k=false:=by
      intro earlier bound
      exact active earlier (by omega)
    have old:=ih earlierActive
    obtain ⟨previous,previousAccumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
      actual_active_history p profile initial e admitted complete w constraints thread index
        inputs a b counter accumulator s hstart hpc hs regs count earlierActive
    have step:=actual_iteration_arrival_records p profile initial e complete thread
      (index+15*count) inputs (pointerAt a count) (pointerAt b count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious (active count (by omega))
    have previousClock : previous.instruction=index+15*count+1:=by
      have stillRunning : (runState p profile thread (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious]
        exact statusPrevious
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
        (e.execution.oracle thread) admitted.instructions (index+15*count) stillRunning
      change (runState p profile thread (e.execution.oracle thread) (index+15*count)).instruction=
        index+15*count+1 at clock
      rw [runPrevious] at clock
      exact clock
    have time : index+15*count+15=index+15*(count+1):=by omega
    rw [time,previousClock] at step
    simp only [Nat.add_assoc] at step
    rw [runPrevious] at old
    rw [step,old]
    simp only [loopArrivalRecords,List.append_assoc,Nat.add_assoc]

theorem consistent_active_full_loop_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨s,runStart,pc,status,regs⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  have startRecords : arrivalRecords s.events=[]:=by
    rw [←runStart]
    exact consistent_active_entry_arrival_records p profile initial a b pre e consistent complete thread active
  have history:=actual_history_arrival_records p profile initial e consistent.1 complete w constraints thread 75
    (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier before;exact loop_active_before_tiles p.k earlier before)
  simpa only [startRecords,List.nil_append] using history

#print axioms loop_arrival_records_length
#print axioms complete_parameter_arrival_records
#print axioms actual_history_arrival_records
#print axioms consistent_active_full_loop_arrival_records
end AmpereTiledMatmul.Verification
