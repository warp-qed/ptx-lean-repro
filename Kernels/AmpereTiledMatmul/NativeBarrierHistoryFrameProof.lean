import Kernels.AmpereTiledMatmul.NativeGlobalWriteLoopFrameProof
import Kernels.AmpereTiledMatmul.BarrierHistoryProof
import Kernels.AmpereTiledMatmul.SourceProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Actual two arrivals per source iteration, with no chosen generation
labels or original Consistent premise. -/
theorem iteration_arrival_records
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (sourceA sourceB : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (index+15)).events=
      arrivalRecords s.events++
        [(⟨(geometry p).threadId thread,s.instruction+6,0,0⟩,⟨0,none,true⟩),
         (⟨(geometry p).threadId thread,s.instruction+10,0,0⟩,⟨0,none,true⟩)] := by
  let original:=originalObserved p profile initial a b pre larger e
  have oldComplete:=originalObserved_complete p profile initial a b pre larger extension e complete w constraints
  have oldStart:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread index).trans hstart
  have records:=Verification.actual_iteration_arrival_records p profile initial original oldComplete thread index
    inputs sourceA sourceB counter accumulator s oldStart hpc hs regs active
  change arrivalRecords (runState p profile thread (e.execution.oracle thread) (index+15)).events=_ at records
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (index+15)] at records
  exact records

theorem history_arrival_records
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (sourceA sourceB : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).events=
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
      actual_active_history p larger extension profile thread (e.execution.oracle thread) (e.execution.steps thread) index (complete thread)
        inputs sourceA sourceB counter accumulator s hstart hpc hs regs count earlierActive
    have step:=iteration_arrival_records p profile initial a b pre larger extension e complete w constraints thread
      (index+15*count) inputs (pointerAt sourceA count) (pointerAt sourceB count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious (active count (by omega))
    have previousClock : previous.instruction=index+15*count+1:=by
      have stillRunning : (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).status=.running:=by
        rw [runPrevious]
        exact statusPrevious
      have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile larger
        (e.execution.oracle thread) program_admitted (index+15*count) stillRunning
      change (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)).instruction=
        index+15*count+1 at clock
      rw [runPrevious] at clock
      exact clock
    have time : index+15*count+15=index+15*(count+1):=by omega
    rw [time,previousClock] at step
    simp only [Nat.add_assoc] at step
    rw [runPrevious] at old
    rw [step,old]
    simp only [loopArrivalRecords,List.append_assoc,Nat.add_assoc]

theorem parameter_arrival_records (thread : ThreadCoord (geometry p)) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) 6).events=[] := by
  rw [actual_parameter_prefix p larger extension profile thread (e.execution.oracle thread) 6 (by decide)]
  exact parameter_prefix_arrival_records p thread (parameterArguments p) 6 (by decide)

theorem active_entry_arrival_records (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) 75).events=[] := by
  rw [actual_active_entry_normal_form p larger extension profile thread (e.execution.oracle thread) active]
  let s6:=runNative p profile thread larger (e.execution.oracle thread) 6
  rw [(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2,
    (copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2,
    (tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2]
  exact parameter_arrival_records p profile initial a b pre larger extension e complete w constraints thread

theorem active_full_loop_arrival_records
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (75+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨s,runStart,pc,status,regs,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  have startRecords : arrivalRecords s.events=[]:=by
    rw [←runStart]
    exact active_entry_arrival_records p profile initial a b pre larger extension e complete w constraints thread active
  have history:=history_arrival_records p profile initial a b pre larger extension e complete w constraints thread 75
    (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier before;exact loop_active_before_tiles p.k earlier before)
  simpa only [startRecords,List.nil_append] using history

end
#print axioms iteration_arrival_records
#print axioms history_arrival_records
#print axioms active_full_loop_arrival_records
end AmpereTiledMatmul.NativeFrame
