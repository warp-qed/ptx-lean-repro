import Kernels.AmpereTiledMatmul.NativeBarrierHistoryFrameProof
import Kernels.AmpereTiledMatmul.NativeOutputSourceFrameProof
import Kernels.AmpereTiledMatmul.BarrierCompleteHistoryProof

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

theorem active_output_entry_arrival_records (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨s,runStart,pc,status,regs,_⟩:=actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,_⟩:=actual_active_history p larger extension profile
    thread (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
    (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
  have records:=active_full_loop_arrival_records p profile initial a b pre larger extension e complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change arrivalRecords (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k).events=_
  rw [(loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1]
  exact records

theorem active_store_entry_arrival_records (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))).events=
      loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,_⟩:=actual_active_output_entry p profile larger extension
    initial a b pre e complete thread active
  have records:=active_output_entry_arrival_records p profile initial a b pre larger extension e complete w constraints thread active
  rw [runOutput] at records
  have oldOutput:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*(p.k.toNat/16))).trans runOutput
  have run:=AmpereTiledMatmul.actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs oldOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [←completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)),run,(output_address_frame p thread p.n p.c output 14 (by decide)).2.2.2.2]
  exact records

omit pre extension complete constraints
/-- Actual stores emit no hidden barrier arrivals, regardless of the real
accumulator payload. -/
theorem stores_arrival_records (c : Witness.ActiveInput p) (last : Fin 4 → ℝ) (entry : MachineState) :
    ∀ count,count≤4 → arrivalRecords (Witness.stores p c last entry count).events=arrivalRecords entry.events := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have below : count<4:=by omega
    simp only [Witness.stores,below,reduceDIte]
    unfold Witness.storeNext
    rw [arrival_records_global_store]
    exact ih (by omega)

include pre extension complete constraints
theorem active_complete_arrival_records (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    arrivalRecords (e.execution.threadEvents thread)=loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨entry,last,none,runs,final⟩:=actual_output_source_trace p c profile larger extension e complete w constraints
  have records:=active_store_entry_arrival_records p profile initial a b pre larger extension e complete w constraints thread active
  have runEntry : runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))=entry:=by
    simpa only [Nat.add_zero,Witness.stores] using runs 0 (by decide)
  rw [runEntry] at records
  change arrivalRecords (e.execution.finalState thread).events=_
  rw [final,arrival_records_exit,stores_arrival_records p c last entry 4 (by decide)]
  exact records

theorem inactive_complete_arrival_records (thread : ThreadCoord (geometry p))
    (inactive : tileInactive p thread p.m p.n=true) : arrivalRecords (e.execution.threadEvents thread)=[] := by
  have control:=parameter_control p larger extension profile thread (e.execution.oracle thread)
  have dispatch:=actual_dispatch p larger extension profile thread (e.execution.oracle thread)
  have run21:=inactive_actual_exit p larger extension profile thread (e.execution.oracle thread)
    p.m p.n _ control.2 inactive dispatch
  have exited : (runNative p profile thread larger (e.execution.oracle thread) 21).status=.exited:=by rw [run21];rfl
  change arrivalRecords (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread)).events=[]
  rw [exited_states_equal p larger profile thread (e.execution.oracle thread) (e.execution.steps thread) 21
    (complete thread) exited,run21,arrival_records_exit,(dispatch_frame p thread p.m p.n _).2.2.1]
  exact parameter_arrival_records p profile initial a b pre larger extension e complete w constraints thread

/-- The complete arrival inventory of every actual enlarged thread,
including inactive exits and K=0. Generation labels are still arbitrary
matching data constrained by the SAME full-CTA protocol. -/
theorem complete_arrival_records (thread : ThreadCoord (geometry p)) :
    arrivalRecords (e.execution.threadEvents thread)=
      if tileInactive p thread p.m p.n then [] else loopArrivalRecords p thread 75 (p.k.toNat/16) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>simpa only [active,Bool.false_eq_true,reduceIte] using
      active_complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread active
  | true=>simpa only [active,reduceIte] using
      inactive_complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread active

theorem active_arrival_count (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    (arrivalRecords (e.execution.threadEvents thread)).length=2*(p.k.toNat/16) := by
  rw [active_complete_arrival_records p profile initial a b pre larger extension e complete w constraints thread active,
    loop_arrival_records_length]

end
#print axioms complete_arrival_records
#print axioms active_arrival_count
end AmpereTiledMatmul.NativeFrame
