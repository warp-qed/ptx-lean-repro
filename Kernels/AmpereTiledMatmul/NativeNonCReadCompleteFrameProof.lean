import Kernels.AmpereTiledMatmul.NativeReadLayoutLoopFrameProof
import Kernels.AmpereTiledMatmul.NativeOutputSourceFrameProof
import Kernels.AmpereTiledMatmul.ProgramReadAllocationProof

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

theorem parameter_reads_outside_C (thread : ThreadCoord (geometry p)) :
    ReadsOutsideC p (runNative p profile thread larger (e.execution.oracle thread) 6) := by
  rw [actual_parameter_prefix p larger extension profile thread (e.execution.oracle thread) 6 (by decide)]
  exact parameter_prefix_reads_outside_C p thread (parameterArguments p) 6 (by decide)

/-- An original-layout read invariant follows from the actual completed
source evaluation. Only completion is transported to the auxiliary source
candidate; its Consistent predicate is neither assumed nor inferred. -/
theorem active_loop_reads_outside_C (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runNative p profile thread larger (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  let original:=originalObserved p profile initial a b pre larger e
  have oldComplete:=originalObserved_complete p profile initial a b pre larger extension e complete w constraints
  have reads:=NativeReadLayout.active_loop_reads_outside_C p profile initial a b pre original oldComplete thread active
  change ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))) at reads
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (75+15*(p.k.toNat/16))] at reads
  exact reads

theorem active_output_entry_reads_outside_C (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨s,runStart,pc,status,regs,_⟩:=actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,_⟩:=actual_active_history p larger extension profile
    thread (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
    (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
  have records:=active_loop_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  exact reads_outside_C_of_events_eq p _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem active_store_entry_reads_outside_C (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,_⟩:=actual_active_output_entry p profile larger extension
    initial a b pre e complete thread active
  have records:=active_output_entry_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread active
  rw [runOutput] at records
  have oldOutput:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*(p.k.toNat/16))).trans runOutput
  have run:=AmpereTiledMatmul.actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs oldOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [←completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)),run]
  exact reads_outside_C_of_events_eq p _ _ records
    (output_address_frame p thread p.n p.c output 14 (by decide)).2.2.2.2

theorem active_complete_reads_outside_C (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) : ReadsOutsideC p (e.execution.finalState thread) := by
  let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨entry,last,none,runs,final⟩:=actual_output_source_trace p c profile larger extension e complete w constraints
  have records:=active_store_entry_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread active
  have runEntry : runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))=entry:=by
    simpa only [Nat.add_zero,Witness.stores] using runs 0 (by decide)
  rw [runEntry] at records
  intro event operation access physical value member memory reading actual
  rw [final] at member
  change event∈(Witness.stores p c last entry 4).events++[_] at member
  rcases List.mem_append.mp member with stores | exit
  · rcases stored_event_cases p c last entry 4 (by decide) event stores with old | ⟨j,_,same⟩
    · exact records event operation access physical value old memory reading actual
    · subst event;cases memory;cases reading
  · simp only [List.mem_singleton] at exit
    subst event;cases memory

theorem inactive_reads_outside_C (thread : ThreadCoord (geometry p))
    (inactive : tileInactive p thread p.m p.n=true) : ReadsOutsideC p (e.execution.finalState thread) := by
  have control:=parameter_control p larger extension profile thread (e.execution.oracle thread)
  have dispatch:=actual_dispatch p larger extension profile thread (e.execution.oracle thread)
  have run21:=inactive_actual_exit p larger extension profile thread (e.execution.oracle thread)
    p.m p.n _ control.2 inactive dispatch
  have exited : (runNative p profile thread larger (e.execution.oracle thread) 21).status=.exited:=by rw [run21];rfl
  change ReadsOutsideC p (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread))
  rw [exited_states_equal p larger profile thread (e.execution.oracle thread) (e.execution.steps thread) 21
    (complete thread) exited,run21]
  apply exit_result_reads_outside_C
  exact reads_outside_C_of_events_eq p _ _
    (parameter_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread)
    (dispatch_frame p thread p.m p.n _).2.2.1

theorem complete_reads_outside_C (thread : ThreadCoord (geometry p)) : ReadsOutsideC p (e.execution.finalState thread) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>exact active_complete_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread active
  | true=>exact inactive_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread active

/-- An actual physical read of C can only be a real final Observer. The
actual enlarged observation domain and its virtual representative are kept. -/
theorem C_read_is_observer (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (output : byte.allocation=2) (reading : (w.graph e).toByteGraph.reads id byte value) :
    ∃ site∈e.domain.sites,(w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      byte=site.physical := by
  obtain ⟨operation,found,access,selected,physical⟩:=reading
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,memory⟩ | ⟨site,inside,observer,here⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    have oldPhysical:=(program_access_physical_iff p profile initial a b pre larger extension e complete w constraints
      event operation access member memory (Or.inl selected) byte value).mpr physical
    have outside:=complete_reads_outside_C p profile initial a b pre larger extension e complete w constraints thread
    exact False.elim (outside event operation access byte value inThread memory selected oldPhysical output)
  · rw [observer] at selected
    cases selected
    have unique:=observer_access_physical_unique larger.layout site (e.observed site.physical) byte value
      (e.domain.resolved site inside) physical
    exact ⟨site,inside,here,unique.1⟩

end
#print axioms complete_reads_outside_C
#print axioms C_read_is_observer
end AmpereTiledMatmul.NativeFrame
