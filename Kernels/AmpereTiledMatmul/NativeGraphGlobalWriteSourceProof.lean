import Kernels.AmpereTiledMatmul.NativeOutputSourceFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inactive_no_global_writes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    NoGlobalWrites p (e.execution.finalState thread) := by
  have control:=parameter_control p larger extension profile thread (e.execution.oracle thread)
  have runDispatch:=actual_dispatch p larger extension profile thread (e.execution.oracle thread)
  have run21:=inactive_actual_exit p larger extension profile thread (e.execution.oracle thread)
    p.m p.n _ control.2 inactive runDispatch
  have exited : (runNative p profile thread larger (e.execution.oracle thread) 21).status=.exited:=by rw [run21];rfl
  change NoGlobalWrites p (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread))
  rw [exited_states_equal p larger profile thread (e.execution.oracle thread) (e.execution.steps thread) 21
    (complete thread) exited,run21]
  apply exit_result_no_global_writes
  exact no_global_writes_of_events_eq p _ _ (parameter_no_global_writes p profile initial larger extension e thread)
    (dispatch_frame p thread p.m p.n _).2.2.1

/-- Every actual global write in the enlarged graph is one of the four
original output stores of a real active source thread. The actual accumulator
is left unspecified; all enlarged Observer events remain present. -/
theorem graph_global_write_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (entry : MachineState) (last : Fin 4 → ℝ) (j : Fin 4),
      let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))=entry ∧
      (w.graph e).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,entry.instruction+j.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,
            none,some (Witness.outputAccess p c last j)⟩⟩ ∧
      access=Witness.outputAccess p c last j ∧
      e.execution.finalState thread=exitResult p thread (Witness.stores p c last entry 4) := by
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,selected⟩ | ⟨site,inside,observer,_⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    cases active : tileInactive p thread p.m p.n with
    | true=>exact False.elim (inactive_no_global_writes p profile initial larger extension e complete thread active
        event operation access inThread selected written global)
    | false=>
      let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      obtain ⟨entry,last,j,runEntry,same,sameAccess,final⟩:=active_global_store_case p c profile larger extension
        e complete w constraints event operation access inThread selected written global
      exact ⟨thread,active,entry,last,j,runEntry,by rw [←same];exact here,sameAccess,final⟩
  · rw [observer] at written;cases written

#print axioms inactive_no_global_writes
#print axioms graph_global_write_source
end AmpereTiledMatmul.NativeFrame
