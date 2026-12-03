import Kernels.AmpereTiledMatmul.BootstrapStores
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def exitedState (s : MachineState) (cta : Fin 2) (lane : Fin 32) : MachineState :=
  {s.advance with status:=.exited,events:=s.events++
    [⟨.program ⟨(geometry params).threadId (thread cta lane),s.instruction,0,0⟩,.threadExit⟩]}

noncomputable def closedState (cta : Fin 2) (lane : Fin 32) : MachineState :=
  exitedState (storePrefix cta lane 4) cta lane

theorem actual_exit_eval (profile : MachineProfile) (O : Oracle) (s : MachineState)
    (cta : Fin 2) (lane : Fin 32) :
    s.evalOpcode (geometry params) (thread cta lane) profile (memory params) O (.scalar .exit)=
      .ok (exitedState s cta lane) := rfl

theorem actual_exit_after_stores (profile : MachineProfile) (cta : Fin 2) (lane : Fin 32)
    (O : Oracle) (index : Nat)
    (hstart : runState params profile (thread cta lane) O index=beforeStores cta lane) :
    runState params profile (thread cta lane) O (index+5)=closedState cta lane := by
  have stores:=actual_store_prefix profile cta lane O index hstart 4 (by decide)
  have f:=store_prefix_frame cta lane 4 (by decide)
  have h:=before_stores_control cta lane
  have pc : (storePrefix cta lane 4).pc=108 :=
    f.1.trans (congrArg (fun n : Nat=>n+4) h.1)
  exact MachineState.run_step_of_eval program (geometry params) (thread cta lane) profile
    (memory params) O (index+4) (storePrefix cta lane 4) (closedState cta lane) (.scalar .exit)
    stores (f.2.1.trans h.2.1) (by rw [pc];rfl)
    (actual_exit_eval profile O (storePrefix cta lane 4) cta lane)

theorem actual_closed_zero (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 0 lane) (oracle 0 tail) 96=closedState 0 lane :=
  actual_exit_after_stores profile 0 lane (oracle 0 tail) 91
    (actual_before_stores_zero profile lane tail)

theorem actual_closed_one (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (mmaOracle lane tail) 111=closedState 1 lane :=
  actual_exit_after_stores profile 1 lane (mmaOracle lane tail) 106
    (actual_before_stores_one profile lane tail)

theorem closed_exited (cta : Fin 2) (lane : Fin 32) :
    (closedState cta lane).status=.exited := rfl

theorem thread_roundtrip (t : ThreadCoord (geometry params)) :
    thread t.block.x t.localThread.x=t := by
  rcases t with ⟨⟨bx,byCoord,bz⟩,⟨tx,ty,tz⟩⟩
  have hby : byCoord=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  have hbz : bz=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  have hty : ty=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  have htz : tz=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  subst byCoord;subst bz;subst ty;subst tz
  rfl

theorem all_threads (t : ThreadCoord (geometry params)) :
    ∃ cta : Fin 2,∃ lane : Fin 32,t=thread cta lane :=
  ⟨t.block.x,t.localThread.x,(thread_roundtrip t).symm⟩

def remainingOracle : Oracle := fun _=>.scalar (.bits 32 0)

noncomputable def execution (profile : MachineProfile) :
    ExecutionCandidate (kernel params profile initial) :=
  ⟨fun t=>if t.block.x.val=0 then oracle t.block.x remainingOracle
    else mmaOracle t.localThread.x remainingOracle,
   fun t=>if t.block.x.val=0 then 96 else 111⟩

theorem execution_final (profile : MachineProfile) (cta : Fin 2) (lane : Fin 32) :
    (execution profile).finalState (thread cta lane)=closedState cta lane := by
  fin_cases cta
  · change runState params profile (thread 0 lane) (oracle 0 remainingOracle) 96=_
    exact actual_closed_zero profile lane remainingOracle
  · change runState params profile (thread 1 lane) (mmaOracle lane remainingOracle) 111=_
    exact actual_closed_one profile lane remainingOracle

/-- Actual finite execution of the original reconstructed source, without
assuming exit or consistency. This is not a Consistent∧Complete witness. -/
theorem execution_complete (profile : MachineProfile) : (execution profile).Complete := by
  intro t
  obtain ⟨cta,lane,rfl⟩:=all_threads t
  rw [execution_final]
  exact closed_exited cta lane

#print axioms actual_exit_eval
#print axioms actual_exit_after_stores
#print axioms actual_closed_zero
#print axioms actual_closed_one
#print axioms closed_exited
#print axioms thread_roundtrip
#print axioms all_threads
#print axioms execution_final
#print axioms execution_complete
end AmpereTiledMatmul.ParameterDependencyForward
