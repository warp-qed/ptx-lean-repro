import Common.Proof.Execution.Memory.ScalarMemoryOriginRules
import Common.Proof.Execution.Trace.RunClockRules
import Common.Proof.Execution.Trace.RunEventRules

namespace PTX.Model.ScalarMemoryRegime

/-- Derived real-run invariant:memory is issued after the initial instruction
zero threadStart. This is a proof profile,not a runtime/admission policy. -/
def MemoryOriginsAfterStart (thread : ThreadId) (state : MachineState) : Prop :=
  ∀ event operation,event∈state.events → event.memory?=some operation →
    ∃ point,event.origin=.program point ∧ point.thread=thread ∧ 0<point.instruction

theorem evalOpcode_preserves_memory_after_start (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (positive : 0<s.instruction)
    (before : MemoryOriginsAfterStart (K.geometry.threadId thread) s)
    (h : s.evalOpcode K.geometry thread K.profile K.memory O opcode=.ok next) :
    MemoryOriginsAfterStart (K.geometry.threadId thread) next := by
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next K.geometry thread K.profile O opcode h
    intro event operation he hm
    exact before event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨access,events,_⟩:=load_regime K thread O s next spec supported h
    intro event operation he hm
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact before event operation old hm
    · simp only [List.mem_singleton] at fresh
      subst event
      exact ⟨⟨K.geometry.threadId thread,s.instruction,0,0⟩,rfl,rfl,positive⟩
  | store spec=>
    obtain ⟨access,events,_⟩:=store_regime K thread s next spec supported h
    intro event operation he hm
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact before event operation old hm
    · simp only [List.mem_singleton] at fresh
      subst event
      exact ⟨⟨K.geometry.threadId thread,s.instruction,0,0⟩,rfl,rfl,positive⟩
  | _=>simp [dataProfile] at supported

theorem step_preserves_memory_after_start (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true)
    (clock : s.status=.running → 0<s.instruction)
    (before : MemoryOriginsAfterStart (K.geometry.threadId thread) s) :
    MemoryOriginsAfterStart (K.geometry.threadId thread)
      (s.step K.geometry thread K.profile K.memory O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  cases hs : s.status with
  | running=>
    have positive:=clock hs
    have faulted (fault : MachineFault) : MemoryOriginsAfterStart (K.geometry.threadId thread)
        {s with status:=.fault fault} := before
    have skipped : MemoryOriginsAfterStart (K.geometry.threadId thread) s.advance := before
    simp only [MachineState.step,hs]
    cases guard with
    | none=>
      cases executed : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
      | error fault=>exact faulted fault
      | ok next=>exact evalOpcode_preserves_memory_after_start K thread O s next opcode supported positive before executed
    | some predicate=>
      cases decision : s.predicate predicate with
      | error fault=>simpa only [decision] using faulted fault
      | ok take=>
        cases take with
        | false=>simpa only [decision] using skipped
        | true=>
          simp only [decision]
          cases executed : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
          | error fault=>exact faulted fault
          | ok next=>exact evalOpcode_preserves_memory_after_start K thread O s next opcode supported positive before executed
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_after_start (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true)
    (clock : s.status=.running → 0<s.instruction)
    (before : MemoryOriginsAfterStart (K.geometry.threadId thread) s) :
    MemoryOriginsAfterStart (K.geometry.threadId thread)
      (MachineState.tick K.program K.geometry thread K.profile K.memory O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases fetched : K.program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈K.program:=List.mem_iff_getElem?.mpr ⟨s.pc,fetched⟩
      exact step_preserves_memory_after_start K thread O s instruction
        (List.all_eq_true.mp accepted instruction member) clock before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

theorem run_memory_after_start (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (steps : Nat)
    (admitted : checkFoundationProgram K.program=.ok ())
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true) :
    MemoryOriginsAfterStart (K.geometry.threadId thread)
      (MachineState.run K.program K.geometry thread K.profile K.memory O steps) := by
  induction steps with
  | zero=>
    intro event operation member memory
    change event∈[⟨.program ⟨K.geometry.threadId thread,0,0,0⟩,.threadStart⟩] at member
    rw [List.mem_singleton.mp member] at memory
    cases memory
  | succ steps previous=>
    apply tick_preserves_memory_after_start K thread O _ accepted ?_ previous
    intro running
    have clock:=MachineState.run_instruction_of_running K.program K.geometry thread K.profile K.memory O admitted steps running
    rw [clock]
    omega

/-- A newly exited scalar-profile instruction actually advances the dynamic
clock. False guards and fault paths cannot manufacture a completed exit. -/
theorem step_clock_of_new_exit (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (running : s.status=.running)
    (exited : (s.step K.geometry thread K.profile K.memory O instruction).status=.exited) :
    (s.step K.geometry thread K.profile K.memory O instruction).instruction=s.instruction+1 := by
  rcases instruction with ⟨guard,opcode⟩
  cases guard with
  | none=>
    cases executed : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
    | error fault=>simp [MachineState.step,running,executed] at exited
    | ok next=>
      simpa only [MachineState.step,running,executed] using
        (evalOpcode_control_frame K thread O s next opcode supported executed).1
  | some predicate=>
    cases decision : s.predicate predicate with
    | error fault=>simp [MachineState.step,running,decision] at exited
    | ok take=>
      cases take with
      | false=>simp [MachineState.step,running,decision,MachineState.advance] at exited
      | true=>
        cases executed : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
        | error fault=>simp [MachineState.step,running,decision,executed] at exited
        | ok next=>
          simpa only [MachineState.step,running,decision,executed] using
            (evalOpcode_control_frame K thread O s next opcode supported executed).1

theorem tick_clock_of_new_exit (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (O : Oracle) (s : MachineState)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true)
    (running : s.status=.running)
    (exited : (MachineState.tick K.program K.geometry thread K.profile K.memory O s).status=.exited) :
    (MachineState.tick K.program K.geometry thread K.profile K.memory O s).instruction=s.instruction+1 := by
  cases fetched : K.program[s.pc]? with
  | none=>simp [MachineState.tick,running,fetched] at exited
  | some instruction=>
    have member : instruction∈K.program:=List.mem_iff_getElem?.mpr ⟨s.pc,fetched⟩
    have actual : (s.step K.geometry thread K.profile K.memory O instruction).status=.exited := by
      simpa only [MachineState.tick,running,fetched] using exited
    simpa only [MachineState.tick,running,fetched] using
      step_clock_of_new_exit K thread O s instruction
        (List.all_eq_true.mp accepted instruction member) running actual

/-- Real completion is strictly after instruction-zero threadStart. This
is a finite-run consequence;it does not assert termination of every run. -/
theorem run_retired_clock_positive (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (O : Oracle) (steps : Nat) (admitted : checkFoundationProgram K.program=.ok ())
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true)
    (exited : (MachineState.run K.program K.geometry thread K.profile K.memory O steps).status=.exited) :
    0<retiredClock (MachineState.run K.program K.geometry thread K.profile K.memory O steps) := by
  induction steps with
  | zero=>simp [MachineState.run,MachineState.initial] at exited
  | succ steps previous=>
    let state:=MachineState.run K.program K.geometry thread K.profile K.memory O steps
    change (MachineState.tick K.program K.geometry thread K.profile K.memory O state).status=.exited at exited
    change 0<retiredClock (MachineState.tick K.program K.geometry thread K.profile K.memory O state)
    cases status : state.status with
    | running=>
      have clock:=tick_clock_of_new_exit K thread O state accepted status exited
      have before:=MachineState.run_instruction_of_running K.program K.geometry thread K.profile K.memory O admitted steps status
      simp only [retiredClock,exited]
      rw [clock,before]
      omega
    | exited=>
      have same : MachineState.tick K.program K.geometry thread K.profile K.memory O state=state := by
        simp [MachineState.tick,status]
      rw [same]
      exact previous status
    | fault fault=>simp [MachineState.tick,status] at exited

#print axioms run_retired_clock_positive
end PTX.Model.ScalarMemoryRegime
namespace PTX.Model.MachineState

/-- The actual admitted run retains its real initial threadStart event,
including faulted prefixes. No completion or memory-value hypothesis. -/
theorem run_initial_thread_start (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (steps : Nat)
    (admitted : checkFoundationProgram K.program=.ok ()) :
    (⟨.program ⟨K.geometry.threadId thread,0,0,0⟩,.threadStart⟩ : Event SymbolicByte)∈
      (run K.program K.geometry thread K.profile K.memory O steps).events := by
  apply run_event_mem_of_le K.program K.geometry thread K.profile K.memory O admitted 0 steps (Nat.zero_le _)
  simp [run,initial]

end PTX.Model.MachineState
#print axioms PTX.Model.ScalarMemoryRegime.run_memory_after_start
#print axioms PTX.Model.MachineState.run_initial_thread_start
