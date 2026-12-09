import Common.Proof.Execution.Memory.ScalarMemoryOriginRules
namespace PTX.Model.ScalarMemoryRegime
open PTX.Model

def StateMemoryWellFormed (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → operation.wellFormed

theorem evalOpcode_preserves_memory_well_formed (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (before : StateMemoryWellFormed s)
    (h : s.evalOpcode K.geometry thread K.profile K.memory O opcode=.ok next) :
    StateMemoryWellFormed next := by
  have old (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (he : event∈s.events) (hm : event.memory?=some operation) : operation.wellFormed :=
    before event operation he hm
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next K.geometry thread K.profile O opcode h
    intro event operation he hm
    exact old event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,hwell,hn⟩:=
      MachineState.evalLoad_data_provenance s next K.geometry thread K.memory O spec h
    intro event operation he hm
    rw [hn] at he
    simp only [MachineState.writeMemoryValue_events] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact old event operation prior hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      exact hwell
  | store spec=>
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,_,_,hwell,hn⟩:=
      MachineState.evalStore_data_provenance s next K.geometry thread K.memory spec h
    intro event operation he hm
    rw [hn] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact old event operation prior hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      exact hwell
  | _=>simp [dataProfile] at supported
#print axioms evalOpcode_preserves_memory_well_formed

theorem step_preserves_memory_well_formed (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (before : StateMemoryWellFormed s) :
    StateMemoryWellFormed (s.step K.geometry thread K.profile K.memory O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateMemoryWellFormed
      (match s.evalOpcode K.geometry thread K.profile K.memory O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_memory_well_formed K thread O s next opcode supported before he
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>
        simpa only [hg,StateMemoryWellFormed,MachineState.advance] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg,StateMemoryWellFormed,MachineState.advance] using before
        | true=>
          simp only [hg]
          cases heval : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_memory_well_formed K thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_well_formed (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true)
    (before : StateMemoryWellFormed s) :
    StateMemoryWellFormed (MachineState.tick K.program K.geometry thread K.profile K.memory O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : K.program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈K.program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp accepted instruction member
      exact step_preserves_memory_well_formed K thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- All arbitrary finite executions, even failed prefixes: actual global data
accesses remain aligned f32, and parameter accesses are read-only. This uses
the real interpreter and no oracle/Pre value or memory-consistency assumption. -/
theorem run_memory_well_formed (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (steps : Nat)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true) :
    StateMemoryWellFormed (MachineState.run K.program K.geometry thread K.profile K.memory O steps) := by
  induction steps with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨K.geometry.threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateMemoryWellFormed
      (MachineState.tick K.program K.geometry thread K.profile K.memory O
        (MachineState.run K.program K.geometry thread K.profile K.memory O steps))
    exact tick_preserves_memory_well_formed K thread O _ accepted ih
#print axioms step_preserves_memory_well_formed
#print axioms tick_preserves_memory_well_formed
#print axioms run_memory_well_formed
end PTX.Model.ScalarMemoryRegime
