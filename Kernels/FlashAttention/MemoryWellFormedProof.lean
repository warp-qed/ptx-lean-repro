import Kernels.FlashAttention.MemoryOriginProof
namespace FlashAttention
open PTX.Model

def StateMemoryWellFormed (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → operation.wellFormed

theorem evalOpcode_preserves_memory_well_formed {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (before : StateMemoryWellFormed s)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    StateMemoryWellFormed next := by
  have old (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (he : event∈s.events) (hm : event.memory?=some operation) : operation.wellFormed :=
    before event operation he hm
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
    intro event operation he hm
    exact old event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,hwell,hn⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O spec h
    intro event operation he hm
    rw [hn] at he
    rw [MachineState.writeMemoryValue_events] at he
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
      MachineState.evalStore_data_provenance s next (geometry p) thread (memory (initial:=initial) p) spec h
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

theorem step_preserves_memory_well_formed {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (before : StateMemoryWellFormed s) :
    StateMemoryWellFormed (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateMemoryWellFormed
      (match s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_memory_well_formed (initial:=initial) p profile thread O s next opcode supported before he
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
          cases heval : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_memory_well_formed (initial:=initial) p profile thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_well_formed {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : StateMemoryWellFormed s) :
    StateMemoryWellFormed (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_data_profile instruction member
      exact step_preserves_memory_well_formed (initial:=initial) p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- All arbitrary finite executions, even failed prefixes: actual global data
accesses remain aligned f32, and parameter accesses are read-only. This uses
the real interpreter and no oracle/Pre value or memory-consistency assumption. -/
theorem run_memory_well_formed {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    StateMemoryWellFormed (runState (initial:=initial) p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateMemoryWellFormed
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
        (runState (initial:=initial) p profile thread O steps))
    exact tick_preserves_memory_well_formed (initial:=initial) p profile thread O _ ih
#print axioms step_preserves_memory_well_formed
#print axioms tick_preserves_memory_well_formed
#print axioms run_memory_well_formed
end FlashAttention
