import Kernels.FlashAttention.MemoryRegimeProof
namespace FlashAttention
open PTX.Model

def retiredClock (state : MachineState) : Nat :=
  match state.status with | .exited=>state.instruction-1 | _=>state.instruction

def MemoryOriginsBefore (thread : ThreadId) (state : MachineState) : Prop :=
  ∀ event operation,event∈state.events → event.memory?=some operation →
    ∃ point,event.origin=.program point ∧ point.thread=thread ∧ point.instruction<retiredClock state

theorem retired_clock_le (state : MachineState) : retiredClock state≤state.instruction := by
  cases hs : state.status <;> simp only [retiredClock,hs] <;> omega

theorem retired_clock_mono_of_advance (s next : MachineState)
    (clock : next.instruction=s.instruction+1) : retiredClock s≤retiredClock next := by
  have lower : s.instruction≤retiredClock next := by
    cases hn : next.status <;> simp only [retiredClock,hn] <;> omega
  exact le_trans (retired_clock_le s) lower

def opcodeNextStatus (opcode : Opcode) (status : MachineStatus) : MachineStatus :=
  match opcode with | .scalar op=>MachineState.scalarNextStatus op status | _=>status

theorem evalOpcode_control_frame {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    next.instruction=s.instruction+1 ∧ next.status=opcodeNextStatus opcode s.status := by
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_control_frame s next (geometry p) thread profile O opcode h
    exact ⟨frame.2.1,frame.2.2⟩
  | load spec=>
    obtain ⟨value,ho,hp,hi,hq,hs,hreg,hother⟩:=
      MachineState.evalLoad_state_frame s next (geometry p) thread (memory (initial:=initial) p) O spec h
    exact ⟨hi,hs⟩
  | store spec=>
    obtain ⟨hp,hi,hq,hs,hreg⟩:=
      MachineState.evalStore_state_frame s next (geometry p) thread (memory (initial:=initial) p) spec h
    exact ⟨hi,hs⟩
  | _=>simp [dataProfile] at supported

theorem evalOpcode_preserves_memory_origins {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (running : s.status=.running)
    (before : MemoryOriginsBefore ((geometry p).threadId thread) s)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    MemoryOriginsBefore ((geometry p).threadId thread) next := by
  obtain ⟨clock,status⟩:=evalOpcode_control_frame (initial:=initial) p profile thread O s next opcode supported h
  have monotone:=retired_clock_mono_of_advance s next clock
  have old (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (he : event∈s.events) (hm : event.memory?=some operation) :
      ∃ point,event.origin=.program point ∧ point.thread=(geometry p).threadId thread ∧
        point.instruction<retiredClock next := by
    obtain ⟨point,hpoint,hthread,hbefore⟩:=before event operation he hm
    exact ⟨point,hpoint,hthread,lt_of_lt_of_le hbefore monotone⟩
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
    intro event operation he hm
    exact old event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨access,hevents,_⟩:=load_regime (initial:=initial) p thread O s next spec supported h
    intro event operation he hm
    rw [hevents] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact old event operation prior hm
    · simp only [List.mem_singleton] at fresh
      subst event
      refine ⟨⟨(geometry p).threadId thread,s.instruction,0,0⟩,rfl,rfl,?_⟩
      have hs : next.status=.running:=status.trans running
      simp only [retiredClock,hs]
      omega
  | store spec=>
    obtain ⟨access,hevents,_⟩:=store_regime (initial:=initial) p thread s next spec supported h
    intro event operation he hm
    rw [hevents] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact old event operation prior hm
    · simp only [List.mem_singleton] at fresh
      subst event
      refine ⟨⟨(geometry p).threadId thread,s.instruction,0,0⟩,rfl,rfl,?_⟩
      have hs : next.status=.running:=status.trans running
      simp only [retiredClock,hs]
      omega
  | _=>simp [dataProfile] at supported

#print axioms retired_clock_le
#print axioms retired_clock_mono_of_advance
#print axioms evalOpcode_control_frame
#print axioms evalOpcode_preserves_memory_origins

theorem step_preserves_memory_origins {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true)
    (before : MemoryOriginsBefore ((geometry p).threadId thread) s) :
    MemoryOriginsBefore ((geometry p).threadId thread)
      (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  cases hs : s.status with
  | running=>
    have faulted (fault : MachineFault) : MemoryOriginsBefore ((geometry p).threadId thread)
        {s with status:=.fault fault} := by
      simpa only [MemoryOriginsBefore,retiredClock,hs] using before
    have skipped : MemoryOriginsBefore ((geometry p).threadId thread) s.advance := by
      intro event operation he hm
      obtain ⟨point,hp,ht,hb⟩:=before event operation he hm
      exact ⟨point,hp,ht,lt_of_lt_of_le hb
        (retired_clock_mono_of_advance s s.advance rfl)⟩
    simp only [MachineState.step,hs]
    cases guard with
    | none=>
      cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
      | error fault=>exact faulted fault
      | ok next=>exact evalOpcode_preserves_memory_origins (initial:=initial) p profile thread O s next opcode supported hs before he
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>simpa only [hg] using faulted fault
      | ok take=>
        cases take with
        | false=>simpa only [hg] using skipped
        | true=>
          simp only [hg]
          cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
          | error fault=>exact faulted fault
          | ok next=>exact evalOpcode_preserves_memory_origins (initial:=initial) p profile thread O s next opcode supported hs before he
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_origins {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : MemoryOriginsBefore ((geometry p).threadId thread) s) :
    MemoryOriginsBefore ((geometry p).threadId thread)
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>simpa only [MemoryOriginsBefore,retiredClock,hs] using before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_data_profile instruction member
      exact step_preserves_memory_origins (initial:=initial) p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

theorem run_memory_origins {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    MemoryOriginsBefore ((geometry p).threadId thread) (runState (initial:=initial) p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change MemoryOriginsBefore ((geometry p).threadId thread)
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
        (runState (initial:=initial) p profile thread O steps))
    exact tick_preserves_memory_origins (initial:=initial) p profile thread O _ ih
#print axioms step_preserves_memory_origins
#print axioms tick_preserves_memory_origins
#print axioms run_memory_origins

def ExitRecorded (thread : ThreadId) (state : MachineState) : Prop :=
  state.status=.exited →
    ⟨.program ⟨thread,retiredClock state,0,0⟩,.threadExit⟩∈state.events

theorem opcode_exit_form (opcode : Opcode)
    (h : opcodeNextStatus opcode .running=.exited) : opcode=.scalar .exit := by
  cases opcode with
  | scalar op=>cases op <;> simp_all [opcodeNextStatus,MachineState.scalarNextStatus]
  | _=>simp [opcodeNextStatus] at h

theorem evalOpcode_records_exit {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (running : s.status=.running)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    ExitRecorded ((geometry p).threadId thread) next := by
  intro exited
  obtain ⟨clock,status⟩:=evalOpcode_control_frame (initial:=initial) p profile thread O s next opcode supported h
  have form : opcode=.scalar .exit:=opcode_exit_form opcode (by rw [←running,←status];exact exited)
  subst opcode
  simp only [MachineState.evalOpcode,MachineState.evalScalar,pure,Except.pure,Except.ok.injEq] at h
  subst next
  simp [retiredClock,MachineState.advance]

theorem step_records_exit {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true)
    (before : ExitRecorded ((geometry p).threadId thread) s) :
    ExitRecorded ((geometry p).threadId thread)
      (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  cases hs : s.status with
  | running=>
    have faulted (fault : MachineFault) : ExitRecorded ((geometry p).threadId thread)
        {s with status:=.fault fault} := by simp [ExitRecorded]
    have skipped : ExitRecorded ((geometry p).threadId thread) s.advance := by
      simp [ExitRecorded,MachineState.advance,hs]
    simp only [MachineState.step,hs]
    cases guard with
    | none=>
      cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
      | error fault=>exact faulted fault
      | ok next=>exact evalOpcode_records_exit (initial:=initial) p profile thread O s next opcode supported hs he
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>simpa only [hg] using faulted fault
      | ok take=>
        cases take with
        | false=>simpa only [hg] using skipped
        | true=>
          simp only [hg]
          cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
          | error fault=>exact faulted fault
          | ok next=>exact evalOpcode_records_exit (initial:=initial) p profile thread O s next opcode supported hs he
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_records_exit {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : ExitRecorded ((geometry p).threadId thread) s) :
    ExitRecorded ((geometry p).threadId thread)
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>simp [ExitRecorded]
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_data_profile instruction member
      exact step_records_exit (initial:=initial) p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

theorem run_records_exit {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    ExitRecorded ((geometry p).threadId thread) (runState (initial:=initial) p profile thread O steps) := by
  induction steps with
  | zero=>simp [ExitRecorded,runState,MachineState.run,MachineState.initial]
  | succ steps ih=>
    change ExitRecorded ((geometry p).threadId thread)
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
        (runState (initial:=initial) p profile thread O steps))
    exact tick_records_exit (initial:=initial) p profile thread O _ ih
#print axioms opcode_exit_form
#print axioms evalOpcode_records_exit
#print axioms step_records_exit
#print axioms tick_records_exit
#print axioms run_records_exit
end FlashAttention
