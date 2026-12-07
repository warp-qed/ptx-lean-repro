
import Kernels.FlashAttention.FinalWriteProof
namespace FlashAttention
open PTX.Model
set_option maxRecDepth 8192

def validStoreSite (pc : Nat) : Opcode → Bool
  | .store _=>decide (pc=72)
  | _=>true

theorem program_store_sites :
    (program.zipIdx).all (fun pair=>validStoreSite pair.2 pair.1.opcode)=true := rfl

theorem source_store_site (pc : Nat) (instruction : Instruction)
    (source : program[pc]?=some instruction) : validStoreSite pc instruction.opcode=true := by
  have member : (instruction,pc)∈program.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr source
  exact List.all_eq_true.mp program_store_sites (instruction,pc) member

/-- A write can only have occurred at the final source store, after which
the thread is at the exit or is already stopped. -/
def BeforeWrite (s : MachineState) : Prop :=
  NoMemoryWrites s ∨ s.pc=73 ∨ s.status≠.running

theorem evalOpcode_before_write {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (site : validStoreSite s.pc opcode=true)
    (before : NoMemoryWrites s)
    (eval : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    BeforeWrite next := by
  cases opcode with
  | scalar op=>
    apply Or.inl
    have frame:=MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O op eval
    intro event operation he hm
    exact before event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,result⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O spec eval
    apply Or.inl
    intro event operation he hm
    rw [result] at he
    simp only [MachineState.writeMemoryValue_events,MachineState.advance,MachineState.emitMemory] at he
    rcases List.mem_append.mp he with old|fresh
    · exact before event operation old hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have equal:=Option.some.inj hm
      subst operation
      rfl
  | store spec=>
    have pc : s.pc=72:=of_decide_eq_true site
    have frame:=MachineState.evalStore_state_frame s next (geometry p) thread (memory (initial:=initial) p) spec eval
    exact Or.inr (Or.inl (by omega))
  | _=>simp [dataProfile] at supported

theorem step_before_write {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (site : validStoreSite s.pc instruction.opcode=true)
    (before : NoMemoryWrites s) :
    BeforeWrite (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : BeforeWrite
      (match s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases eval : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
    | error fault=>exact Or.inr (Or.inr (by simp))
    | ok next=>exact evalOpcode_before_write (initial:=initial) p profile thread O s next opcode supported site before eval
  have skipped : BeforeWrite s.advance:=Or.inl before
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>exact Or.inr (Or.inr (by simp [hg]))
      | ok take=>
        cases take with
        | false=>simpa only [hg] using skipped
        | true=>
          simp only [hg]
          exact body
  | exited=>simp only [MachineState.step,hs];exact Or.inl before
  | fault fault=>simp only [MachineState.step,hs];exact Or.inl before

theorem tick_before_write {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (before : BeforeWrite s) :
    BeforeWrite (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  by_cases running : s.status=.running
  · by_cases final : s.pc=73
    · apply Or.inr
      apply Or.inr
      simp [MachineState.tick,running,final,program,MachineState.step,
        MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,pure,Except.pure]
    · have noWrites : NoMemoryWrites s:=by
        rcases before with noWrites|pc|stopped
        · exact noWrites
        · exact False.elim (final pc)
        · exact False.elim (stopped running)
      simp only [MachineState.tick,running]
      cases source : program[s.pc]? with
      | none=>exact Or.inr (Or.inr (by simp))
      | some instruction=>
        have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,source⟩
        exact step_before_write (initial:=initial) p profile thread O s instruction
          (List.all_eq_true.mp program_data_profile instruction member)
          (source_store_site s.pc instruction source) noWrites
  · cases hs : s.status with
    | running=>exact False.elim (running hs)
    | exited=>simpa only [MachineState.tick,hs] using before
    | fault fault=>simpa only [MachineState.tick,hs] using before

theorem run_before_write {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    BeforeWrite (runState (initial:=initial) p profile thread O steps) := by
  induction steps with
  | zero=>
    apply Or.inl
    intro event operation member hMemory
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
    simp only [List.mem_singleton] at member
    subst event
    cases hMemory
  | succ steps ih=>exact tick_before_write (initial:=initial) p profile thread O _ ih

theorem running_prefix_no_writes {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (running : (runState (initial:=initial) p profile thread O steps).status=.running)
    (beforeExit : (runState (initial:=initial) p profile thread O steps).pc≠73) :
    NoMemoryWrites (runState (initial:=initial) p profile thread O steps) := by
  rcases run_before_write (initial:=initial) p profile thread O steps with noWrites|pc|stopped
  · exact noWrites
  · exact False.elim (beforeExit pc)
  · exact False.elim (stopped running)

#print axioms program_store_sites
#print axioms source_store_site
#print axioms evalOpcode_before_write
#print axioms step_before_write
#print axioms tick_before_write
#print axioms run_before_write
#print axioms running_prefix_no_writes

noncomputable def outputInstruction {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) : Nat:=(runState (initial:=initial) p profile thread O (Outer.loopTime p p.n.toNat+2)).instruction+1

def outputEvent (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩

theorem complete_thread_write_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(e.execution.finalState thread).events)
    (hMemory : event.memory?=some operation) (write : operation.write=some access) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat),
      event=outputEvent p thread (outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread))
        (bufferAccess p .o
          ⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
          (attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) (pre.noWrap .o)) := by
  obtain ⟨activeRow,activeCol,_,_,_⟩:=complete_thread_write_shape p profile initial q k v alpha pre
    e consistent complete thread event operation access member hMemory write
  obtain ⟨hr,hc,division,divisionPC,divisionRunning,divisionRun,finalState⟩:=
    consistent_active_final_state p profile initial q k v alpha pre e consistent complete w constraints
      thread activeRow activeCol
  have noWrites : NoMemoryWrites division := by
    have noWrites:=running_prefix_no_writes (initial:=initial) p profile thread (e.execution.oracle thread)
      (Outer.loopTime p p.n.toNat+2) (by rw [divisionRun];exact divisionRunning)
      (by rw [divisionRun,divisionPC];decide)
    rwa [divisionRun] at noWrites
  rw [finalState] at member
  let value:=attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
  let cell : Fin (p.elements .o):=⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
  let out:=outputEvent p thread (division.instruction+1) (bufferAccess p .o cell value (pre.noWrap .o))
  have cases : event∈division.events ∨ event=out ∨ event.memory?=none := by
    simp only [exitResult,outputResult,MachineState.emitMemory,MachineState.advance,MachineState.write] at member
    rcases List.mem_append.mp member with old|last
    · rcases List.mem_append.mp old with old|fresh
      · exact Or.inl old
      · simp only [List.mem_singleton] at fresh
        exact Or.inr (Or.inl fresh)
    · simp only [List.mem_singleton] at last
      subst event
      exact Or.inr (Or.inr rfl)
  rcases cases with old|fresh|nonmemory
  · have zero:=noWrites event operation old hMemory
    rw [zero] at write;cases write
  · refine ⟨hr,hc,?_⟩
    rw [fresh]
    simp only [out,outputEvent,outputInstruction,divisionRun,value,cell]
  · rw [nonmemory] at hMemory;cases hMemory

/-- Every actual write in the candidate graph is its owner's one final
correct-value output event, with the canonical actual instruction clock. -/
theorem complete_graph_write_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hMemory : (w.graph e).memory? id=some operation) (write : operation.write=some access) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat),
      e.events[id]?=some (outputEvent p thread (outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread))
        (bufferAccess p .o ⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
          (attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) (pre.noWrap .o))) ∧
      access=bufferAccess p .o ⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
          (attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) (pre.noWrap .o) := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation hMemory with
    ⟨thread,event,member,eventAt,eventMemory⟩ | ⟨site,hs,rfl,eventAt⟩
  · obtain ⟨hr,hc,eventEq⟩:=complete_thread_write_event p profile initial q k v alpha pre
      e consistent complete w constraints thread event operation access member eventMemory write
    rw [eventEq] at eventAt eventMemory
    have operationEq:=Option.some.inj eventMemory
    subst operation
    exact ⟨thread,hr,hc,eventAt,(Option.some.inj write).symm⟩
  · cases write

#print axioms complete_thread_write_event
#print axioms complete_graph_write_event

end FlashAttention
