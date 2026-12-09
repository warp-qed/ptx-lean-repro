import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.MoERouting.FirstScoreProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def secondPointer (s : MachineState) (base offset : BitVec 64) : MachineState :=
  s.advance.write 11 (.bits 64 (base+offset))
def secondLoad : ScalarLoad :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,13,⟨.register 11,0⟩⟩
def secondResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (x : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write 13 (.real .f32 x)

theorem actual_second_pointer (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (base offset : BitVec 64)
    (hb : s.registers 8=some (.bits 64 base)) (ho : s.registers 10=some (.bits 64 offset)) :
    s.evalScalar (geometry p) thread profile O
      (.integerBinary .add false .w64 11 (.register 8) (.register 10))=
        .ok (secondPointer s base offset) := by
  simp [MachineState.evalScalar,MachineState.operand,MachineState.bits,hb,ho,IntegerWidth.bits,
    integerBinary,MachineState.chooseInteger,secondPointer,pure,Except.pure,bind,Except.bind]
  rfl

theorem successful_second_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory p) O secondLoad=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread secondLoad.address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=secondResult p thread s x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O secondLoad h
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory p) ((geometry p).threadId thread) O s.query secondLoad.space raw secondLoad.type value (by decide) (by first | rfl | cases input <;> rfl) ho
  obtain ⟨x,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory p)
    secondLoad raw (by decide) hr (by rfl)
  rw [cursor] at hn
  exact ⟨raw,x,access,hr,oracleRead,haccess,hn⟩

theorem complete_second_score (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (base offset : BitVec 64)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 13=s)
    (running : s.status=.running) (pc : s.pc=13)
    (hb : s.registers 8=some (.bits 64 base)) (ho : s.registers 10=some (.bits 64 offset)) :
    ∃ (x : ℝ) (access : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global (base+offset)
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      runState p profile thread O 15=secondResult p thread (secondPointer s base offset) x access := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
    13 s (secondPointer s base offset)
    (.scalar (.integerBinary .add false .w64 11 (.register 8) (.register 10)))
    reached running (by rw [pc];rfl) (actual_second_pointer p profile thread O s base offset hb ho)
  change runState p profile thread O 14=secondPointer s base offset at first
  have hs : (runState p profile thread O 14).status=.running := by
    rw [first];exact running
  have hp : (runState p profile thread O 14).pc=14 := by
    rw [first];change s.pc+1=14;omega
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 14 complete hs
  obtain ⟨next,heval,h15⟩:=MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps 14 secondLoad complete before hs
    (by rw [hp];rfl)
  change (runState p profile thread O 14).evalLoad (geometry p) thread (memory p) O secondLoad=.ok next at heval
  rw [first] at heval
  obtain ⟨raw,x,access,hr,hq,ha,hn⟩:=successful_second_load p thread _ next O heval
  have rawEq : raw=base+offset := by
    have pointer : (secondPointer s base offset).memoryPointer (geometry p) thread secondLoad.address=
        .ok (base+offset) := by
      change Except.ok ((base+offset).setWidth 64+0)=_
      simp
    exact Except.ok.inj (hr.symm.trans pointer)
  subst raw
  exact ⟨x,access,hq,ha,h15.trans hn⟩

theorem complete_actual_decision (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (base offset : BitVec 64) (left : ℝ)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 13=s)
    (running : s.status=.running) (pc : s.pc=13)
    (hb : s.registers 8=some (.bits 64 base)) (ho : s.registers 10=some (.bits 64 offset))
    (hl : s.registers 12=some (.real .f32 left)) :
    ∃ (right : ℝ) (access : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global (base+offset)
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok access ∧
      runState p profile thread O 17=
        selectedState (secondResult p thread (secondPointer s base offset) right access) left right := by
  obtain ⟨right,access,hq,ha,h15⟩:=
    complete_second_score p profile thread O steps s base offset complete reached running pc hb ho
  refine ⟨right,access,hq,ha,?_⟩
  apply actual_decision_segment p thread profile O 15 _ left right h15
  · exact running
  · change s.pc+1+1=15
    omega
  · simpa [secondResult,secondPointer,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using hl
  · simp [secondResult,MachineState.write,PTX.put]

#print axioms actual_second_pointer
#print axioms successful_second_load
#print axioms complete_second_score
#print axioms complete_actual_decision
end MoERouting
