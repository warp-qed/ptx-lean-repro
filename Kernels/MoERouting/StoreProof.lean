import Kernels.MoERouting.SecondScoreProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def outputPointer (s : MachineState) (base offset : BitVec 64) : MachineState :=
  s.advance.write 11 (.bits 64 (base+offset))
def outputStore : ScalarStore :=
  ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 6,⟨.register 11,0⟩⟩
def outputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (write : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance

theorem actual_route_pointer (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (base offset : BitVec 64)
    (hb : s.registers 9=some (.bits 64 base)) (ho : s.registers 10=some (.bits 64 offset)) :
    s.evalScalar (geometry p) thread profile O
      (.integerBinary .add false .w64 11 (.register 9) (.register 10))=
        .ok (outputPointer s base offset) := by
  simp [MachineState.evalScalar,MachineState.operand,MachineState.bits,hb,ho,IntegerWidth.bits,
    integerBinary,MachineState.chooseInteger,outputPointer,pure,Except.pure,bind,Except.bind]
  rfl

theorem successful_route_store (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (value : BitVec 32) (hv : s.registers 6=some (.bits 32 value))
    (h : s.evalStore (geometry p) thread (memory p) outputStore=.ok next) :
    ∃ (raw : BitVec 64) (write : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread outputStore.address=.ok raw ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        (encodeInteger .w32 value) 4=.ok write ∧
      next=outputResult p thread s write := by
  obtain ⟨raw,actual,encoded,write,hr,hactual,ht,he,hwide,hproxy,hglobal,hparam,haccess,
    hwritable,hsem,hwf,hn⟩:=
    MachineState.evalStore_data_provenance s next (geometry p) thread (memory p) outputStore h
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.bits 32 value) := by
    simp [outputStore,MachineState.operand,hv]
  have same : actual=.bits 32 value := Except.ok.inj (hactual.symm.trans hop)
  subst actual
  have encoding : encodeMemoryValue (.unsigned .w32) (.bits 32 value)=some (encodeInteger .w32 value) := by rfl
  change encodeMemoryValue (.unsigned .w32) (.bits 32 value)=some encoded at he
  rw [encoding] at he
  cases he
  exact ⟨raw,write,hr,haccess,hn⟩

theorem complete_route_store_and_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (base offset : BitVec 64) (value : BitVec 32)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 17=s)
    (running : s.status=.running) (pc : s.pc=17)
    (hb : s.registers 9=some (.bits 64 base)) (ho : s.registers 10=some (.bits 64 offset))
    (hv : s.registers 6=some (.bits 32 value)) :
    ∃ write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global (base+offset)
        (encodeInteger .w32 value) 4=.ok write ∧
      20≤steps ∧ runState p profile thread O steps=
        exitResult p thread (outputResult p thread (outputPointer s base offset) write) := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
    17 s (outputPointer s base offset)
    (.scalar (.integerBinary .add false .w64 11 (.register 9) (.register 10)))
    reached running (by rw [pc];rfl) (actual_route_pointer p profile thread O s base offset hb ho)
  change runState p profile thread O 18=outputPointer s base offset at first
  have hs : (runState p profile thread O 18).status=.running := by rw [first];exact running
  have hp : (runState p profile thread O 18).pc=18 := by
    rw [first];change s.pc+1=18;omega
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 18 complete hs
  obtain ⟨next,heval,h19⟩:=MachineState.run_unconditional_opcode_success_of_exit program
    (geometry p) thread profile (memory p) O steps 18 (.store outputStore) complete before hs
    (by rw [hp];rfl)
  change (runState p profile thread O 18).evalStore (geometry p) thread (memory p) outputStore=.ok next at heval
  rw [first] at heval
  have valueHere : (outputPointer s base offset).registers 6=some (.bits 32 value) := by
    simpa [outputPointer,MachineState.write,MachineState.advance,PTX.put] using hv
  obtain ⟨raw,write,hr,ha,hn⟩:=successful_route_store p thread _ next value valueHere heval
  have rawEq : raw=base+offset := by
    have pointer : (outputPointer s base offset).memoryPointer (geometry p) thread outputStore.address=
        .ok (base+offset) := by
      change Except.ok ((base+offset).setWidth 64+0)=_
      simp
    exact Except.ok.inj (hr.symm.trans pointer)
  subst raw
  have stored : runState p profile thread O 19=outputResult p thread (outputPointer s base offset) write := h19.trans hn
  have storedRunning : (runState p profile thread O 19).status=.running := by rw [stored];exact running
  have storedPC : (runState p profile thread O 19).pc=19 := by
    rw [stored];change s.pc+1+1=19;omega
  have final:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 19
    (outputResult p thread (outputPointer s base offset) write)
    (exitResult p thread (outputResult p thread (outputPointer s base offset) write))
    (.scalar .exit) stored (by exact running)
    (by change program[(outputResult p thread (outputPointer s base offset) write).pc]?=_
        change program[s.pc+1+1]?=_
        rw [pc];rfl) rfl
  change runState p profile thread O 20=_ at final
  have bound:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 19 complete storedRunning
  have exited : (runState p profile thread O 20).status=.exited := by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    20 (steps-20) exited
  have sum : 20+(steps-20)=steps := by omega
  rw [sum] at freeze
  exact ⟨write,ha,by omega,freeze.trans final⟩

#print axioms actual_route_pointer
#print axioms successful_route_store
#print axioms complete_route_store_and_exit
end MoERouting
