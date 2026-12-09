import Kernels.MoEExperts.CorrectnessProof
import Common.Proof.Execution.Memory.RealMemoryForwardRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem run_input_of_access (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (input : MatrixInput) (current : Nat) (ptr : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (reached : runState p profile thread O current=s)
    (pc : s.pc=inputPC input) (running : s.status=.running)
    (reg : s.registers (inputPointerRegister input)=some (.bits 64 ptr))
    (answer : O s.query=.scalar (.real .f32 value))
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global ptr
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    runState p profile thread O (current+1)=inputReadResult p thread s input value access:=by
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O current
    s (inputReadResult p thread s input value access) (.load (inputLoad input)) reached running
  · rw [pc];exact input_source_fetch input
  · have pointer:=input_pointer_of_register p thread s input ptr reg
    cases input <;> exact RealMemory.actual_load (geometry p) thread (memory p) O s _ _ ptr value access pointer (by rfl) answer actual

theorem run_iteration_of_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (current : Nat)
    (k : BitVec 32) (j : Nat) (data : IterationData) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (reached : runState p profile thread O current=s)
    (inv : LoopInvariant s k j acc aPtr bPtr stride) (bound : j<k.toNat)
    (answerA : O s.query=.scalar (.real .f32 data.a))
    (answerB : O (s.query+1)=.scalar (.real .f32 data.b))
    (actualA : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
      ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA)
    (actualB : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
      ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB) :
    runState p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr stride:=by
  let guard:=loopGuarded s k j
  have active:=loop_guard_active k j bound
  have guardRun:=loop_guard_of_prefix p profile thread O s k j current inv.pc inv.running inv.counter inv.inner reached
  have guardPC : guard.pc=40:=by
    simp [guard,loopGuarded,loopCompared,active,MachineState.write,MachineState.advance,inv.pc]
  have guardRunning : guard.status=.running:=by
    simpa [guard,loopGuarded,loopCompared,active,MachineState.write,MachineState.advance] using inv.running
  have guardQuery : guard.query=s.query:=by
    simp [guard,loopGuarded,loopCompared,active,MachineState.write,MachineState.advance]
  have guardKept (r : Register) (h : r≠3) : guard.registers r=s.registers r:=by
    simp [guard,loopGuarded,loopCompared,active,MachineState.write,MachineState.advance,PTX.put,h]
  let sa:=inputReadResult p thread guard .a data.a data.readA
  have runA:=run_input_of_access p profile thread O guard .a (current+2) aPtr data.a data.readA
    guardRun guardPC guardRunning ((guardKept 50 (by decide)).trans inv.aPointer)
    (by rw [guardQuery];exact answerA) actualA
  have pcA : sa.pc=41:=by change guard.pc+1=41;rw [guardPC]
  have runB:=run_input_of_access p profile thread O sa .b (current+3) bPtr data.b data.readB
    runA pcA guardRunning
    ((input_read_register_frame p thread guard .a data.a data.readA 52 (by decide)).trans
      ((guardKept 52 (by decide)).trans inv.bPointer))
    (by change O (guard.query+1)=_;rw [guardQuery];exact answerB) actualB
  let sb:=inputReadResult p thread sa .b data.b data.readB
  have pcB : sb.pc=42:=by change sa.pc+1=42;rw [pcA]
  have kept (r : Register) (h3 : r≠3) (h98 : r≠98) (h99 : r≠99) :
      sb.registers r=s.registers r:=
    (input_read_register_frame p thread sa .b data.b data.readB r h99).trans
      ((input_read_register_frame p thread guard .a data.a data.readA r h98).trans (guardKept r h3))
  have valuesA : sb.registers 98=some (.real .f32 data.a):=
    (input_read_register_frame p thread sa .b data.b data.readB 98 (by decide)).trans
      (input_read_destination p thread guard .a data.a data.readA)
  have valuesB : sb.registers 99=some (.real .f32 data.b):=
    input_read_destination p thread sa .b data.b data.readB
  exact tail_run_of_reads p profile thread O sb data.a data.b acc aPtr bPtr stride j (current+4)
    pcB guardRunning valuesA valuesB
    ((kept 100 (by decide) (by decide) (by decide)).trans inv.accumulator)
    ((kept 50 (by decide) (by decide) (by decide)).trans inv.aPointer)
    ((kept 52 (by decide) (by decide) (by decide)).trans inv.bPointer)
    ((kept 53 (by decide) (by decide) (by decide)).trans inv.stride)
    ((kept 18 (by decide) (by decide) (by decide)).trans inv.counter)
    runB 5 (by decide)

theorem run_history_of_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry : MachineState)
    (k : BitVec 32) (a0 b0 stride : BitVec 64) (history : List IterationData)
    (reached : runState p profile thread O 38=entry)
    (base : LoopInvariant entry k 0 0 a0 b0 stride)
    (valid : HistoryValid p thread O entry k a0 b0 stride history) :
    runState p profile thread O (38+9*history.length)=historyState p thread entry k a0 b0 stride history:=by
  induction history with
  | nil=>exact reached
  | cons data earlier ih=>
    have inv:=history_invariant p thread O entry k a0 b0 stride base earlier valid.1
    have next:=run_iteration_of_data p profile thread O
      (historyState p thread entry k a0 b0 stride earlier) (38+9*earlier.length)
      k earlier.length data (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride
      (ih valid.1) inv valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2
    have clock : 38+9*earlier.length+9=38+9*(data::earlier).length:=by simp only [List.length_cons];omega
    rw [clock] at next
    exact next

#print axioms run_input_of_access
#print axioms run_iteration_of_data
#print axioms run_history_of_data
end MoEExperts
