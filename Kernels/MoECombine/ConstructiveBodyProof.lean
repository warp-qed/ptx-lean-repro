import Kernels.MoECombine.CorrectnessProof
import Common.Proof.Execution.Memory.RealMemoryForwardRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem run_active_body (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b y : BitVec 64) (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (reached : runState p profile thread O 24=s)
    (running : s.status=.running) (pc : s.pc=24)
    (ha : s.registers 37=some (.bits 64 a)) (hb : s.registers 38=some (.bits 64 b))
    (hy : s.registers 39=some (.bits 64 y))
    (oracleA : O s.query=.scalar (.real .f32 left))
    (oracleB : O (s.query+1)=.scalar (.real .f32 right))
    (accessA : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global a
      ⟨4,by decide,realBytes .f32 left⟩ 4=.ok readA)
    (accessB : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global b
      ⟨4,by decide,realBytes .f32 right⟩ 4=.ok readB)
    (accessW : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global y
      ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write)
    (writable : ordinaryStoreWritable write.footprint.space=true) :
    runState p profile thread O 29=
      exitResult p thread (RealMemory.writeResult (geometry p) thread
        (sumState (RealMemory.readResult (geometry p) thread
          (RealMemory.readResult (geometry p) thread s 70 left readA) 71 right readB) left right) write) := by
  have first:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 24
    s (RealMemory.readResult (geometry p) thread s 70 left readA)
    (.load (RealMemory.load 70 ⟨.register 37,0⟩)) reached running (by rw [pc];exact data_source_fetch 0)
    (RealMemory.actual_load (geometry p) thread (memory p) O s 70 ⟨.register 37,0⟩ a left readA
      (pointer_of_register p thread s 37 a ha) (by rfl) oracleA accessA)
  let firstState:=RealMemory.readResult (geometry p) thread s 70 left readA
  have firstRunning : firstState.status=.running:=running
  have firstPC : firstState.pc=25:=by change s.pc+1=25;omega
  have firstB : firstState.registers 38=some (.bits 64 b):=by
    simpa [firstState,RealMemory.readResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put] using hb
  have second:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 25
    firstState (RealMemory.readResult (geometry p) thread firstState 71 right readB)
    (.load (RealMemory.load 71 ⟨.register 38,0⟩)) first firstRunning
    (by rw [firstPC];exact data_source_fetch 1)
    (RealMemory.actual_load (geometry p) thread (memory p) O firstState 71 ⟨.register 38,0⟩ b right readB
      (pointer_of_register p thread firstState 38 b firstB) (by rfl) oracleB accessB)
  let secondState:=RealMemory.readResult (geometry p) thread firstState 71 right readB
  have secondRunning : secondState.status=.running:=running
  have secondPC : secondState.pc=26:=by change s.pc+1+1=26;omega
  have secondLeft : secondState.registers 70=some (.real .f32 left):=by
    simp [secondState,firstState,RealMemory.readResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put]
  have secondRight : secondState.registers 71=some (.real .f32 right):=by
    simp [secondState,RealMemory.readResult,MachineState.write,PTX.put]
  have added:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 26
    secondState (sumState secondState left right)
    (.scalar (.realBinary .add .f32 ⟨none,.precise,false,false⟩ 72 (.register 70) (.register 71)))
    second secondRunning (by rw [secondPC];exact data_source_fetch 2)
    (actual_sum p profile thread O secondState left right secondLeft secondRight)
  let sum:=sumState secondState left right
  have sumRunning : sum.status=.running:=running
  have sumPC : sum.pc=27:=by change s.pc+1+1+1=27;omega
  have sumY : sum.registers 39=some (.bits 64 y):=by
    simpa [sum,sumState,secondState,firstState,RealMemory.readResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory,PTX.put] using hy
  have sumValue : sum.operand (geometry p) thread (.register 72)=.ok (.real .f32 (left+right)):=by
    simp [sum,sumState,MachineState.operand,MachineState.write,PTX.put]
  have stored:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 27
    sum (RealMemory.writeResult (geometry p) thread sum write)
    (.store (RealMemory.store (.register 72) ⟨.register 39,0⟩)) added sumRunning
    (by rw [sumPC];exact data_source_fetch 3)
    (RealMemory.actual_store (geometry p) thread (memory p) sum (.register 72) ⟨.register 39,0⟩
      y (left+right) write (pointer_of_register p thread sum 39 y sumY) sumValue accessW writable
      (by
        rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl]
        cases kind : write.footprint.space <;> first | rfl | simp [ordinaryStoreWritable,kind] at writable))
  let storedState:=RealMemory.writeResult (geometry p) thread sum write
  have storedRunning : storedState.status=.running:=running
  have storedPC : storedState.pc=28:=by change s.pc+1+1+1+1=28;omega
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 28
    storedState (exitResult p thread storedState) (.scalar .exit) stored storedRunning
    (by rw [storedPC];exact data_source_fetch 4) rfl

#print axioms run_active_body
end MoECombine
