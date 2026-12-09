import Kernels.MoECombine.AddressProof
import Kernels.MoECombine.GuardProof
import Common.Proof.Execution.Memory.RealMemoryRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def sumState (s : MachineState) (left right : ℝ) : MachineState :=
  s.advance.write 72 (.real .f32 (left+right))

theorem data_source_fetch (i : Fin 5) :
    program[24+i.val]?=some (match i.val with
      | 0=>⟨none,.load (RealMemory.load 70 ⟨.register 37,0⟩)⟩
      | 1=>⟨none,.load (RealMemory.load 71 ⟨.register 38,0⟩)⟩
      | 2=>⟨none,.scalar (.realBinary .add .f32 ⟨none,.precise,false,false⟩ 72
          (.register 70) (.register 71))⟩
      | 3=>⟨none,.store (RealMemory.store (.register 72) ⟨.register 39,0⟩)⟩
      | _=>⟨none,.scalar .exit⟩) := by
  fin_cases i <;> rfl

theorem actual_sum (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) (left right : ℝ)
    (hl : s.registers 70=some (.real .f32 left)) (hr : s.registers 71=some (.real .f32 right)) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.realBinary .add .f32 ⟨none,.precise,false,false⟩ 72
        (.register 70) (.register 71)))=.ok (sumState s left right) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.real,
    hl,hr,realBinary,MachineState.saturateReal,sumState,pure,Except.pure,bind,Except.bind]

theorem pointer_of_register (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (reg : Register) (raw : BitVec 64) (h : s.registers reg=some (.bits 64 raw)) :
    s.memoryPointer (geometry p) thread ⟨.register reg,0⟩=.ok raw := by
  simp [MachineState.memoryPointer,MachineState.operand,h,MachineState.bits]
  rfl

theorem complete_active_body (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (s : MachineState)
    (a b y : BitVec 64)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O 24=s)
    (running : s.status=.running) (pc : s.pc=24)
    (ha : s.registers 37=some (.bits 64 a)) (hb : s.registers 38=some (.bits 64 b))
    (hy : s.registers 39=some (.bits 64 y)) :
    ∃ (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 left) ∧ O (s.query+1)=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global a
        ⟨4,by decide,realBytes .f32 left⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global b
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok readB ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global y
        ⟨4,by decide,realBytes .f32 (left+right)⟩ 4=.ok write ∧
      29≤steps ∧ runState p profile thread O steps=
        exitResult p thread (RealMemory.writeResult (geometry p) thread
          (sumState (RealMemory.readResult (geometry p) thread
            (RealMemory.readResult (geometry p) thread s 70 left readA) 71 right readB) left right) write) := by
  have fetchA : program[s.pc]?=some ⟨none,.load (RealMemory.load 70 ⟨.register 37,0⟩)⟩ := by
    rw [pc];exact data_source_fetch 0
  obtain ⟨left,readA,oracleA,accessA,first⟩:=RealMemory.complete_load program (geometry p) thread
    profile (memory p) O steps 24 s 70 ⟨.register 37,0⟩ a complete reached running fetchA
    (pointer_of_register p thread s 37 a ha) (by intro address;rfl)
  let firstState:=RealMemory.readResult (geometry p) thread s 70 left readA
  have firstRunning : firstState.status=.running:=running
  have firstPC : firstState.pc=25:=by change s.pc+1=25;omega
  have firstB : firstState.registers 38=some (.bits 64 b):=by
    simpa [firstState,RealMemory.readResult,MachineState.write,MachineState.advance,
      MachineState.emitMemory,PTX.put] using hb
  have fetchB : program[firstState.pc]?=some ⟨none,.load (RealMemory.load 71 ⟨.register 38,0⟩)⟩:=by
    rw [firstPC];exact data_source_fetch 1
  obtain ⟨right,readB,oracleB,accessB,second⟩:=RealMemory.complete_load program (geometry p) thread
    profile (memory p) O steps 25 firstState 71 ⟨.register 38,0⟩ b complete first firstRunning fetchB
    (pointer_of_register p thread firstState 38 b firstB) (by intro address;rfl)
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
  obtain ⟨write,accessW,stored⟩:=RealMemory.complete_store program (geometry p) thread profile
    (memory p) O steps 27 sum (.register 72) ⟨.register 39,0⟩ y (left+right)
    complete added sumRunning (by rw [sumPC];exact data_source_fetch 3)
    (pointer_of_register p thread sum 39 y sumY) sumValue
  let storedState:=RealMemory.writeResult (geometry p) thread sum write
  have storedRunning : storedState.status=.running:=running
  have storedPC : storedState.pc=28:=by change s.pc+1+1+1+1=28;omega
  have final:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 28
    storedState (exitResult p thread storedState) (.scalar .exit) stored storedRunning
    (by rw [storedPC];exact data_source_fetch 4) rfl
  change runState p profile thread O 29=exitResult p thread storedState at final
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 28 complete (by rw [stored];exact storedRunning)
  have exited : (runState p profile thread O 29).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    29 (steps-29) exited
  have count : 29+(steps-29)=steps:=by omega
  rw [count] at freeze
  exact ⟨left,right,readA,readB,write,oracleA,oracleB,accessA,accessB,accessW,
    by omega,freeze.trans final⟩

#print axioms data_source_fetch
#print axioms actual_sum
#print axioms pointer_of_register
#print axioms complete_active_body
end MoECombine
