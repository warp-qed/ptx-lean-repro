import Kernels.MoEExperts.OutputPrefixProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem complete_output_and_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (r c h : BitVec 32) (base : BitVec 64) (acc : ℝ)
    (complete : (runState p profile thread O steps).status=.exited)
    (reached : runState p profile thread O current=s) (pc : s.pc=47) (running : s.status=.running)
    (hr : s.registers 15=some (.bits 32 r)) (hc : s.registers 11=some (.bits 32 c))
    (hh : s.registers 7=some (.bits 32 h)) (hp : s.registers 46=some (.bits 64 base))
    (ha : s.registers 100=some (.real .f32 acc)) :
    ∃ write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress r c h base) ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok write ∧
      current+7≤steps ∧ runState p profile thread O steps=
        exitResult p thread (outputResult p thread (outputPrefix s r c h base 5) write) := by
  let target:=outputPrefix s r c h base 5
  have segmentRun:=run_output_of_prefix p profile thread O s current r c h base pc running hr hc hh hp reached 5 (by omega)
  have frame:=output_prefix_frame s r c h base 5 (by omega)
  have registers:=output_prefix_registers s r c h base
  have targetRunning : target.status=.running:=frame.2.1.trans running
  have targetPC : target.pc=52:=by change (outputPrefix s r c h base 5).pc=52;rw [frame.1,pc]
  have pointerReg : target.registers 57=some (.bits 64 (outputAddress r c h base)):=registers.1
  have valueReg : target.registers 100=some (.real .f32 acc):=registers.2.trans ha
  have targetPointer : target.memoryPointer (geometry p) thread ⟨.register 57,0⟩=.ok (outputAddress r c h base):=by
    simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,pointerReg,bind,Except.bind,pure,Except.pure]
  have targetValue : target.operand (geometry p) thread (.register 100)=.ok (.real .f32 acc):=by
    simp [MachineState.operand,valueReg]
  obtain ⟨write,actual,stored⟩:=RealMemory.complete_store program (geometry p) thread profile (memory p) O
    steps (current+5) target (.register 100) ⟨.register 57,0⟩ (outputAddress r c h base) acc
    complete segmentRun targetRunning (by rw [targetPC];exact output_store_source_fetch) targetPointer targetValue
  change runState p profile thread O (current+6)=outputResult p thread target write at stored
  have storedRunning : (outputResult p thread target write).status=.running:=targetRunning
  have storedPC : (outputResult p thread target write).pc=53:=by change target.pc+1=53;omega
  have final:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+6)
    (outputResult p thread target write) (exitResult p thread (outputResult p thread target write))
    (.scalar .exit) stored storedRunning (by rw [storedPC];exact output_exit_source_fetch) rfl
  change runState p profile thread O (current+7)=_ at final
  have live : (runState p profile thread O (current+6)).status=.running:=by rw [stored];exact storedRunning
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps (current+6) complete live
  have exited : (runState p profile thread O (current+7)).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    (current+7) (steps-(current+7)) exited
  have count : (current+7)+(steps-(current+7))=steps:=by omega
  rw [count] at freeze
  exact ⟨write,actual,by omega,freeze.trans final⟩

#print axioms complete_output_and_exit
end MoEExperts
