import Kernels.MoERouting.StoreProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def scorePairState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (leftPtr rightPtr : BitVec 64) (left right : ℝ)
    (read0 read1 : MemoryAccess SymbolicByte) : MachineState :=
  secondResult p thread
    (secondPointer (inputResult p thread (afterInputPointer p thread s n leftPtr) left read0)
      rightPtr (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) right read1

noncomputable def decisionState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (leftPtr rightPtr : BitVec 64) (left right : ℝ)
    (read0 read1 : MemoryAccess SymbolicByte) : MachineState :=
  selectedState (scorePairState p thread s n leftPtr rightPtr left right read0 read1) left right

theorem complete_active_run_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (n : BitVec 32) (leftPtr rightPtr outputPtr : BitVec 64)
    (complete : (runState p profile thread O steps).status=.exited)
    (hleft : (runState p profile thread O 4).registers 7=some (.bits 64 leftPtr))
    (hright : (runState p profile thread O 4).registers 8=some (.bits 64 rightPtr))
    (houtput : (runState p profile thread O 4).registers 9=some (.bits 64 outputPtr))
    (active : inactive p thread n=false)
    (guard : runState p profile thread O 10=afterGuard p thread (runState p profile thread O 4) n) :
    ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
      O 4=.scalar (.real .f32 left) ∧ O 5=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (leftPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (rightPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (encodeInteger .w32 (routeWord left right)) 4=.ok write ∧
      20≤steps ∧ runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPointer (decisionState p thread (runState p profile thread O 4) n
            leftPtr rightPtr left right read0 read1) outputPtr
              (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) write) := by
  obtain ⟨hpc,hs,hq,hi,_⟩:=complete_parameter_prefix p profile thread O steps complete 4 (by omega)
  obtain ⟨left,read0,oracle0,access0,first⟩:=
    complete_active_input p profile thread O steps n leftPtr complete hleft active guard
  let s:=inputResult p thread (afterInputPointer p thread (runState p profile thread O 4) n leftPtr) left read0
  have sRunning : s.status=.running := by
    simp [s,inputResult,afterInputPointer,afterOffset,afterGuard,active,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,hs]
  have sPC : s.pc=13 := by
    simp [s,inputResult,afterInputPointer,afterOffset,afterGuard,active,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,hpc]
  have sRight : s.registers 8=some (.bits 64 rightPtr) := by
    simpa [s,inputResult,afterInputPointer,afterOffset,afterGuard,active,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using hright
  have sOffset : s.registers 10=some (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) := by
    simp [s,inputResult,afterInputPointer,afterOffset,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put]
  have sLeft : s.registers 12=some (.real .f32 left) := by simp [s,inputResult,MachineState.write,PTX.put]
  obtain ⟨right,read1,oracle1,access1,decision⟩:=
    complete_actual_decision p profile thread O steps s rightPtr
      (BitVec.ofNat 64 ((indexWord p thread).toNat*4)) left complete first sRunning sPC sRight sOffset sLeft
  let result:=decisionState p thread (runState p profile thread O 4) n leftPtr rightPtr left right read0 read1
  have resultRunning : result.status=.running := sRunning
  have resultPC : result.pc=17 := by
    change s.pc+1+1+1+1=17
    omega
  have resultOutput : result.registers 9=some (.bits 64 outputPtr) := by
    simpa [result,decisionState,scorePairState,selectedState,compared,secondResult,secondPointer,
      s,inputResult,afterInputPointer,afterOffset,afterGuard,active,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using houtput
  have resultOffset : result.registers 10=some (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) := by
    simpa [result,decisionState,scorePairState,selectedState,compared,secondResult,secondPointer,
      s,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using sOffset
  have resultValue : result.registers 6=some (.bits 32 (routeWord left right)) :=
    actual_route_register _ left right
  obtain ⟨write,accessW,bound,final⟩:=
    complete_route_store_and_exit p profile thread O steps result outputPtr
      (BitVec.ofNat 64 ((indexWord p thread).toNat*4)) (routeWord left right)
      complete decision resultRunning resultPC resultOutput resultOffset resultValue
  refine ⟨left,right,read0,read1,write,oracle0,?_,access0,access1,accessW,bound,final⟩
  simpa [s,inputResult,afterInputPointer,afterOffset,afterGuard,active,afterCompare,
    afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,hq] using oracle1

#print axioms complete_active_run_normal_form
end MoERouting
