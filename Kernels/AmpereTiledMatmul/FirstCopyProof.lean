import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Kernels.AmpereTiledMatmul.LoopEntryProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def copyAInstruction : CpAsyncInstruction :=
  ⟨.b16,.all,⟨.register 34,0⟩,⟨.register 13,0⟩,.full⟩
def copyBInstruction : CpAsyncInstruction :=
  ⟨.b8,.all,⟨.register 35,0⟩,⟨.register 14,0⟩,.full⟩

theorem copy_a_source_fetch : program[77]?=some ⟨none,.cpAsync copyAInstruction⟩ := rfl
theorem copy_b_source_fetch : program[78]?=some ⟨none,.cpAsync copyBInstruction⟩ := rfl

theorem copy_pointers (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (a b : BitVec 64) (s : MachineState)
    (regs : InitialLoopRegisters p thread n k a b s) :
    s.memoryPointer (geometry p) thread copyAInstruction.source=.ok (aCopySource p thread n k a) ∧
    s.memoryPointer (geometry p) thread copyAInstruction.destination=.ok ((sharedACopy p thread).setWidth 64) ∧
    s.memoryPointer (geometry p) thread copyBInstruction.source=.ok (bCopySource p thread n k b) ∧
    s.memoryPointer (geometry p) thread copyBInstruction.destination=.ok ((sharedBCopy p thread).setWidth 64) := by
  simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    copyAInstruction,copyBInstruction,regs.aSource,regs.bSource,regs.aCopy,regs.bCopy,
    pure,Except.pure,bind,Except.bind]

theorem first_guard_keeps_loop_registers (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (a b : BitVec 64) (s : MachineState)
    (regs : InitialLoopRegisters p thread n k a b s) :
    InitialLoopRegisters p thread n k a b (afterFirstLoopGuard s k) := by
  constructor
  all_goals cases active : firstLoopInactive k <;>
    simp [afterFirstLoopGuard,afterFirstLoopCompare,active,MachineState.write,MachineState.advance,
      PTX.put,regs.aSource,regs.bSource,regs.aCopy,regs.bCopy,regs.aRow,regs.bRow,
      regs.inner,regs.counter]
  all_goals intro i;simpa [afterFirstLoopGuard,afterFirstLoopCompare,active,
    MachineState.write,MachineState.advance,PTX.put] using regs.accumulators i

theorem two_actual_initial_copies (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (n k : Word) (a b : BitVec 64) (s : MachineState)
    (h77 : runState p profile thread O 77=s) (hpc : s.pc=77) (hs : s.status=.running)
    (regs : InitialLoopRegisters p thread n k a b s) :
    ∃ (sA sB : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
      (writeA writeB : MemoryAccess SymbolicByte) (queryA queryB : Nat),
      runState p profile thread O 78=sA ∧ runState p profile thread O 79=sB ∧
      s.CpAsyncDataEvidence (geometry p) thread (memory p) O copyAInstruction
        (aCopySource p thread n k a) ((sharedACopy p thread).setWidth 64) 16 readA writeA queryA ∧
      sA.CpAsyncDataEvidence (geometry p) thread (memory p) O copyBInstruction
        (bCopySource p thread n k b) ((sharedBCopy p thread).setWidth 64) 8 readB writeB queryB ∧
      sB.events=s.events++cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
        cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB ∧
      sB.query=s.query+2 ∧ sB.registers=s.registers ∧ sB.status=s.status ∧ sB.pc=s.pc+2 ∧
      sB.instruction=s.instruction+2 := by
  have running77 : (runState p profile thread O 77).status=.running:=by rw [h77];exact hs
  have before77:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps 77 hexit running77
  obtain ⟨sA,evalA,runA⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps 77 (.cpAsync copyAInstruction)
    hexit before77 running77 (by change program[(runState p profile thread O 77).pc]?=_;rw [h77,hpc];exact copy_a_source_fetch)
  change runState p profile thread O 78=sA at runA
  change (runState p profile thread O 77).evalCpAsync (geometry p) thread (memory p) O
    copyAInstruction=.ok sA at evalA
  rw [h77] at evalA
  obtain ⟨srcA,dstA,countA,readA,writeA,queryA,hsrcA,hdstA,hcountA,countLeA,dataA,eventsA,
    queryEqA,pcA,instrA,regsA,statusA⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance s sA (geometry p) thread (memory p) O
      copyAInstruction evalA
  have ptrs:=copy_pointers p thread n k a b s regs
  have sourceA : srcA=aCopySource p thread n k a:=Except.ok.inj (hsrcA.symm.trans ptrs.1)
  have destinationA : dstA=(sharedACopy p thread).setWidth 64:=Except.ok.inj (hdstA.symm.trans ptrs.2.1)
  have countEqA : countA=16:=Except.ok.inj hcountA.symm
  subst srcA;subst dstA;subst countA
  have running78 : (runState p profile thread O 78).status=.running:=by
    rw [runA,statusA];exact hs
  have before78:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps 78 hexit running78
  obtain ⟨sB,evalB,runB⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps 78 (.cpAsync copyBInstruction)
    hexit before78 running78 (by change program[(runState p profile thread O 78).pc]?=_;rw [runA,pcA,hpc];exact copy_b_source_fetch)
  change runState p profile thread O 79=sB at runB
  change (runState p profile thread O 78).evalCpAsync (geometry p) thread (memory p) O
    copyBInstruction=.ok sB at evalB
  rw [runA] at evalB
  obtain ⟨srcB,dstB,countB,readB,writeB,queryB,hsrcB,hdstB,hcountB,countLeB,dataB,eventsB,
    queryEqB,pcB,instrB,regsB,statusB⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance sA sB (geometry p) thread (memory p) O
      copyBInstruction evalB
  have secondRegs : InitialLoopRegisters p thread n k a b sA := by
    constructor
    · simpa only [regsA] using regs.aSource
    · simpa only [regsA] using regs.bSource
    · simpa only [regsA] using regs.aCopy
    · simpa only [regsA] using regs.bCopy
    · simpa only [regsA] using regs.aRow
    · simpa only [regsA] using regs.bRow
    · simpa only [regsA] using regs.inner
    · simpa only [regsA] using regs.counter
    · simpa only [regsA] using regs.accumulators
  have ptrsB:=copy_pointers p thread n k a b sA secondRegs
  have sourceB : srcB=bCopySource p thread n k b:=Except.ok.inj (hsrcB.symm.trans ptrsB.2.2.1)
  have destinationB : dstB=(sharedBCopy p thread).setWidth 64:=Except.ok.inj (hdstB.symm.trans ptrsB.2.2.2)
  have countEqB : countB=8:=Except.ok.inj hcountB.symm
  subst srcB;subst dstB;subst countB
  obtain ⟨_,_,_,_,_,_,_,queryStepA,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source s (geometry p) thread (memory p) O copyAInstruction
      _ _ 16 (by decide) readA writeA queryA dataA (by rfl)
  obtain ⟨_,_,_,_,_,_,_,queryStepB,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source sA (geometry p) thread (memory p) O copyBInstruction
      _ _ 8 (by decide) readB writeB queryB dataB (by rfl)
  refine ⟨sA,sB,readA,readB,writeA,writeB,queryA,queryB,runA,runB,dataA,dataB,?_,?_,
    regsB.trans regsA,statusB.trans statusA,?_,?_⟩
  · simp only [eventsB,eventsA,instrA,List.append_assoc]
  · rw [queryEqB,queryStepB,queryEqA,queryStepA]
  · rw [pcB,pcA]
  · rw [instrB,instrA]

#print axioms copy_pointers
#print axioms first_guard_keeps_loop_registers
#print axioms two_actual_initial_copies
end AmpereTiledMatmul
