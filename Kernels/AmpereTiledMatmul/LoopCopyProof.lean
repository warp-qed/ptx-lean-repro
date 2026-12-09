import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Kernels.AmpereTiledMatmul.LoopControlProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem LoopRegisters.of_registers_eq (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s next : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (same : next.registers=s.registers) :
    LoopRegisters p thread inputs a b counter accumulator next := by
  constructor
  · simpa only [same] using regs.aSource
  · simpa only [same] using regs.bSource
  · simpa only [same] using regs.aCopy
  · simpa only [same] using regs.bCopy
  · simpa only [same] using regs.aRow
  · simpa only [same] using regs.bRow
  · simpa only [same] using regs.parameters
  · simpa only [same] using regs.counter
  · simpa only [same] using regs.accumulators

theorem loop_copy_pointers (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    s.memoryPointer (geometry p) thread copyAInstruction.source=.ok a ∧
    s.memoryPointer (geometry p) thread copyAInstruction.destination=.ok ((sharedACopy p thread).setWidth 64) ∧
    s.memoryPointer (geometry p) thread copyBInstruction.source=.ok b ∧
    s.memoryPointer (geometry p) thread copyBInstruction.destination=.ok ((sharedBCopy p thread).setWidth 64) := by
  simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    copyAInstruction,copyBInstruction,regs.aSource,regs.bSource,regs.aCopy,regs.bCopy,
    pure,Except.pure,bind,Except.bind]

theorem two_actual_loop_copies (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=77) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∃ (sA sB : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
      (writeA writeB : MemoryAccess SymbolicByte) (queryA queryB : Nat),
      runState p profile thread O (index+1)=sA ∧ runState p profile thread O (index+2)=sB ∧
      s.CpAsyncDataEvidence (geometry p) thread (memory p) O copyAInstruction
        (a) ((sharedACopy p thread).setWidth 64) 16 readA writeA queryA ∧
      sA.CpAsyncDataEvidence (geometry p) thread (memory p) O copyBInstruction
        (b) ((sharedBCopy p thread).setWidth 64) 8 readB writeB queryB ∧
      sB.events=s.events++cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
        cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB ∧
      sB.query=s.query+2 ∧ sB.registers=s.registers ∧ sB.status=s.status ∧ sB.pc=s.pc+2 ∧
      sB.instruction=s.instruction+2 := by
  have running77 : (runState p profile thread O index).status=.running:=by rw [hstart];exact hs
  have before77:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps index hexit running77
  obtain ⟨sA,evalA,runA⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps index (.cpAsync copyAInstruction)
    hexit before77 running77 (by change program[(runState p profile thread O index).pc]?=_;rw [hstart,hpc];exact copy_a_source_fetch)
  change runState p profile thread O (index+1)=sA at runA
  change (runState p profile thread O index).evalCpAsync (geometry p) thread (memory p) O
    copyAInstruction=.ok sA at evalA
  rw [hstart] at evalA
  obtain ⟨srcA,dstA,countA,readA,writeA,queryA,hsrcA,hdstA,hcountA,countLeA,dataA,eventsA,
    queryEqA,pcA,instrA,regsA,statusA⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance s sA (geometry p) thread (memory p) O
      copyAInstruction evalA
  have ptrs:=loop_copy_pointers p thread inputs a b counter accumulator s regs
  have sourceA : srcA=a:=Except.ok.inj (hsrcA.symm.trans ptrs.1)
  have destinationA : dstA=(sharedACopy p thread).setWidth 64:=Except.ok.inj (hdstA.symm.trans ptrs.2.1)
  have countEqA : countA=16:=Except.ok.inj hcountA.symm
  subst srcA;subst dstA;subst countA
  have running78 : (runState p profile thread O (index+1)).status=.running:=by
    rw [runA,statusA];exact hs
  have before78:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    O steps (index+1) hexit running78
  obtain ⟨sB,evalB,runB⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p) O steps (index+1) (.cpAsync copyBInstruction)
    hexit before78 running78 (by change program[(runState p profile thread O (index+1)).pc]?=_;rw [runA,pcA,hpc];exact copy_b_source_fetch)
  change runState p profile thread O (index+2)=sB at runB
  change (runState p profile thread O (index+1)).evalCpAsync (geometry p) thread (memory p) O
    copyBInstruction=.ok sB at evalB
  rw [runA] at evalB
  obtain ⟨srcB,dstB,countB,readB,writeB,queryB,hsrcB,hdstB,hcountB,countLeB,dataB,eventsB,
    queryEqB,pcB,instrB,regsB,statusB⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance sA sB (geometry p) thread (memory p) O
      copyBInstruction evalB
  have secondRegs : LoopRegisters p thread inputs a b counter accumulator sA := by
    constructor
    · simpa only [regsA] using regs.aSource
    · simpa only [regsA] using regs.bSource
    · simpa only [regsA] using regs.aCopy
    · simpa only [regsA] using regs.bCopy
    · simpa only [regsA] using regs.aRow
    · simpa only [regsA] using regs.bRow
    · simpa only [regsA] using regs.parameters
    · simpa only [regsA] using regs.counter
    · simpa only [regsA] using regs.accumulators
  have ptrsB:=loop_copy_pointers p thread inputs a b counter accumulator sA secondRegs
  have sourceB : srcB=b:=Except.ok.inj (hsrcB.symm.trans ptrsB.2.2.1)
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

#print axioms two_actual_loop_copies
end AmpereTiledMatmul
