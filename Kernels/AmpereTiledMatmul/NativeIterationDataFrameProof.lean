import Kernels.AmpereTiledMatmul.NativeGuardControlFrameProof
import Kernels.AmpereTiledMatmul.MmaOperandProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/- Extract actual copy/matrix data from an exited run in the enlarged memory.
Only source control and evaluator success are used;no expected data answers,
old-source-layout acceptance or matrix-product rule is assumed. -/

theorem two_actual_loop_copies (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger O index=s) (hpc : s.pc=77) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∃ (sA sB : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
      (writeA writeB : MemoryAccess SymbolicByte) (queryA queryB : Nat),
      runNative p profile thread larger O (index+1)=sA ∧ runNative p profile thread larger O (index+2)=sB ∧
      s.CpAsyncDataEvidence (geometry p) thread larger O copyAInstruction
        (a) ((sharedACopy p thread).setWidth 64) 16 readA writeA queryA ∧
      sA.CpAsyncDataEvidence (geometry p) thread larger O copyBInstruction
        (b) ((sharedBCopy p thread).setWidth 64) 8 readB writeB queryB ∧
      sB.events=s.events++cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
        cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB ∧
      sB.query=s.query+2 ∧ sB.registers=s.registers ∧ sB.status=s.status ∧ sB.pc=s.pc+2 ∧
      sB.instruction=s.instruction+2 := by
  have running77 : (runNative p profile thread larger O index).status=.running:=by rw [hstart];exact hs
  have before77:=MachineState.running_index_before_exit program (geometry p) thread profile larger
    O steps index hexit running77
  obtain ⟨sA,evalA,runA⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile larger O steps index (.cpAsync copyAInstruction)
    hexit before77 running77 (by change program[(runNative p profile thread larger O index).pc]?=_;rw [hstart,hpc];exact copy_a_source_fetch)
  change runNative p profile thread larger O (index+1)=sA at runA
  change (runNative p profile thread larger O index).evalCpAsync (geometry p) thread larger O
    copyAInstruction=.ok sA at evalA
  rw [hstart] at evalA
  obtain ⟨srcA,dstA,countA,readA,writeA,queryA,hsrcA,hdstA,hcountA,countLeA,dataA,eventsA,
    queryEqA,pcA,instrA,regsA,statusA⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance s sA (geometry p) thread larger O
      copyAInstruction evalA
  have ptrs:=loop_copy_pointers p thread inputs a b counter accumulator s regs
  have sourceA : srcA=a:=Except.ok.inj (hsrcA.symm.trans ptrs.1)
  have destinationA : dstA=(sharedACopy p thread).setWidth 64:=Except.ok.inj (hdstA.symm.trans ptrs.2.1)
  have countEqA : countA=16:=Except.ok.inj hcountA.symm
  subst srcA;subst dstA;subst countA
  have running78 : (runNative p profile thread larger O (index+1)).status=.running:=by
    rw [runA,statusA];exact hs
  have before78:=MachineState.running_index_before_exit program (geometry p) thread profile larger
    O steps (index+1) hexit running78
  obtain ⟨sB,evalB,runB⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile larger O steps (index+1) (.cpAsync copyBInstruction)
    hexit before78 running78 (by change program[(runNative p profile thread larger O (index+1)).pc]?=_;rw [runA,pcA,hpc];exact copy_b_source_fetch)
  change runNative p profile thread larger O (index+2)=sB at runB
  change (runNative p profile thread larger O (index+1)).evalCpAsync (geometry p) thread larger O
    copyBInstruction=.ok sB at evalB
  rw [runA] at evalB
  obtain ⟨srcB,dstB,countB,readB,writeB,queryB,hsrcB,hdstB,hcountB,countLeB,dataB,eventsB,
    queryEqB,pcB,instrB,regsB,statusB⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance sA sB (geometry p) thread larger O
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
    MachineState.CpAsyncDataEvidence.positive_ordinary_source s (geometry p) thread larger O copyAInstruction
      _ _ 16 (by decide) readA writeA queryA dataA (by rw [extension.addressing];rfl)
  obtain ⟨_,_,_,_,_,_,_,queryStepB,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source sA (geometry p) thread larger O copyBInstruction
      _ _ 8 (by decide) readB writeB queryB dataB (by rw [extension.addressing];rfl)
  refine ⟨sA,sB,readA,readB,writeA,writeB,queryA,queryB,runA,runB,dataA,dataB,?_,?_,
    regsB.trans regsA,statusB.trans statusA,?_,?_⟩
  · simp only [eventsB,eventsA,instrA,List.append_assoc]
  · rw [queryEqB,queryStepB,queryEqA,queryStepA]
  · rw [pcB,pcA]
  · rw [instrB,instrA]


theorem two_actual_matrix_loads (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (hpc : s.pc=82) (hs : s.status=.running) :
    ∃ (sA sB : MachineState) (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction),
      runNative p profile thread larger O (index+1)=sA ∧
      runNative p profile thread larger O (index+2)=sB ∧
      dA.Valid s sA (geometry p) thread larger O ∧
      dB.Valid sA sB (geometry p) thread larger O ∧
      (∀ i : Fin 4,sB.registers (loadAInstruction.destination i)=
        some (.packedReal .f16 2 (dA.values i))) ∧
      (∀ i : Fin 2,sB.registers (loadBInstruction.destination i)=
        some (.packedReal .f16 2 (dB.values i))) ∧
      sB.pc=s.pc+2 ∧ sB.instruction=s.instruction+2 ∧
      sB.status=s.status ∧ sB.query=s.query+20 := by
  have running : (runNative p profile thread larger O index).status=.running:=by rw [hstart];exact hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile larger
    O steps index hexit running
  obtain ⟨sA,evalA,runA⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile larger O steps index (.ldMatrix loadAInstruction)
    hexit before running
    (by change program[(runNative p profile thread larger O index).pc]?=_;rw [hstart,hpc];exact load_a_source_fetch)
  change runNative p profile thread larger O (index+1)=sA at runA
  change (runNative p profile thread larger O index).evalLdMatrix (geometry p) thread larger O
    loadAInstruction=.ok sA at evalA
  rw [hstart] at evalA
  obtain ⟨dA,validA⟩:=MachineState.evalLdMatrix_data_provenance s sA (geometry p) thread larger O
    loadAInstruction evalA
  have frameA:=load_a_control p thread dA s
  have pcA : sA.pc=s.pc+1:=by rw [validA.nextState];exact frameA.1
  have statusA : sA.status=s.status:=by rw [validA.nextState];exact frameA.2.2.1
  have runningA : (runNative p profile thread larger O (index+1)).status=.running:=by rw [runA,statusA];exact hs
  have beforeA:=MachineState.running_index_before_exit program (geometry p) thread profile larger
    O steps (index+1) hexit runningA
  obtain ⟨sB,evalB,runB⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile larger O steps (index+1) (.ldMatrix loadBInstruction)
    hexit beforeA runningA
    (by change program[(runNative p profile thread larger O (index+1)).pc]?=_;rw [runA,pcA,hpc];exact load_b_source_fetch)
  change runNative p profile thread larger O (index+2)=sB at runB
  change (runNative p profile thread larger O (index+1)).evalLdMatrix (geometry p) thread larger O
    loadBInstruction=.ok sB at evalB
  rw [runA] at evalB
  obtain ⟨dB,validB⟩:=MachineState.evalLdMatrix_data_provenance sA sB (geometry p) thread larger O
    loadBInstruction evalB
  have frameB:=load_b_control p thread dB sA
  refine ⟨sA,sB,dA,dB,runA,runB,validA,validB,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [validB.nextState,load_b_keeps_a_registers,validA.nextState]
    exact MachineState.LdMatrixData.result_register dA s (geometry p) thread validA.destinations i
  · intro i
    rw [validB.nextState]
    exact MachineState.LdMatrixData.result_register dB sA (geometry p) thread validB.destinations i
  · rw [validB.nextState,frameB.1,validA.nextState,frameA.1]
  · rw [validB.nextState,frameB.2.1,validA.nextState,frameA.2.1]
  · rw [validB.nextState,frameB.2.2.1,validA.nextState,frameA.2.2.1]
  · rw [validB.nextState,frameB.2.2.2,validA.nextState,frameA.2.2.2]


theorem actual_mma_at_visit (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (hpc : s.pc=84) (hs : s.status=.running) :
    ∃ (next : MachineState) (d : MachineState.MmaData),
      runNative p profile thread larger O (index+1)=next ∧
      d.valid s next (geometry p) thread O mmaInstruction ∧
      next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ next.query=s.query+4 ∧
      ∀ i : Fin 4,next.registers (mmaInstruction.destination i)=some (.real .f32 (d.result i)) := by
  have running : (runNative p profile thread larger O index).status=.running:=by rw [hstart];exact hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile larger
    O steps index hexit running
  obtain ⟨next,eval,run⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile larger O steps index (.mma16816 mmaInstruction)
    hexit before running
    (by change program[(runNative p profile thread larger O index).pc]?=_;rw [hstart,hpc];exact mma_source_fetch)
  change runNative p profile thread larger O (index+1)=next at run
  change (runNative p profile thread larger O index).evalMma16816 (geometry p) thread O
    mmaInstruction=.ok next at eval
  rw [hstart] at eval
  obtain ⟨d,valid⟩:=MachineState.evalMma16816_data_provenance s next (geometry p) thread O mmaInstruction eval
  have nextEq:=valid.2.2.2.2.2.2
  refine ⟨next,d,run,valid,?_,?_,?_,?_,?_⟩
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · rw [nextEq];rfl
  · intro i
    rw [nextEq]
    exact MachineState.MmaData.result_register d s (geometry p) thread mmaInstruction valid.2.1 i


#print axioms two_actual_loop_copies
#print axioms two_actual_matrix_loads
#print axioms actual_mma_at_visit
end AmpereTiledMatmul.NativeFrame
