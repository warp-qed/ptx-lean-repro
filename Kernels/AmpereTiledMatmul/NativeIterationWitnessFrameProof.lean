import Kernels.AmpereTiledMatmul.NativeMatrixSegmentWitnessFrameProof
namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- One complete dynamic K iteration of the original PTX, using a single fixed
whole-graph witness. This establishes actual control/dataflow and accumulator
continuity, but does not assume the loaded values are the specified matrices. -/
theorem actual_iteration_with_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    ∃ (next mmaInput mmaOutput : MachineState) (d : MachineState.MmaData)
      (id : Nat) (group : Mma16816Group),
      runNative p profile thread larger (e.execution.oracle thread) (index+9)=mmaInput ∧
      runNative p profile thread larger (e.execution.oracle thread) (index+10)=mmaOutput ∧
      runNative p profile thread larger (e.execution.oracle thread) (index+15)=next ∧
      next.pc=75 ∧ next.status=.running ∧
      LoopRegisters p thread inputs (a+32) (b+32) (counter+16) d.result next ∧
      d.valid mmaInput mmaOutput (geometry p) thread (e.execution.oracle thread) mmaInstruction ∧
      d.accumulator=accumulator ∧
      (w.graph e).mma16816? id=some
        (⟨(geometry p).threadId thread,mmaInput.instruction,0,0⟩,d.record mmaInput mmaInstruction) ∧
      (w.graph e).validMma16816Group w.mma id
        ⟨(geometry p).threadId thread,mmaInput.instruction,0,0⟩
        (d.record mmaInput mmaInstruction) group ∧
      ∀ i : Fin 4,d.result i=mma16816Expected group.record ((geometry p).threadId thread).lane i := by
  let O:=e.execution.oracle thread
  have hexit : (runNative p profile thread larger O (e.execution.steps thread)).status=.exited:=complete thread
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p larger profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p larger extension profile thread O (e.execution.steps thread) (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runNative p profile thread larger O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p larger profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runNative p profile thread larger O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,product,dA,dB,d,id,group,runLoadA,runLoadB,runProduct,validA,validB,
    validMma,operandsA,operandsB,_,actualEvent,matched,launched,result⟩:=
    matrix_segment_with_witness p profile initial larger extension e admitted complete w constraints thread
      (index+7) published runPublished publishPC publishStatus
  change runNative p profile thread larger O (index+9)=loadB at runLoadB
  change runNative p profile thread larger O (index+10)=product at runProduct
  have regsA : LoopRegisters p thread inputs a b counter accumulator loadA := by
    rw [validA.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator published publishRegs
      loadAInstruction dA load_a_destinations
  have regsB : LoopRegisters p thread inputs a b counter accumulator loadB := by
    rw [validB.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator loadA regsA
      loadBInstruction dB load_b_destinations
  have regsProduct : LoopRegisters p thread inputs a b counter d.result product := by
    rw [validMma.2.2.2.2.2.2]
    exact LoopRegisters.after_mma p thread inputs a b counter accumulator loadB regsB d
  have accumulatorInput : d.accumulator=accumulator:=
    LoopRegisters.mma_accumulator p thread O inputs a b counter accumulator loadB product regsB d validMma
  have loadFrameA:=load_a_control p thread dA published
  have loadFrameB:=load_b_control p thread dB loadA
  have loadBPC : loadB.pc=published.pc+2 := by
    rw [validB.nextState,loadFrameB.1,validA.nextState,loadFrameA.1]
  have productPC : product.pc=85 := by
    rw [validMma.2.2.2.2.2.2]
    change loadB.pc+1=85
    rw [loadBPC,publishPC]
  have productStatus : product.status=.running := by
    rw [validMma.2.2.2.2.2.2]
    change loadB.status=.running
    rw [validB.nextState,loadFrameB.2.2.1,validA.nextState,loadFrameA.2.2.1]
    exact publishStatus
  have runTail:=actual_loop_tail p larger profile thread O (index+10) product a b counter
    runProduct productPC productStatus regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runNative p profile thread larger O (index+15)=tailPrefix p thread product a b counter 4 at runTail
  have tailControl:=tail_prefix_control p thread product a b counter 4 (by decide)
  have tailRegs:=LoopRegisters.after_tail p thread inputs a b counter d.result product regsProduct
  refine ⟨tailPrefix p thread product a b counter 4,loadB,product,d,id,group,
    runLoadB,runProduct,runTail,(tail_result_registers p thread product a b counter).1,
    tailControl.1.trans productStatus,tailRegs,validMma,accumulatorInput,actualEvent,matched,?_⟩
  intro i
  have raw : product.registers (mmaInstruction.destination i)=some (.real .f32 (d.result i)) := by
    rw [validMma.2.2.2.2.2.2]
    exact MachineState.MmaData.result_register d loadB (geometry p) thread mmaInstruction validMma.2.1 i
  exact (Scalar.real.inj (Option.some.inj (raw.symm.trans (result i)))).2

#print axioms actual_iteration_with_witness
end AmpereTiledMatmul.NativeFrame
