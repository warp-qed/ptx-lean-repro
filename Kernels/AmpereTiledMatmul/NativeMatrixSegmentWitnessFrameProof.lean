import Kernels.AmpereTiledMatmul.NativeMmaTileProductFrameProof
namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem matrix_segment_with_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=82) (hs : s.status=.running) :
    ∃ (sA sB next : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction)
      (d : MachineState.MmaData) (id : Nat) (group : Mma16816Group),
      runNative p profile thread larger (e.execution.oracle thread) (index+1)=sA ∧
      runNative p profile thread larger (e.execution.oracle thread) (index+2)=sB ∧
      runNative p profile thread larger (e.execution.oracle thread) (index+3)=next ∧
      dA.Valid s sA (geometry p) thread larger (e.execution.oracle thread) ∧
      dB.Valid sA sB (geometry p) thread larger (e.execution.oracle thread) ∧
      d.valid sB next (geometry p) thread (e.execution.oracle thread) mmaInstruction ∧
      d.a=dA.values ∧ d.b=dB.values ∧ CandidateConstraints e w ∧
      (w.graph e).mma16816? id=some
        (⟨(geometry p).threadId thread,sB.instruction,0,0⟩,d.record sB mmaInstruction) ∧
      (w.graph e).validMma16816Group w.mma id
        ⟨(geometry p).threadId thread,sB.instruction,0,0⟩ (d.record sB mmaInstruction) group ∧
      (∀ lane,(group.point lane).thread ∈ (geometry p).threads) ∧
      ∀ i : Fin 4,next.registers (mmaInstruction.destination i)=some
        (.real .f32 (mma16816Expected group.record ((geometry p).threadId thread).lane i)) := by
  have hexit : (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread)).status=
      .exited:=complete thread
  obtain ⟨sA,sB,dA,dB,runA,runB,validA,validB,regsA,regsB,pcB,instrB,statusB,queryB⟩:=
    two_actual_matrix_loads p larger profile thread (e.execution.oracle thread) (e.execution.steps thread)
      index hexit s hstart hpc hs
  have runningB : sB.status=.running:=statusB.trans hs
  have sourcePC : sB.pc=84:=by rw [pcB,hpc]
  obtain ⟨next,raw,runNext,rawValid,_,_,_,_,_⟩:=
    actual_mma_at_visit p larger profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (index+2) hexit sB runB sourcePC runningB
  have eval:=MachineState.evalMma16816_of_data sB next (geometry p) thread
    (e.execution.oracle thread) mmaInstruction raw rawValid
  obtain ⟨d,valid,id,actualEvent⟩:=
    MachineState.completed_run_mma_event e admitted complete thread (index+2) sB next mmaInstruction
      runB runningB (by change program[sB.pc]?=_;rw [sourcePC];exact mma_source_fetch) eval
      w.rf w.co w.sc
  obtain ⟨group,matched,launched,expected⟩:=
    ExecutionGraph.mma16816_result_from_actual_group (w.graph e) (geometry p) w.mma constraints.mma id
      ⟨(geometry p).threadId thread,sB.instruction,0,0⟩ (d.record sB mmaInstruction) actualEvent
  have result (i : Fin 4) : next.registers (mmaInstruction.destination i)=
      some (.real .f32 (mma16816Expected group.record ((geometry p).threadId thread).lane i)) := by
    rw [valid.2.2.2.2.2.2]
    exact (MachineState.MmaData.result_register d sB (geometry p) thread mmaInstruction valid.2.1 i).trans
      (congrArg (fun value=>some (Scalar.real .f32 value)) (expected i))
  have operands:=mma_reads_actual_loaded_operands p thread (e.execution.oracle thread) sB next dA dB d
    valid regsA regsB
  exact ⟨sA,sB,next,dA,dB,d,id,group,runA,runB,runNext,validA,validB,valid,
    operands.1,operands.2,constraints,actualEvent,matched,launched,result⟩

#print axioms matrix_segment_with_witness
end AmpereTiledMatmul.NativeFrame
