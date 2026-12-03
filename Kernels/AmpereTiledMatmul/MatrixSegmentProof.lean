import Kernels.AmpereTiledMatmul.MmaOperandProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Each actual dynamic matrix segment uses the same unified graph/witness as
the surrounding completed candidate. No expected matrix operands are supplied
to the interpreter or to the consistency witness. -/
theorem consistent_actual_matrix_segment (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=82) (hs : s.status=.running) :
    ∃ (sA sB next : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction)
      (d : MachineState.MmaData) (w : ConsistencyWitness) (id : Nat) (group : Mma16816Group),
      runState p profile thread (e.execution.oracle thread) (index+1)=sA ∧
      runState p profile thread (e.execution.oracle thread) (index+2)=sB ∧
      runState p profile thread (e.execution.oracle thread) (index+3)=next ∧
      dA.Valid s sA (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      dB.Valid sA sB (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      d.valid sB next (geometry p) thread (e.execution.oracle thread) mmaInstruction ∧
      d.a=dA.values ∧ d.b=dB.values ∧ CandidateConstraints e w ∧
      (w.graph e).mma16816? id=some
        (⟨(geometry p).threadId thread,sB.instruction,0,0⟩,d.record sB mmaInstruction) ∧
      (w.graph e).validMma16816Group w.mma id
        ⟨(geometry p).threadId thread,sB.instruction,0,0⟩ (d.record sB mmaInstruction) group ∧
      (∀ lane,(group.point lane).thread ∈ (geometry p).threads) ∧
      ∀ i : Fin 4,next.registers (mmaInstruction.destination i)=some
        (.real .f32 (mma16816Expected group.record ((geometry p).threadId thread).lane i)) := by
  have hexit : (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).status=
      .exited:=complete thread
  obtain ⟨sA,sB,dA,dB,runA,runB,validA,validB,regsA,regsB,pcB,instrB,statusB,queryB⟩:=
    two_actual_matrix_loads p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      index hexit s hstart hpc hs
  have runningB : sB.status=.running:=statusB.trans hs
  have sourcePC : sB.pc=84:=by rw [pcB,hpc]
  obtain ⟨next,raw,runNext,rawValid,_,_,_,_,_⟩:=
    actual_mma_at_visit p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (index+2) hexit sB runB sourcePC runningB
  have eval:=MachineState.evalMma16816_of_data sB next (geometry p) thread
    (e.execution.oracle thread) mmaInstruction raw rawValid
  obtain ⟨w,d,id,group,constraints,valid,actualEvent,matched,launched,result⟩:=
    MachineState.consistent_completed_run_mma_result e consistent complete thread (index+2) sB next mmaInstruction
      runB runningB (by change program[sB.pc]?=_;rw [sourcePC];exact mma_source_fetch) eval
  have operands:=mma_reads_actual_loaded_operands p thread (e.execution.oracle thread) sB next dA dB d
    valid regsA regsB
  exact ⟨sA,sB,next,dA,dB,d,w,id,group,runA,runB,runNext,validA,validB,valid,
    operands.1,operands.2,constraints,actualEvent,matched,launched,result⟩

#print axioms consistent_actual_matrix_segment
end AmpereTiledMatmul
