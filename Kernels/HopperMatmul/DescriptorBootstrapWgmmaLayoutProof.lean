import Kernels.HopperMatmul.DescriptorBootstrapWgmmaPointProof
import Kernels.HopperMatmul.WgmmaRecordOperandsProof
import Kernels.HopperMatmul.WgmmaPropertyOutputProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Uniform SOURCE metadata only. Operand values, incoming accumulators,
scale-d and results are not equated between participants. -/
def DiagnosticWgmmaLayout (stage : Fin 2) (n : WgmmaN) (record : WgmmaIssueRecord n) : Prop:=
  n=0 ∧ record.pc=39 ∧ record.format=.f16 ∧
  record.aStorage=.shared (tileDescriptor (aBufferStart stage)) false ∧
  record.bDescriptor=tileDescriptor (bBufferStart stage) ∧
  record.transposeB=false ∧ record.negateA=false ∧ record.negateB=false

theorem compute_diagnostic_wgmma_layout (stage : Fin 2) {thread : ThreadCoord (geometry params)}
    {O : Oracle} {entry : MachineState}
    (snapshot : ComputeSnapshot params thread O (BitVec.ofNat 32 stage.val) entry) (pc : entry.pc=24) :
    DiagnosticWgmmaLayout stage multiplySpec.n
      (snapshot.data.record (descriptorPrefix (BitVec.ofNat 32 stage.val) snapshot.waited 5)):=by
  have layout:=snapshot.record_layout
  have stageEq : stageIndex (BitVec.ofNat 32 stage.val)=stage:=by fin_cases stage <;> decide
  rw [stageEq] at layout
  exact ⟨rfl,(snapshot.input_control pc).1,layout.2.2.1,layout.1,layout.2.1,layout.2.2.2.1,rfl,rfl⟩

/-- Every actual record of this complete thread has its source iteration's
uniform descriptors/flags. This reuses the original event-property
preservation lemmas, including both complete source iterations. -/
theorem ThreadExecutionEvidence.wgmma_layout {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    WgmmaPropertyState (fun point n record=>∃ stage : Fin 2,
      point=diagnosticWgmmaPoint thread stage ∧ DiagnosticWgmmaLayout stage n record)
      (runState params profile thread O steps):=by
  let P : WgmmaIssueProperty:=fun point n record=>∃ stage : Fin 2,
    point=diagnosticWgmmaPoint thread stage ∧ DiagnosticWgmmaLayout stage n record
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread O steps complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have empty:=entry.source_wgmma_points steps complete
  rw [sameEntry] at empty
  have before : WgmmaPropertyState P trace.entry:=by
    intro event member point n record equal
    have pointMember : point∈sourceWgmmaPoints trace.entry.events:=
      List.mem_filterMap.mpr ⟨event,member,by simp [sourceWgmmaPoint?,equal]⟩
    rw [empty] at pointMember
    cases pointMember
  have first:=trace.first.issue_property before (by
    refine ⟨0,?_,compute_diagnostic_wgmma_layout 0 trace.first.computed trace.entryPC⟩
    change (⟨_,_,0,0⟩:ProgramPoint)=diagnosticWgmmaPoint thread 0
    rw [trace.wgmma_clocks.1]
    rfl)
  have second:=trace.second.issue_property first (by
    refine ⟨1,?_,compute_diagnostic_wgmma_layout 1 trace.second.computed trace.firstPC⟩
    change (⟨_,_,0,0⟩:ProgramPoint)=diagnosticWgmmaPoint thread 1
    rw [trace.wgmma_clocks.2]
    rfl)
  have address:=issue_property_of_events_equal trace.second.final
    (outputPrefix (threadWord params thread) params.c trace.second.final 9)
    (output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2 second
  have written:=trace.output.trace.issue_property address
  rw [trace.completedRun]
  exact issue_property_exit params thread trace.output.written written

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Record metadata is derived on the actual observed graph before any
collective or result protocol is assumed. -/
theorem investigation_wgmma_layout_data (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ (thread : ThreadCoord (geometry params)) (stage : Fin 2),
      point=diagnosticWgmmaPoint thread stage ∧ DiagnosticWgmmaLayout stage n record ∧
      (diagnosticWgmmaMatching (w.graph e)).generation id=stage.val:=by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have here:=(w.graph e).event_of_wgmma_issue id point n record found
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point member rfl
  obtain ⟨thread,threadMember⟩:=(e.execution.event_mem event).mp raw
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  have property : WgmmaPropertyState (fun point n record=>∃ stage : Fin 2,
      point=diagnosticWgmmaPoint thread stage ∧ DiagnosticWgmmaLayout stage n record)
      (e.execution.finalState thread):=by
    rw [same]
    exact trace.wgmma_layout
  obtain ⟨stage,pointEq,layout⟩:=property event threadMember point n record rfl
  have programHere : (w.graph e).programPoint id=some (diagnosticWgmmaPoint thread stage):=by
    simp [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint,←pointEq]
  exact ⟨thread,stage,pointEq,layout,diagnosticWgmmaMatching_at_point (w.graph e) id thread stage programHere⟩
end Actual

#print axioms compute_diagnostic_wgmma_layout
#print axioms ThreadExecutionEvidence.wgmma_layout
#print axioms investigation_wgmma_layout_data
end HopperMatmul.DescriptorBootstrap
