import Kernels.HopperMatmulParam.WgmmaSignatureOutputProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every WGMMA record in the one actual observed graph has this source's
signature. Boundary/observer events cannot fabricate a program issue. -/
theorem graph_wgmma_signature (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    n=0 ∧ record.accumulatorRegisters=[30,31,32,33] ∧ record.fragmentRegisters=[] := by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have eventHere:=(w.graph e).event_of_wgmma_issue id point n record found
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,threadMember⟩:=(e.execution.event_mem event).mp raw
  have signature:=complete_thread_signature p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  exact signature event threadMember point n record rfl

theorem graph_wgmma_register_index (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩))
    (register : Register) (protectedRegister : register∈record.protectedRegisters) :
    ∃ element : Fin 4,register=30+element.val := by
  obtain ⟨shape,accumulators,fragments⟩:=graph_wgmma_signature p profile initial matrixA matrixB pre e complete w id point n record found
  simp only [WgmmaIssueRecord.protectedRegisters,accumulators,fragments,List.append_nil,
    List.mem_cons,List.not_mem_nil,or_false] at protectedRegister
  rcases protectedRegister with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

/-- Default same-shape accumulator order is derived for any two actual
issues, rather than supplied as an application assumption. -/
theorem graph_default_accumulator_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (first last : Nat) (a b : ProgramPoint) (n m : WgmmaN)
    (firstRecord : WgmmaIssueRecord n) (lastRecord : WgmmaIssueRecord m)
    (firstHere : (w.graph e).wgmmaIssue? first=some (a,⟨n,firstRecord⟩))
    (lastHere : (w.graph e).wgmmaIssue? last=some (b,⟨m,lastRecord⟩))
    (register : Register) (firstRegister : register∈firstRecord.protectedRegisters)
    (lastRegister : register∈lastRecord.protectedRegisters) :
    ExecutionGraph.defaultWgmmaAccumulatorOrder firstRecord lastRecord register := by
  obtain ⟨firstShape,firstAccumulators,firstFragments⟩:=
    graph_wgmma_signature p profile initial matrixA matrixB pre e complete w first a n firstRecord firstHere
  obtain ⟨lastShape,lastAccumulators,lastFragments⟩:=
    graph_wgmma_signature p profile initial matrixA matrixB pre e complete w last b m lastRecord lastHere
  have firstMember : register∈firstRecord.accumulatorRegisters := by
    simpa only [WgmmaIssueRecord.protectedRegisters,firstFragments,List.append_nil] using firstRegister
  have lastMember : register∈lastRecord.accumulatorRegisters := by
    simpa only [WgmmaIssueRecord.protectedRegisters,lastFragments,List.append_nil] using lastRegister
  exact ⟨firstShape.trans lastShape.symm,firstMember,lastMember,
    by simp [firstFragments],by simp [lastFragments]⟩

#print axioms graph_wgmma_signature
#print axioms graph_wgmma_register_index
#print axioms graph_default_accumulator_order
end HopperMatmulParam
