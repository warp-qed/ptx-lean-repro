import Kernels.HopperMatmulParam.WitnessSourceNumericalSlotProof
import Kernels.HopperMatmulParam.WitnessCopyInventoryProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem input_read_of_actual_wgmma_issue
    (g : ExecutionGraph SymbolicByte) (operation issue read : Nat)
    (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n)
    (found : g.wgmmaIssue? operation=some (point,⟨multiplySpec.n,record⟩))
    (issued : g.wgmmaAsyncIssueOf operation issue)
    (slot : Nat) (address : BitVec 64) (value : ℝ)
    (input : g.wgmmaInputRead point slot address .f16 value read) :
    g.wgmmaReadOf operation read := by
  have issuedData := issued
  obtain ⟨actualPoint,n,actualRecord,issuePoint,issueRecord,operationFound,issueHere,
    owner,instruction,identity,completion⟩ := issuedData
  have pointEq := congrArg Prod.fst (Option.some.inj (operationFound.symm.trans found))
  dsimp only [Prod.fst] at pointEq
  rw [pointEq] at identity
  have inputData := input
  obtain ⟨event,memory,access,here,origin,memoryHere,memoryOwner,kind,attributes,rest⟩ := inputData
  have effect : g.asyncEffectOf issue read := by
    refine ⟨issuePoint,issueRecord,event,issueHere,here,?_⟩
    rw [origin]
    change some ⟨point.thread,point.instruction,0⟩=some issueRecord.identity
    rw [identity]
  exact ⟨issue,memory,issued,effect,memoryHere,kind,attributes⟩

/-- Full ValueAgreement for every shared read of the original concrete
candidate/RF/co. Initial input bytes, real WGMMA records, physical layouts,
completion protocols and causal intervals are all derived independently. -/
theorem matrix_memory_shared_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (read : Nat) (byte : PhysicalByte) (source : WriteSource) (value : SymbolicByte)
    (reading : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (shared : byte.allocation=6)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  let e := matrixObserved p profile initial a b pre
  let w := matrixMemoryWitness p profile initial a b pre
  let copies := matrixCopyInventory p profile initial a b pre w
  have admitted := kernel_admitted p profile initial
  have complete := matrix_observed_complete p profile initial a b pre
  have causal := matrix_source_causal_proof_facts p profile initial a b pre
  have inputs := matrix_source_initial_read_facts p profile initial a b pre w
  obtain ⟨operation,point,record,slot,event,found,slotBound,here,origin⟩ :=
    matrix_graph_shared_read_origin p profile initial a b pre w read byte value reading shared
  obtain ⟨thread,counter,clock,member,pointEq,aValues,bValues,before⟩ :=
    matrix_issue_source_numerical p profile initial a b pre w operation point record found
  rw [pointEq] at found origin
  change (w.graph e).wgmmaIssue? operation=some
    (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,record⟩) at found
  change event.origin=.asynchronous ((geometry p).threadId thread) (clock-3) 0 slot at origin
  let inventory := matrixSourceInventory p profile initial a b pre w thread
  obtain ⟨site,element,inside,inputValue,siteMember,currentTile,input,valueEq⟩ :=
    source_numerical_slot_input p profile initial a b pre e w causal admitted complete copies thread
      inventory counter clock member before operation record found aValues bValues read slot slotBound event here origin
  obtain ⟨producerSnapshot,producerRest⟩ := complete_raw_execution p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0))
  obtain ⟨snapshot,rest⟩ := complete_raw_execution p initial profile a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨write,tag,sameSite⟩ := current_copy_input_byte_writer_of_initial_reads
    p profile initial a b pre e w inputs admitted complete producerSnapshot copies thread
      (clock-3) read site siteMember element inside slot inputValue input valueEq byte value reading
  obtain ⟨issue,issued⟩ := causal.wgmma.groups.issued operation _ multiplySpec.n record found
  have readOf := input_read_of_actual_wgmma_issue (w.graph e) operation issue read _ record
    found issued slot _ inputValue input
  have operationPoint := (w.graph e).program_point_of_event operation _ _
    ((w.graph e).event_of_wgmma_issue operation _ multiplySpec.n record found) rfl
  have tagTile : tag.site.1=counter.toNat := by rw [sameSite];exact currentTile
  obtain ⟨visible,interval⟩ := source_current_copy_read_interval p profile initial a b pre e w causal
    admitted complete producerSnapshot copies thread snapshot inventory counter clock member operation operationPoint
      read readOf byte value value reading write tag tagTile
  have writing : (w.graph e).toByteGraph.writes write byte value :=
    ⟨tag.operation,tag.found,tag.access,tag.selected,tag.physical⟩
  have sourceEq := matrix_memory_source_of_current_interval p profile initial a b pre byte read write
    value source writing visible interval readsFrom
  rw [sourceEq]
  exact writing

#print axioms input_read_of_actual_wgmma_issue
#print axioms matrix_memory_shared_value
end HopperMatmulParam.Witness
