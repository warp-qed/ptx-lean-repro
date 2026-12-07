import Kernels.HopperMatmulParam.SharedReadWriteRaceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A byte both read by an actual source WGMMA input and written anywhere
in the same candidate must be shared. Immutable global/parameter inputs
cannot be confused with C or shared storage; observers cannot own the read. -/
theorem graph_wgmma_read_written_byte_is_shared
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (byte : PhysicalByte) (readValue : SymbolicByte)
    (reading : (w.graph e).toByteGraph.reads read byte readValue)
    (write : Nat) (writeValue : SymbolicByte)
    (writing : (w.graph e).toByteGraph.writes write byte writeValue) :
    byte.allocation=6 := by
  obtain ⟨memoryOp,memoryHere,access,selected,physical⟩:=reading
  change (w.graph e).memory? read=some memoryOp at memoryHere
  have allowed:=graph_write_allocation_of_original_pre p profile initial a b pre e admitted complete w
    write byte writeValue writing
  rcases graph_operation_regime p profile initial a b pre e complete w read memoryOp memoryHere with
    ⟨well,regime⟩ | ⟨site,inDomain,rfl,observerHere⟩
  · rcases regime with prefixAccess | ⟨readonly,store,written,space,size,aligned⟩
    · rcases prefixAccess access (Or.inl selected) with ⟨⟨owner,shared⟩,size,aligned⟩ | input
      · exact shared_write_allocation p initial access owner shared byte readValue physical
      · have excluded:=input byte readValue physical
        rcases allowed with output | shared
        · exact False.elim (excluded.1 output)
        · exact False.elim (excluded.2 shared)
    · rw [readonly] at selected
      cases selected
  · have data:=readOf
    obtain ⟨issue,op,async,effect,opHere,kind,attributes⟩:=data
    obtain ⟨actualPoint,actualRecord,event,issueHere,eventHere,identity⟩:=effect
    have actualIdentity:=(w.graph e).wgmma_read_identity operation point n record found read readOf event eventHere
    have same:=Option.some.inj (eventHere.symm.trans observerHere)
    rw [same] at actualIdentity
    cases actualIdentity

#print axioms graph_wgmma_read_written_byte_is_shared
end HopperMatmulParam
