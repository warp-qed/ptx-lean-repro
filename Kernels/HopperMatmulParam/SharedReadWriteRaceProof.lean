import Kernels.HopperMatmulParam.SharedReadWriteComparableProof
import Common.Proof.Relations.ReadWriteRaceRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- No actual WGMMA shared read races with any actual writer of its byte.
Every byte that the dataRace predicate might select is checked, not merely
the target byte used to locate the source accesses. -/
theorem graph_shared_wgmma_read_write_not_racing
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat) (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,clock-3,0,0⟩)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (memoryOp : MemoryOperation SymbolicByte) (readAccess : MemoryAccess SymbolicByte)
    (readFound : (w.graph e).memory? read=some memoryOp) (selected : memoryOp.read=some readAccess)
    (write : Nat) (target : PhysicalByte) (readValue writeValue : SymbolicByte)
    (readPhysical : readAccess.atPhysical (memory p initial).layout target readValue)
    (written : (w.graph e).toByteGraph.writes write target writeValue)
    (allocation : target.allocation=6) :
    ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) read write := by
  have readData:=readOf
  obtain ⟨inputIssue,inputMemory,inputAsync,inputEffect,inputMemoryHere,inputKind,inputAttributes⟩:=readData
  obtain ⟨inputPoint,inputRecord,event,inputIssueHere,eventHere,identity⟩:=inputEffect
  obtain ⟨role,element,slot,inputValue,inside,input⟩:=graph_shared_wgmma_input_cover p profile initial
    a b pre e w constraints admitted complete thread source counter clock member operation operationPoint
      read readOf event eventHere memoryOp readAccess readFound selected target readValue readPhysical allocation
  obtain ⟨inputEvent,inputOp,inputFacet,inputHere,inputOrigin,inputFound,inputOwner,inputKind,
    inputAttributes,inputSelected,noWrites,inputSpace,inputBase,inputSize,inputValues⟩:=input
  have opEq:=Option.some.inj (inputFound.symm.trans readFound)
  subst inputOp
  obtain ⟨writeOp,writeFound,writeAccess,writeSelected,writePhysical⟩:=written
  obtain ⟨owner,space⟩:=graph_write_shared_space_of_byte p profile initial a b pre e w complete
    write writeOp writeAccess writeFound writeSelected target writeValue writePhysical allocation
  apply ByteGraph.readonly_no_race_of_comparable (w.graph e).toByteGraph
    (w.graph e).po (w.cause e) read write memoryOp readFound noWrites
  intro byte readValue writeValue reading writing
  have actualWriting:=writing
  obtain ⟨ro,rf,ra,rs,rp⟩:=reading
  obtain ⟨wo,wf,wa,ws,wp⟩:=writing
  have roEq:=Option.some.inj (rf.symm.trans readFound)
  have woEq:=Option.some.inj (wf.symm.trans writeFound)
  subst ro
  subst wo
  have raEq:=Option.some.inj (rs.symm.trans selected)
  have waEq:=Option.some.inj (ws.symm.trans writeSelected)
  subst ra
  subst wa
  have byteAllocation:=shared_write_allocation p initial writeAccess owner space byte writeValue wp
  exact graph_shared_read_write_comparable p profile initial a b pre e w constraints admitted
    complete producerSnapshot copies thread snapshot source counter clock member operation operationPoint
      read readOf memoryOp readAccess readFound selected write byte readValue writeValue rp actualWriting byteAllocation

#print axioms graph_shared_wgmma_read_write_not_racing
end HopperMatmulParam
