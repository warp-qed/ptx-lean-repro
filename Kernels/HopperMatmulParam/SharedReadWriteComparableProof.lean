import Kernels.HopperMatmulParam.SharedWgmmaInputCoverProof
import Kernels.HopperMatmulParam.SharedPhysicalFacetProof
import Kernels.HopperMatmulParam.SharedWriteRaceProof
import Kernels.HopperMatmulParam.SourcePastWriteReadOrderProof
import Kernels.HopperMatmulParam.SourceFutureReadWriteOrderProof
import Common.Proof.Execution.Collectives.WgmmaInputFacetRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual WGMMA shared read and actual write touching its byte are
ordered: older/current copies publish before the read, and a later reuse
waits for that read's real completion before overwriting the stage. -/
theorem graph_shared_read_write_comparable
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
    (write : Nat) (byte : PhysicalByte) (readValue writeValue : SymbolicByte)
    (readPhysical : readAccess.atPhysical (memory p initial).layout byte readValue)
    (written : (w.graph e).toByteGraph.writes write byte writeValue)
    (allocation : byte.allocation=6) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  have readData:=readOf
  obtain ⟨inputIssue,inputMemory,inputAsync,inputEffect,inputMemoryHere,inputKind,inputAttributes⟩:=readData
  obtain ⟨inputPoint,inputRecord,event,inputIssueHere,eventHere,identity⟩:=inputEffect
  obtain ⟨role,element,slot,inputValue,inside,input⟩:=graph_shared_wgmma_input_cover p profile initial
    a b pre e w constraints admitted complete thread source counter clock member operation operationPoint
      read readOf event eventHere memoryOp readAccess readFound selected byte readValue readPhysical allocation
  have inputData:=input
  obtain ⟨inputEvent,inputOp,inputFacet,inputHere,inputOrigin,inputRest⟩:=inputData
  obtain ⟨readSpace,readBase,readSize,payloadValues⟩:=(w.graph e).wgmma_input_read_access
    _ slot _ .f16 inputValue read input memoryOp readAccess readFound selected
  have space : readAccess.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta := by
    change readAccess.footprint.space=.shared ((geometry p).threadId thread).cta at readSpace
    rw [readSpace,thread_cta p thread,thread_cta p (coord p 0)]
  have two : readAccess.footprint.size=2:=readSize
  have readRange:=shared_physical_facet p initial readAccess _ space readBase two byte readValue readPhysical
  have rawRange:=source_copy_raw_address_range p (stageIndex counter) role element inside
  dsimp only at rawRange
  have readLower : tileOffset (stageIndex counter) role ≤ byte.offset := by omega
  have readUpper : byte.offset < tileOffset (stageIndex counter) role+roleTransferBytes role := by omega
  obtain ⟨writeOp,writeFound,writeAccess,writeSelected,writePhysical⟩:=written
  obtain ⟨owner,writeSpace⟩:=graph_write_shared_space_of_byte p profile initial a b pre e w complete
    write writeOp writeAccess writeFound writeSelected byte writeValue writePhysical allocation
  have shared : SharedWriteSpace writeAccess.footprint.space := by rw [writeSpace];trivial
  obtain ⟨site,issue,writeElement,payload,siteMember,issueHere,effectOf,writeInside,
    payloadTwo,writeTwo,made,writeHere⟩:=graph_shared_write_actual_constructor
      p profile initial a b pre e w constraints admitted complete producerSnapshot copies
        write writeOp writeAccess writeFound writeSelected shared byte writeValue writePhysical allocation
  have writeRange:=source_copy_access_physical_range p initial (generationStage site.1) site.2.1
    writeElement writeInside payload payloadTwo writeAccess made byte writeValue writePhysical
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage site.1) site.2.1
    (stageIndex counter) role byte.offset writeRange.2.1 writeRange.2.2.1 readLower readUpper
  have writeEndpoint:=shared_access_canonical_endpoint p initial (coord p 0) _ payload writeAccess made byte writeValue writePhysical
  have sourceFacet : (w.graph e).accessesAddress write (sharedPhysicalAddress p byte) byte :=
    ⟨writeEndpoint.1,writeOp,writeAccess,writeFound,Or.inr writeSelected,writeEndpoint.2⟩
  have targetFacet : (w.graph e).accessesAddress read (sharedPhysicalAddress p byte) byte :=
    ⟨readRange.2.2.2.1,memoryOp,readAccess,readFound,Or.inl selected,readRange.2.2.2.2⟩
  have readProxy : (w.graph e).memoryProxy read .async :=
    ⟨inputMemory,inputMemoryHere,by rw [inputAttributes]⟩
  have writeMemory : (w.graph e).memory? write=some
      ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some writeAccess⟩ := by
    simp [ExecutionGraph.memory?,writeHere,Event.memory?]
  have writeProxy : (w.graph e).memoryProxy write .async:=⟨_,writeMemory,rfl⟩
  have hasMemory : ((w.graph e).memory? write).isSome := by rw [writeMemory];rfl
  have sameCTA : (w.graph e).sameCTA write read :=
    ⟨_,inputEvent,(geometry p).threadId (coord p 0),(geometry p).threadId thread,
      writeHere,inputHere,rfl,by rw [inputOrigin];rfl,
        by rw [thread_cta p (coord p 0),thread_cta p thread]⟩
  have reverseCTA : (w.graph e).sameCTA read write :=
    ⟨inputEvent,_,(geometry p).threadId thread,(geometry p).threadId (coord p 0),
      inputHere,writeHere,by rw [inputOrigin];rfl,rfl,
        by rw [thread_cta p thread,thread_cta p (coord p 0)]⟩
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,iteration,pc,running,cta⟩:=control
  have relation:=iteration.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have clockBound : (clock-3)+3=clock := by omega
  by_cases earlier : site.1 ≤ counter.toNat
  · exact Or.inl (source_past_copy_before_wgmma_read p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies site siteMember issue write issueHere effectOf hasMemory
        thread snapshot source counter clock member earlier operation read (clock-3) operationPoint clockBound
          readOf byte (sharedPhysicalAddress p byte) sourceFacet targetFacet writeProxy sameCTA)
  · obtain ⟨record,operationHere,aLayout,bLayout,format,transpose⟩:=
      source_thread_operation_stage_layout p profile initial e w constraints admitted complete
        thread source counter clock member operation operationPoint
    exact Or.inr (source_wgmma_read_before_future_copy p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies thread source counter clock member operation
        ⟨(geometry p).threadId thread,clock-3,0,0⟩ multiplySpec.n record operationHere rfl clockBound
          read readOf site siteMember sameStage (by omega) issue write issueHere effectOf hasMemory
            byte (sharedPhysicalAddress p byte) targetFacet sourceFacet readProxy writeProxy reverseCTA)

#print axioms graph_shared_read_write_comparable
end HopperMatmulParam
