import Kernels.HopperMatmulParam.SourceCopyInitialReadReuseProof
import Kernels.HopperMatmulParam.SourceCopyElementValueProof
import Kernels.HopperMatmulParam.SourceCurrentReadIntervalProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- An actual input read with the selected matrix operand has an actual
same-byte current-copy writer. Uses original makers and physical layouts;
it assumes no global ValueAgreement or read-source choice. -/
theorem current_copy_input_byte_writer_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (clock : Nat)
    (read : Nat) (site : SourceCopySite)
    (siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1)
    (slot : Nat) (value : ℝ)
    (input : (w.graph e).wgmmaInputRead ⟨(geometry p).threadId thread,clock,0,0⟩ slot
      ((inputMap p site.2.1).sharedByte (BitVec.ofNat 64
        (tileOffset (generationStage site.1) site.2.1)) element) .f16 value read)
    (valueEq : value=copyMatrixValue p a b site
      (source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember) element inside) :
    ∀ byte readValue,(w.graph e).toByteGraph.reads read byte readValue →
      ∃ write,∃ tag : TaggedSharedWrite copies write byte readValue,tag.site=site := by
  have matrixWrites:=source_copy_matrix_writes_of_initial_reads p profile initial a b pre e w facts
    admitted complete producerSnapshot copies site siteMember
  obtain ⟨payload,writeAccess,writeSize,two,made,writeMember,writeValues⟩:=
    matrixWrites.element_values element inside
  obtain ⟨issue,issueHere⟩:=source_copy_issue_exists p profile initial e w copies site siteMember
  let writeOp : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some writeAccess⟩
  let writeEvent : Event SymbolicByte:=
    ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),.memory writeOp⟩
  have raw : writeEvent∈e.execution.events:=(e.execution.event_mem _).mpr ⟨coord p 0,writeMember⟩
  have observed : writeEvent∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨write,writeHere⟩:=List.mem_iff_getElem?.mp observed
  have graphHere : (w.graph e).event? write=some writeEvent:=writeHere
  have writeMemory : (w.graph e).memory? write=some writeOp := by
    simp [ExecutionGraph.memory?,graphHere,writeEvent,Event.memory?]
  have effect : (w.graph e).asyncEffectOf issue write := by
    refine ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
      ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
        .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
          (roleTransferBytes site.2.1)⟩,writeEvent,?_,graphHere,rfl⟩
    simp only [ExecutionGraph.asyncIssue?,issueHere,SourceCopySite.event,sourceCopyIssueAt]
  let address:=(inputMap p site.2.1).sharedByte
    (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) element
  have range:=source_copy_raw_address_range p (generationStage site.1) site.2.1 element inside
  have bufferRange:=tile_buffer_ranges (generationStage site.1) site.2.1
  change tileOffset (generationStage site.1) site.2.1 ≤ address.toNat ∧
    address.toNat+2 ≤ tileOffset (generationStage site.1) site.2.1+roleTransferBytes site.2.1 ∧
      address.toNat%2=0 at range
  obtain ⟨resolved,resolution,writeSpace,writeBase,sizeEq,payloadEq,alignment,rawAlignment,
    resolvedAlignment,footprintMatch,allocated⟩:=MachineState.makeMemoryAccess_sound
      (memory p initial) ((geometry p).threadId (coord p 0)) .sharedCTA address payload payload.size writeAccess made
  rw [shared_small_address_resolves p initial (coord p 0) address (by omega)] at resolution
  have resolvedEq:=Option.some.inj resolution
  subst resolved
  have inputData:=input
  obtain ⟨readEvent,readOp,readAccess,readHere,readOrigin,readMemory,readOwner,readKind,
    readAttributes,readSelected,readWrite,readSpace,readBase,readSize,readValues⟩:=inputData

  intro byte readValue reading
  obtain ⟨actualOp,actualFound,actualAccess,actualSelected,physical⟩ := reading
  have opEq := Option.some.inj (actualFound.symm.trans readMemory)
  subst actualOp
  have accessEq := Option.some.inj (actualSelected.symm.trans readSelected)
  subst actualAccess
  obtain ⟨ri,layout,readByte⟩ := (readAccess.atPhysical_iff_index (memory p initial).layout byte readValue).mp physical
  let i : Fin 2 := ri.cast readSize
  let wi : Fin writeAccess.footprint.size := i.cast writeSize.symm
  have sameAddress : readAccess.footprint.byteAt ri=writeAccess.footprint.byteAt wi := by
    simp [Footprint.byteAt,wi,i,readSpace,readBase,writeSpace,writeBase,thread_cta,address,Fin.cast]
  have writePhysical : writeAccess.atPhysical (memory p initial).layout byte (writeAccess.payload wi) :=
    ⟨writeAccess.footprint.byteAt wi,writeAccess.atAddress_byteAt wi,by rw [←sameAddress];exact layout⟩
  have payloadEq : writeAccess.payload wi=readAccess.payload ri := by
    have rv := readValues i
    change readAccess.payload (i.cast readSize.symm)=realBytes .f16 value i at rv
    have riEq : i.cast readSize.symm=ri := by apply Fin.ext;rfl
    rw [riEq] at rv
    have wv := writeValues wi
    have castEq : wi.cast writeSize=i := by apply Fin.ext;rfl
    have transported := wv.trans
      (congrArg (realBytes .f16 (copyMatrixValue p a b site matrixWrites.bound element inside)) castEq)
    have changed := transported.trans (congrArg (fun x=>realBytes .f16 x i) valueEq.symm)
    exact changed.trans rv.symm
  have writtenValue : writeAccess.payload wi=readValue := payloadEq.trans readByte
  have actualPhysical : writeAccess.atPhysical (memory p initial).layout byte readValue := by
    rw [←writtenValue]
    exact writePhysical
  exact ⟨write,⟨site,issue,element,payload,writeAccess,writeOp,siteMember,issueHere,effect,inside,two,
    writeSize,writeMemory,rfl,actualPhysical,made,graphHere⟩,rfl⟩

#print axioms current_copy_input_byte_writer_of_initial_reads
end HopperMatmulParam
