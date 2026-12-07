import Kernels.HopperMatmulParam.SourceCopyElementValueProof
import Kernels.HopperMatmulParam.SourceCurrentReadValueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual WGMMA operands equal the original matrix value copied for the
current source tile. The auxiliary untainted premise is discharged by the
already-derived actual-group theorem, not by strengthening kernel Pre. -/
theorem source_current_copy_real_value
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
    (untainted : ∀ byte,(w.graph e).toByteGraph.readsByte read byte →
      ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte)
    (site : SourceCopySite)
    (siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log)
    (currentTile : site.1=counter.toNat)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1)
    (slot : Nat) (value : ℝ)
    (input : (w.graph e).wgmmaInputRead ⟨(geometry p).threadId thread,clock-3,0,0⟩ slot
      ((inputMap p site.2.1).sharedByte (BitVec.ofNat 64
        (tileOffset (generationStage site.1) site.2.1)) element) .f16 value read) :
    value=copyMatrixValue p a b site
      (source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember) element inside := by
  have matrixWrites:=source_copy_matrix_writes p profile initial a b pre e w constraints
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
  have represented : RepresentsReal .f16 (realBytes .f16 value)
      (copyMatrixValue p a b site matrixWrites.bound element inside) := by
    intro i
    let wi : Fin writeAccess.footprint.size:=i.cast writeSize.symm
    let ri : Fin readAccess.footprint.size:=i.cast readSize.symm
    obtain ⟨byte,layout⟩:=Option.isSome_iff_exists.mp (allocated wi)
    have sameAddress : readAccess.footprint.byteAt ri=writeAccess.footprint.byteAt wi := by
      simp [Footprint.byteAt,ri,wi,readSpace,readBase,writeSpace,writeBase,thread_cta,address,Fin.cast]
    have writePhysical : writeAccess.atPhysical (memory p initial).layout byte (writeAccess.payload wi):=
      ⟨writeAccess.footprint.byteAt wi,writeAccess.atAddress_byteAt wi,layout⟩
    have readPhysical : readAccess.atPhysical (memory p initial).layout byte (readAccess.payload ri):=
      ⟨readAccess.footprint.byteAt ri,readAccess.atAddress_byteAt ri,by rw [sameAddress];exact layout⟩
    have reading : (w.graph e).toByteGraph.reads read byte (readAccess.payload ri):=
      ⟨readOp,readMemory,readAccess,readSelected,readPhysical⟩
    let tag : TaggedSharedWrite copies write byte (writeAccess.payload wi):=
      ⟨site,issue,element,payload,writeAccess,writeOp,siteMember,issueHere,effect,inside,two,
        writeSize,writeMemory,rfl,writePhysical,made,graphHere⟩
    have valueEq:=(source_current_copy_read_value p profile initial a b pre e w constraints admitted
      complete producerSnapshot copies thread snapshot source counter clock member operation operationPoint
        read readOf byte (readAccess.payload ri) (writeAccess.payload wi) reading
          (untainted byte ⟨_,reading⟩) write tag currentTile).2
    have readValue:=readValues i
    have writeValue:=writeValues wi
    change readAccess.payload ri=realBytes .f16 value i at readValue
    have castEq : wi.cast writeSize=i := by apply Fin.ext;rfl
    exact readValue.symm.trans (valueEq.trans (writeValue.trans
      (congrArg (realBytes .f16 (copyMatrixValue p a b site matrixWrites.bound element inside)) castEq)))
  exact represented_real_unique .f16 (realBytes .f16 value) value _ (fun _=>rfl) represented

#print axioms source_current_copy_real_value
end HopperMatmulParam
