import Kernels.HopperMatmulParam.SharedReadCausalProtocolReuseProof
import Kernels.HopperMatmulParam.SharedPhysicalValueProof
import Kernels.HopperMatmulParam.WitnessMemoryReadSourceIntervalProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable {p : Params} {profile : MachineProfile} {initial : InitialMemory}
  {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
  {copies : SourceCopyInventory p profile initial e w}
  {first last : Nat} {byte : PhysicalByte} {firstValue lastValue : SymbolicByte}

theorem TaggedSharedWrite.eq_of_same_tile_from_slots
    (left : TaggedSharedWrite copies first byte firstValue)
    (right : TaggedSharedWrite copies last byte lastValue)
    (pre : Pre p initial a b) (slots : (w.graph e).uniqueAsyncOrigins)
    (sameTile : left.site.1=right.site.1) : first=last := by
  have l:=left.physical_range
  have r:=right.physical_range
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage left.site.1) left.site.2.1
    (generationStage right.site.1) right.site.2.1 byte.offset l.2.1 l.2.2 r.2.1 r.2.2
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices copies.log copies.trace
    pre.atLeastTwoSlices (pre_slice_bound p initial a b pre) left.site right.site left.member right.member
      (Prod.ext sameTile sameRole)
  have rightMade:=right.made
  have rightHere:=right.here
  have rightInside:=right.inside
  rw [←sameSite] at rightMade rightHere rightInside
  exact same_copy_shared_accesses_identical p profile initial e w slots left.site first last
    left.element right.element left.payload right.payload left.access right.access left.payloadTwo
      right.payloadTwo left.inside rightInside left.made rightMade left.here rightHere
        byte firstValue lastValue left.physical right.physical

theorem TaggedSharedWrite.before_of_causal_facts
    (left : TaggedSharedWrite copies first byte firstValue)
    (right : TaggedSharedWrite copies last byte lastValue)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (ordered : left.site.1 < right.site.1) : w.cause e byte first last := by
  have l:=left.physical_range
  have r:=right.physical_range
  obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage left.site.1) left.site.2.1
    (generationStage right.site.1) right.site.2.1 byte.offset l.2.1 l.2.2 r.2.1 r.2.2
  have memory : ((w.graph e).memory? first).isSome := by rw [left.found];rfl
  have sameCTA : (w.graph e).sameCTA first last :=
    ⟨_,_,(geometry p).threadId (coord p 0),(geometry p).threadId (coord p 0),
      left.here,right.here,rfl,rfl,rfl⟩
  exact source_ordered_copy_effects_cause_of_causal_facts p profile initial a b pre e w constraints admitted complete
    snapshot copies left.site right.site left.member right.member sameStage ordered left.issue right.issue
      first last left.issueHere right.issueHere left.effect memory right.data_order byte
        (sharedPhysicalAddress p byte) left.endpoint right.endpoint left.proxy right.proxy sameCTA
end
theorem source_current_copy_read_interval
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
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
    (byte : PhysicalByte) (readValue writtenValue : SymbolicByte)
    (reading : (w.graph e).toByteGraph.reads read byte readValue)
    (write : Nat) (current : TaggedSharedWrite copies write byte writtenValue)
    (currentTile : current.site.1=counter.toNat) :
    w.cause e byte write read ∧
      (∀ other value,(w.graph e).toByteGraph.writes other byte value →
        other=write ∨ w.cause e byte other write ∨ w.cause e byte read other) := by
  have actualReading:=reading
  obtain ⟨readOp,readFound,readAccess,selected,readPhysical⟩:=reading
  change (w.graph e).memory? read=some readOp at readFound
  have allocation:=current.physical_range.1
  have readData:=readOf
  obtain ⟨inputIssue,inputMemory,inputAsync,inputEffect,inputMemoryHere,inputKind,inputAttributes⟩:=readData
  obtain ⟨inputPoint,inputRecord,event,inputIssueHere,eventHere,identity⟩:=inputEffect
  obtain ⟨role,element,slot,inputValue,inside,input⟩:=graph_shared_wgmma_input_cover_of_causal_facts p profile initial
    a b pre e w constraints admitted complete thread source counter clock member operation operationPoint
      read readOf event eventHere readOp readAccess readFound selected byte readValue readPhysical allocation
  have inputData:=input
  obtain ⟨inputEvent,inputOp,inputFacet,inputHere,inputOrigin,inputRest⟩:=inputData
  obtain ⟨readSpace,readBase,readSize,payloadValues⟩:=(w.graph e).wgmma_input_read_access
    _ slot _ .f16 inputValue read input readOp readAccess readFound selected
  have space : readAccess.footprint.space=.shared ((geometry p).threadId (coord p 0)).cta := by
    change readAccess.footprint.space=.shared ((geometry p).threadId thread).cta at readSpace
    rw [readSpace,thread_cta p thread,thread_cta p (coord p 0)]
  have two : readAccess.footprint.size=2:=readSize
  have readRange:=shared_physical_facet p initial readAccess _ space readBase two byte readValue readPhysical
  have readFacet : (w.graph e).accessesAddress read (sharedPhysicalAddress p byte) byte :=
    ⟨readRange.2.2.2.1,readOp,readAccess,readFound,Or.inl selected,readRange.2.2.2.2⟩
  have readProxy : (w.graph e).memoryProxy read .async :=
    ⟨inputMemory,inputMemoryHere,by rw [inputAttributes]⟩
  have currentHas : ((w.graph e).memory? write).isSome := by rw [current.found];rfl
  have currentCTA : (w.graph e).sameCTA write read :=
    ⟨_,inputEvent,(geometry p).threadId (coord p 0),(geometry p).threadId thread,
      current.here,inputHere,rfl,by rw [inputOrigin];rfl,
        by rw [thread_cta p (coord p 0),thread_cta p thread]⟩
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,iteration,pc,running,cta⟩:=control
  have relation:=iteration.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have clockBound : (clock-3)+3=clock := by omega
  have visible:=source_past_copy_before_wgmma_read_of_causal_facts p profile initial a b pre e w constraints admitted
    complete producerSnapshot copies current.site current.member current.issue write current.issueHere
      current.effect currentHas thread snapshot source counter clock member (by rw [currentTile])
        operation read (clock-3) operationPoint clockBound readOf byte (sharedPhysicalAddress p byte)
          current.endpoint readFacet current.proxy currentCTA
  obtain ⟨record,operationHere,aLayout,bLayout,format,transpose⟩:=
    source_thread_operation_stage_layout_of_causal_facts p profile initial e w constraints admitted complete
      thread source counter clock member operation operationPoint
  have bounded : ∀ other value,(w.graph e).toByteGraph.writes other byte value →
      other=write ∨ w.cause e byte other write ∨ w.cause e byte read other := by
    intro other value actualWrite
    obtain ⟨tag⟩:=graph_tagged_shared_access p profile initial a b pre e w admitted complete
      producerSnapshot copies other byte value actualWrite allocation
    rcases lt_trichotomy tag.site.1 current.site.1 with earlier | same | later
    · exact Or.inr (Or.inl (tag.before_of_causal_facts current a b pre constraints admitted complete producerSnapshot earlier))
    · exact Or.inl (tag.eq_of_same_tile_from_slots current pre
        (graph_source_unique_async_origins p profile initial a b pre e complete w) same)
    · have left:=tag.physical_range
      have right:=current.physical_range
      obtain ⟨sameStage,sameRole⟩:=tile_buffer_overlap_equal (generationStage tag.site.1) tag.site.2.1
        (generationStage current.site.1) current.site.2.1 byte.offset left.2.1 left.2.2 right.2.1 right.2.2
      have currentStage : generationStage current.site.1=stageIndex counter := by
        apply Fin.ext
        change current.site.1%2=counter.toNat%2
        rw [currentTile]
      have futureStage:=sameStage.trans currentStage
      have sameCTA : (w.graph e).sameCTA read other :=
        ⟨inputEvent,_,(geometry p).threadId thread,(geometry p).threadId (coord p 0),
          inputHere,tag.here,by rw [inputOrigin];rfl,rfl,
            by rw [thread_cta p thread,thread_cta p (coord p 0)]⟩
      have hasMemory : ((w.graph e).memory? other).isSome := by rw [tag.found];rfl
      exact Or.inr (Or.inr (source_wgmma_read_before_future_copy_of_causal_facts p profile initial a b pre e w
        constraints admitted complete producerSnapshot copies thread source counter clock member operation
          ⟨(geometry p).threadId thread,clock-3,0,0⟩ multiplySpec.n record operationHere rfl clockBound
            read readOf tag.site tag.member futureStage (by omega) tag.issue other tag.issueHere tag.effect
              hasMemory byte (sharedPhysicalAddress p byte) readFacet tag.endpoint readProxy tag.proxy sameCTA))
  exact ⟨visible,bounded⟩

#print axioms source_current_copy_read_interval
end HopperMatmulParam
