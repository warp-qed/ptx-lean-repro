import Common.Proof.Execution.Memory.MemoryEventInvariantRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules
import Common.Proof.Execution.Collectives.WgmmaAccessShapeRules
import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Collectives.TmaExecutionRules
import Common.Proof.Execution.Collectives.CpAsyncDataRules

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem invariant_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

private theorem load_facets_mapped (issuer : Participant) (attributes : MemoryAttributes)
    (access : MemoryAccess SymbolicByte) (layout : Layout)
    (mapped : access.footprint.allocated layout) :
    ∀ chosen,((MemoryOperation.mk issuer .load attributes (some access) none).read=some chosen ∨
      (MemoryOperation.mk issuer .load attributes (some access) none).write=some chosen) →
        chosen.footprint.allocated layout := by
  intro chosen facet
  rcases facet with reading | writing
  · have same:=Option.some.inj reading
    subst chosen
    exact mapped
  · cases writing

private theorem store_facets_mapped (issuer : Participant) (attributes : MemoryAttributes)
    (access : MemoryAccess SymbolicByte) (layout : Layout)
    (mapped : access.footprint.allocated layout) :
    ∀ chosen,((MemoryOperation.mk issuer .store attributes none (some access)).read=some chosen ∨
      (MemoryOperation.mk issuer .store attributes none (some access)).write=some chosen) →
        chosen.footprint.allocated layout := by
  intro chosen facet
  rcases facet with reading | writing
  · cases reading
  · have same:=Option.some.inj writing
    subst chosen
    exact mapped

theorem evalLdMatrix_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : LdMatrixInstruction)
    (success : s.evalLdMatrix geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨data,valid⟩:=evalLdMatrix_data_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (old | control) | component
  · exact prior event operation old selected
  · subst event;cases selected
  · obtain ⟨i,_,same⟩:=List.mem_map.mp component
    subst event
    cases selected
    obtain ⟨value,raw,_,_,made,_⟩:=ldMatrixDataAccess_provenance s geometry thread
      environment oracle spec data.values i (data.accesses i) (valid.accesses i)
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    apply load_facets_mapped
    exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.space _ _
      spec.format.bytes (data.accesses i) made

theorem readWgmmaA_memory_mapped
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    MemoryEventsWellFormedAndMapped environment.layout result.events := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,_,success⟩:=invariant_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event operation member selected
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,_,success⟩:=invariant_bind_success _ _ _ success
    obtain ⟨raw,_,success⟩:=invariant_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=invariant_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event operation member selected
    obtain ⟨i,_,same⟩:=List.mem_map.mp member
    subst event
    cases selected
    have made:=wgmmaSharedRead_actual_access environment (geometry.threadId thread) oracle _
      spec.format _ transpose _ _ (reads i).1 (reads i).2
        (traverseFin_success _ _ reads readValues i)
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    apply load_facets_mapped
    exact makeMemoryAccess_allocated environment (geometry.threadId thread) .sharedCTA _ _
      spec.format.bytes (reads i).1 made

theorem evalWgmma_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : WgmmaInstruction)
    (success : s.evalWgmma geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨data,valid⟩:=evalWgmma_data_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | control | issue) | aRead) | bRead
  · exact prior event operation old selected
  · subst event;cases selected
  · subst event;cases selected
  · exact readWgmmaA_memory_mapped s geometry thread environment oracle spec data.a
      valid.aInputs event operation aRead selected
  · obtain ⟨i,_,same⟩:=List.mem_map.mp bRead
    subst event
    cases selected
    have made:=wgmmaSharedRead_actual_access environment (geometry.threadId thread) oracle _
      spec.format _ spec.transposeB _ _ (data.b i).1 (data.b i).2 (valid.bReads i)
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    apply load_facets_mapped
    exact makeMemoryAccess_allocated environment (geometry.threadId thread) .sharedCTA _ _
      spec.format.bytes (data.b i).1 made

/-- This supplies an actual whole-event invariant dependency; it adds no
new async test program, visibility equation or completion/existence witness. -/
theorem evalTma2D_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstQuery,
    _,descriptorOK,effectsOK,frame,_⟩ :=
      evalTma2D_event_provenance s next geometry thread environment oracle spec success
  intro event operation member selected
  rw [frame] at member
  simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | ((firstIssue | descriptorIssue | descriptorEvent) | effect) | completion
  · exact prior event operation old selected
  · subst event;cases selected
  · subst event;cases selected
  · subst event
    obtain ⟨raw,access,_,made,equal⟩ :=
      tensorMapRead_event_provenance s geometry thread environment spec map descriptor descriptorOK
    rw [equal] at selected
    cases selected
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    apply load_facets_mapped
    exact makeMemoryAccess_allocated environment (geometry.threadId thread) .generic raw _ 64 access made
  · obtain ⟨element,payload,_,_,form⟩:=tma2DElements_memory_form s geometry thread
      environment oracle spec map x y destination query effects event operation effectsOK effect selected
    rcases form with ⟨raw,access,made,rfl⟩ | ⟨access,made,rfl⟩
    · refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
      apply load_facets_mapped
      exact makeMemoryAccess_allocated environment (geometry.threadId thread) .global raw payload
        payload.size access made
    · refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
      apply store_facets_mapped
      exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.destinationSpace
        _ payload payload.size access made
  · subst event;cases selected

theorem evalCpAsync_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (success : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,evidence,frame,_⟩ :=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec success
  have mappedWrite : write.footprint.allocated environment.layout := by
    rcases evidence with ⟨_,_,_,made⟩ | ⟨_,payload,access,_,_,_,_,made⟩
    all_goals
      exact makeMemoryAccess_allocated environment (geometry.threadId thread)
        .sharedCTA destination _ spec.size.bytes write made
  have mappedRead : ∀ access,read=some access → access.footprint.allocated environment.layout := by
    intro chosen reading
    rcases evidence with ⟨_,absent,_,_⟩ | ⟨positive,payload,access,_,made,present,_,_⟩
    · rw [absent] at reading;cases reading
    · have same:=Option.some.inj (present.symm.trans reading)
      subst chosen
      exact makeMemoryAccess_allocated environment (geometry.threadId thread)
        .global source payload spec.size.bytes access made
  intro event operation member selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | effect
  · exact prior event operation old selected
  · cases sourceRead : read with
    | none=>
      simp only [sourceRead,cpAsyncEvents,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at effect
      rcases effect with control | writing
      · subst event;cases selected
      · subst event;cases selected
        exact ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],
          store_facets_mapped _ _ _ _ mappedWrite⟩
    | some access=>
      simp only [sourceRead,cpAsyncEvents,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at effect
      rcases effect with control | reading | writing
      · subst event;cases selected
      · subst event;cases selected
        exact ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],
          load_facets_mapped _ _ _ _ (mappedRead access sourceRead)⟩
      · subst event;cases selected
        exact ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],
          store_facets_mapped _ _ _ _ mappedWrite⟩

#print axioms evalLdMatrix_preserves_memory_ready
#print axioms readWgmmaA_memory_mapped
#print axioms evalWgmma_preserves_memory_ready
#print axioms evalTma2D_preserves_memory_ready
#print axioms evalCpAsync_preserves_memory_ready
end PTX.Model.MachineState
