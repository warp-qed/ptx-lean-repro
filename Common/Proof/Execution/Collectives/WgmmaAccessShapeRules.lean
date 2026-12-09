import Common.Proof.Execution.Collectives.WgmmaDataRules
import Common.Proof.Execution.Collectives.WgmmaSharedReadRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem accessShape_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩

/-- Shape of a real shared operand access, obtained from the interpreter's
existing allocation/alignment check. Oracle values and visibility stay arbitrary. -/
theorem wgmmaSharedRead_access_shape
    (environment : MemoryEnvironment) (issuer : ThreadId) (oracle : Oracle) (query : Nat)
    (format : FloatFormat) (descriptor : WgmmaDescriptor) (transpose : Bool) (mn k : Nat)
    (access : MemoryAccess SymbolicByte) (value : ℝ)
    (success : wgmmaSharedRead environment issuer oracle query format descriptor transpose mn k=.ok (access,value)) :
    access.footprint.space=.shared issuer.cta ∧
      access.footprint.size=format.bytes ∧ access.footprint.base.toNat%format.bytes=0:=by
  have made:=wgmmaSharedRead_actual_access environment issuer oracle query format descriptor transpose mn k access value success
  obtain ⟨address,resolved,space,base,size,payload,positive,rawAligned,aligned,rest⟩:=
    makeMemoryAccess_sound environment issuer .sharedCTA _ _ format.bytes access made
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  change some (MemorySpace.shared issuer.cta)=some address.space at projected
  exact ⟨space.trans (Option.some.inj projected).symm,size,by simpa only [base] using aligned⟩

/-- All emitted A-operand memory facets have the exact input element width.
Register A operands emit no accesses. This is not an input-value assertion. -/
theorem readWgmmaA_access_shape (state : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : state.readWgmmaA geometry thread environment oracle spec=.ok result)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈result.events) (memory : event.memory?=some operation) :
    operation.wellFormed ∧ operation.write=none ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
      access.footprint.space=.shared (geometry.threadId thread).cta ∧
        access.footprint.size=spec.format.bytes ∧ access.footprint.base.toNat%spec.format.bytes=0:=by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,reads,success⟩:=accessShape_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=accessShape_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=accessShape_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=accessShape_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    obtain ⟨index,_,equal⟩:=List.mem_map.mp member
    subst event
    cases memory
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed,MemoryAttributes.effectiveScope],rfl,?_⟩
    intro access selected
    rcases selected with selected | selected
    · cases selected
      exact wgmmaSharedRead_access_shape environment (geometry.threadId thread) oracle _ spec.format _ transpose _ _
        (reads index).1 (reads index).2 (traverseFin_success _ _ reads readValues index)
    · cases selected

/-- Every new memory event of the actual WGMMA evaluator is a read with
checked element shape. Existing events are retained separately. -/
theorem WgmmaData.memory_access_shape {spec : WgmmaInstruction} (data : WgmmaData spec)
    (state next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid state next geometry thread environment oracle)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈next.events) (memory : event.memory?=some operation) :
    event∈state.events ∨ (operation.wellFormed ∧ operation.write=none ∧
      ∀ access,(operation.read=some access ∨ operation.write=some access) →
        access.footprint.space=.shared (geometry.threadId thread).cta ∧
        access.footprint.size=spec.format.bytes ∧ access.footprint.base.toNat%spec.format.bytes=0):=by
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | operationEvent | issue) | aRead) | bRead
  · exact Or.inl old
  · subst event;cases memory
  · subst event;cases memory
  · exact Or.inr (readWgmmaA_access_shape state geometry thread environment oracle spec data.a
      valid.aInputs event operation aRead memory)
  · obtain ⟨index,_,equal⟩:=List.mem_map.mp bRead
    subst event
    cases memory
    refine Or.inr ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed,MemoryAttributes.effectiveScope],rfl,?_⟩
    intro access selected
    rcases selected with selected | selected
    · cases selected
      exact wgmmaSharedRead_access_shape environment (geometry.threadId thread) oracle _ spec.format _ spec.transposeB _ _
        (data.b index).1 (data.b index).2 (valid.bReads index)
    · cases selected

#print axioms wgmmaSharedRead_access_shape
#print axioms readWgmmaA_access_shape
#print axioms WgmmaData.memory_access_shape
end PTX.Model.MachineState
