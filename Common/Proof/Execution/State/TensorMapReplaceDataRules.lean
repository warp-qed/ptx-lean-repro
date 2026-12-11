import Common.PTX.Semantics.TensorMapReplace
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.MachineState

private theorem replace_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

private theorem replace_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl

private theorem replace_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

/-- Field replacement changes exactly the specified semantic field. It does
not assume the new global pointer is a valid TMA address. -/
theorem TensorMapReplaceData.updated_fields (data : TensorMapReplaceData) :
    data.updated.base=data.newBase ∧
    data.updated.element=data.old.element ∧
    data.updated.width=data.old.width ∧ data.updated.height=data.old.height ∧
    data.updated.pitch=data.old.pitch ∧ data.updated.boxWidth=data.old.boxWidth ∧
    data.updated.boxHeight=data.old.boxHeight ∧ data.updated.stepY=data.old.stepY ∧
    data.updated.swizzle=data.old.swizzle := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem TensorMapReplaceData.not_atomic (data : TensorMapReplaceData) (thread : ThreadId) :
    ¬(data.operation thread).isRMW := by
  simp [TensorMapReplaceData.operation,MemoryOperation.isRMW]

structure TensorMapReplaceData.Valid (data : TensorMapReplaceData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction) : Prop where
  sourceSpace : tensorMapReplaceSpace spec.space=true
  address : s.memoryPointer geometry thread spec.address=.ok data.raw
  replacement : (s.operand geometry thread spec.newBase >>= bits 64)=.ok data.newBase
  oldValue : readTensorMap2D oracle s.query=.ok data.old
  read : makeMemoryAccess environment (geometry.threadId thread) spec.space data.raw
    (tensorMapObjectBytes data.old)=.ok data.read
  destination : tensorMapReplaceDestination (geometry.threadId thread) data.read.footprint.space=true
  writable : checkEntryParameterWrite environment (geometry.threadId thread) data.read.footprint=.ok ()
  write : makeMemoryAccess environment (geometry.threadId thread) spec.space data.raw
    (tensorMapObjectBytes data.updated)=.ok data.write
  wellFormed : (data.operation (geometry.threadId thread)).wellFormed

attribute [local irreducible] checkEntryParameterWrite

theorem prepareTensorMapReplace_data_provenance (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction) (data : TensorMapReplaceData)
    (success : s.prepareTensorMapReplace geometry thread environment oracle spec=.ok data) :
    data.Valid s geometry thread environment oracle spec := by
  classical
  unfold prepareTensorMapReplace at success
  split at success
  · cases success
  · rename_i space
    obtain ⟨raw,address,success⟩:=replace_bind_success _ _ _ success
    obtain ⟨operand,value,success⟩:=replace_bind_success _ _ _ success
    obtain ⟨base,bitsValue,success⟩:=replace_bind_success _ _ _ success
    obtain ⟨old,oldValue,success⟩:=replace_bind_success _ _ _ success
    obtain ⟨read,readValue,success⟩:=replace_bind_success _ _ _ success
    split at success
    · cases success
    · rename_i destination
      obtain ⟨checked,writable,success⟩:=replace_bind_success _ _ _ success
      cases checked
      obtain ⟨write,writeValue,success⟩:=replace_bind_success _ _ _ success
      dsimp only at success
      split at success
      · rename_i wellFormed
        cases success
        refine ⟨?_,address,?_,oldValue,readValue,?_,writable,writeValue,wellFormed⟩
        · simpa using space
        · simp only [value,bind,Except.bind];exact bitsValue
        · simpa using destination
      · cases success

/-- Exact successful state/event frame, with no output or consistency premise. -/
theorem evalTensorMapReplace_data_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next) :
    ∃ data : TensorMapReplaceData, data.Valid s geometry thread environment oracle spec ∧
      next={ (s.emitMemory geometry thread (data.operation (geometry.threadId thread))).advance
        with query:=s.query+1 } := by
  unfold evalTensorMapReplace at success
  obtain ⟨data,prepared,success⟩:=replace_bind_success _ _ _ success
  exact ⟨data,prepareTensorMapReplace_data_provenance s geometry thread environment oracle spec data prepared,
    (Except.ok.inj success).symm⟩

/-- Every successful prepared update has the actual declared operands,
old Oracle object and both allocation-checked byte payloads. -/
theorem prepareTensorMapReplace_of_data (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction) (data : TensorMapReplaceData)
    (valid : data.Valid s geometry thread environment oracle spec) :
    s.prepareTensorMapReplace geometry thread environment oracle spec=.ok data := by
  classical
  obtain ⟨space,address,replacement,old,read,destination,writable,write,well⟩:=valid
  have operand : (do
      let value ← s.operand geometry thread spec.newBase
      bits 64 value)=.ok data.newBase := replacement
  simp only [TensorMapReplaceData.updated] at write
  unfold prepareTensorMapReplace
  simp only [space,Bool.not_true,Bool.false_eq_true,reduceIte,address,bind,Except.bind]
  cases value : s.operand geometry thread spec.newBase with
  | error fault=>simp [value,bind,Except.bind] at operand
  | ok actual=>
    have hb : bits 64 actual=.ok data.newBase := by
      simpa only [value,bind,Except.bind] using operand
    simp only [hb,old,read,destination,Bool.not_true,Bool.false_eq_true,
      reduceIte,writable,write,bind,Except.bind]
    simp only [well,reduceIte,pure,Except.pure]

/-- The exact128B opaque objects are retained in the actual read/write
access payloads. This is a semantic representation, not native binary encoding. -/
theorem TensorMapReplaceData.Valid.payloads (data : TensorMapReplaceData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : TensorMapReplaceInstruction)
    (valid : data.Valid s geometry thread environment oracle spec) :
    ∃ readSize : data.read.footprint.size=128, ∃ writeSize : data.write.footprint.size=128,
      (∀ i,data.read.payload i=.tensorMapFragment data.old (i.cast readSize)) ∧
      (∀ i,data.write.payload i=.tensorMapFragment data.updated (i.cast writeSize)) ∧
      data.read.footprint.completelyOverlap data.write.footprint ∧
      data.raw.toNat % 128=0 ∧ data.read.footprint.base.toNat % 128=0 := by
  obtain ⟨address,_,space,base,size,payload,positive,rawAligned,aligned,_⟩:=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.space data.raw
      (tensorMapObjectBytes data.old) 128 data.read valid.read
  obtain ⟨writeAddress,_,_,_,writeSize,writePayload,_⟩:=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.space data.raw
      (tensorMapObjectBytes data.updated) 128 data.write valid.write
  refine ⟨size,writeSize,?_,?_,?_,rawAligned,by simpa only [base] using aligned⟩
  · intro i
    exact data.read.payload_apply_of_heq _ size payload i
  · intro i
    exact data.write.payload_apply_of_heq _ writeSize writePayload i
  · exact MemoryOperation.wellFormed_read_write_interval
      (data.operation (geometry.threadId thread)) valid.wellFormed data.read data.write rfl rfl

/-- Fixed state is preserved; exactly one ordinary-memory query and one
dynamic instruction are consumed, and one real memory event is appended. -/
theorem evalTensorMapReplace_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction)
    (success : s.evalTensorMapReplace geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.query=s.query+1 ∧
    next.registers=s.registers ∧ next.integer16Backing=s.integer16Backing ∧
    next.status=s.status ∧ ∃ data : TensorMapReplaceData,
      data.Valid s geometry thread environment oracle spec ∧
      next.events=s.events++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .memory (data.operation (geometry.threadId thread))⟩] := by
  obtain ⟨data,valid,rfl⟩:=evalTensorMapReplace_data_provenance s next geometry thread
    environment oracle spec success
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,data,valid,rfl⟩

#print axioms prepareTensorMapReplace_data_provenance
#print axioms evalTensorMapReplace_data_provenance
#print axioms TensorMapReplaceData.not_atomic
#print axioms prepareTensorMapReplace_of_data
#print axioms TensorMapReplaceData.Valid.payloads
#print axioms evalTensorMapReplace_frame
end PTX.Model.MachineState
