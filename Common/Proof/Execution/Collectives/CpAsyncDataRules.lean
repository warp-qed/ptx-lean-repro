import Common.PTX.Semantics.AsyncCopy
import Common.PTX.MemoryModel.Protocols.CopyOrdering
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Execution.Memory.FixedInputRules

namespace PTX.Model.MachineState
private theorem copyData_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem copyData_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl
private theorem copyData_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f)=.ok b) :
    ∃ a,x=.ok a ∧ f a=.ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩

private theorem copyData_pure_bind {α β : Type} (a : α) (f : α → Except MachineFault β) :
    ((pure a : Except MachineFault α) >>= f)=f a := rfl

/-- Correlated source and destination evidence for one actual cp.async.
Zero source extent does not read memory or consume a query. Positive extent
reads exactly count bytes and zero-pads the rest of the destination. -/
def CpAsyncDataEvidence (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte)
    (query : Nat) : Prop :=
  (count=0 ∧ read=none ∧ query=s.query ∧
    makeMemoryAccess environment (geometry.threadId thread) .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,fun _ => .bits 0⟩ spec.size.bytes=.ok write) ∨
  ∃ (positive : 0 < count) (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
    readMemoryBytes environment (geometry.threadId thread) oracle s.query .global source count positive=.ok (payload,query) ∧
    makeMemoryAccess environment (geometry.threadId thread) .global source payload spec.size.bytes=.ok access ∧
    read=some access ∧ query=inputNextQuery environment (geometry.threadId thread) .global source s.query ∧
    makeMemoryAccess environment (geometry.threadId thread) .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩ spec.size.bytes=.ok write

theorem evalCpAsync_inputs_and_data_provenance
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (h : s.evalCpAsync geometry thread environment oracle spec=.ok next) :
    ∃ source destination count read write query,
      s.memoryPointer geometry thread spec.source=.ok source ∧
      s.memoryPointer geometry thread spec.destination=.ok destination ∧
      s.cpAsyncSourceCount geometry thread spec=.ok count ∧ count ≤ spec.size.bytes ∧
      CpAsyncDataEvidence s geometry thread environment oracle spec source destination count read write query ∧
      next.events=s.events++cpAsyncEvents (geometry.threadId thread) s.instruction read write ∧
      next.query=query ∧ next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.registers=s.registers ∧ next.status=s.status := by
  classical
  unfold evalCpAsync at h
  repeat' first
    | contradiction
    | simp only [copyData_error_bind,copyData_throw,copyData_pure_bind] at h
    | obtain ⟨value,hvalue,h⟩ := copyData_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 6
    · assumption
    · assumption
    · assumption
    · omega
    rotate_left 1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · unfold CpAsyncDataEvidence
      first
      | apply Or.inr
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
        rotate_left 3
        · assumption
        · assumption
        · rfl
        · apply readMemoryBytes_query
          assumption
        · assumption
      | apply Or.inl
        refine ⟨?_,?_,?_,?_⟩
        all_goals first | assumption | rfl | omega

#print axioms evalCpAsync_inputs_and_data_provenance
end PTX.Model.MachineState

namespace PTX.Model.ExecutionGraph

theorem cpAsyncEvents_issue_in_context (g : ExecutionGraph SymbolicByte)
    (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte)) (destination : MemoryAccess SymbolicByte)
    (before after : List (Event SymbolicByte))
    (hevents : g.events=before++cpAsyncEvents issuer instruction source destination++after) :
    g.asyncIssue? before.length=some
      (⟨issuer,instruction,0,0⟩,⟨⟨issuer,instruction,0⟩,.group .copy⟩) := by
  cases source <;> simp [asyncIssue?,event?,hevents,cpAsyncEvents,List.append_assoc]

theorem cpAsyncEvents_write_in_context (g : ExecutionGraph SymbolicByte)
    (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte)) (destination : MemoryAccess SymbolicByte)
    (before after : List (Event SymbolicByte))
    (hevents : g.events=before++cpAsyncEvents issuer instruction source destination++after) :
    g.asyncEffectOf before.length (before.length+1+source.toList.length) ∧
    g.memory? (before.length+1+source.toList.length)=some
      ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some destination⟩ := by
  have he : g.event? (before.length+1+source.toList.length)=some
      ⟨.asynchronous issuer instruction 0 1,
        .memory ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some destination⟩⟩ := by
    cases source <;>
      simp [event?,hevents,cpAsyncEvents,List.append_assoc,Nat.add_assoc]
  constructor
  · exact ⟨_,_,_,cpAsyncEvents_issue_in_context g issuer instruction source destination before after hevents,he,rfl⟩
  · simp [memory?,he,Event.memory?]

theorem cpAsyncEvents_read_write_order_in_context (g : ExecutionGraph SymbolicByte)
    (issuer : ThreadId) (instruction : Nat)
    (source destination : MemoryAccess SymbolicByte)
    (before after : List (Event SymbolicByte))
    (hevents : g.events=before++cpAsyncEvents issuer instruction (some source) destination++after) :
    g.copyReadWriteOrder (before.length+1) (before.length+2) := by
  have hi := cpAsyncEvents_issue_in_context g issuer instruction (some source) destination before after hevents
  have hw := cpAsyncEvents_write_in_context g issuer instruction (some source) destination before after hevents
  have he : g.event? (before.length+1)=some
      ⟨.asynchronous issuer instruction 0 0,
        .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.generic⟩,some source,none⟩⟩ := by
    simp [event?,hevents,cpAsyncEvents,List.append_assoc]
  refine ⟨before.length,_,_,
    ⟨.gpuThread issuer,.load,⟨.weak,none,.generic⟩,some source,none⟩,
    ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some destination⟩,
    hi,rfl,⟨_,_,_,hi,he,rfl⟩,?_,by omega,?_,rfl,?_,rfl⟩
  · simpa [Nat.add_assoc] using hw.1
  · simp [memory?,he,Event.memory?]
  · simpa [Nat.add_assoc] using hw.2

theorem evalCpAsync_effects_in_context (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after) :
    ∃ source destination count read write query,
      s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query ∧
      next.query=query ∧
      g.asyncIssue? (before.length+s.events.length)=some
        (⟨geometry.threadId thread,s.instruction,0,0⟩,⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .copy⟩) ∧
      g.asyncEffectOf (before.length+s.events.length)
        (before.length+s.events.length+1+read.toList.length) ∧
      g.memory? (before.length+s.events.length+1+read.toList.length)=some
        ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩ := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,hdata,he,hq,_⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec heval
  have hc : g.events=(before++s.events)++cpAsyncEvents (geometry.threadId thread) s.instruction read write++after := by
    simpa only [he,List.append_assoc] using hevents
  have hi := cpAsyncEvents_issue_in_context g (geometry.threadId thread) s.instruction read write (before++s.events) after hc
  have hw := cpAsyncEvents_write_in_context g (geometry.threadId thread) s.instruction read write (before++s.events) after hc
  exact ⟨source,destination,count,read,write,query,hdata,hq,
    by simpa only [List.length_append] using hi,
    by simpa only [List.length_append] using hw.1,
    by simpa only [List.length_append] using hw.2⟩

#print axioms evalCpAsync_effects_in_context
#print axioms cpAsyncEvents_read_write_order_in_context
end PTX.Model.ExecutionGraph

namespace PTX.Model.MachineState

theorem CpAsyncDataEvidence.zero_source
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (read : Option (MemoryAccess SymbolicByte))
    (write : MemoryAccess SymbolicByte) (query : Nat)
    (h : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination 0 read write query) :
    read=none ∧ query=s.query ∧
      makeMemoryAccess environment (geometry.threadId thread) .sharedCTA destination
        ⟨spec.size.bytes,spec.size.positive,fun _ => .bits 0⟩ spec.size.bytes=.ok write := by
  rcases h with ⟨_,hr,hq,hw⟩ | ⟨positive,_⟩
  · exact ⟨hr,hq,hw⟩
  · omega

theorem CpAsyncDataEvidence.positive_source
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0 < count)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (h : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      payload.size=count ∧
      readMemoryBytes environment (geometry.threadId thread) oracle s.query .global source count positive=.ok (payload,query) ∧
      makeMemoryAccess environment (geometry.threadId thread) .global source payload spec.size.bytes=.ok access ∧
      read=some access ∧ query=inputNextQuery environment (geometry.threadId thread) .global source s.query ∧
      makeMemoryAccess environment (geometry.threadId thread) .sharedCTA destination
        ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩ spec.size.bytes=.ok write := by
  rcases h with ⟨hz,_⟩ | ⟨_,payload,access,hp,ha,hr,hq,hw⟩
  · omega
  · have hsize:=readMemoryBytes_size environment (geometry.threadId thread) oracle s.query .global
      source count positive payload query hp
    exact ⟨payload,access,hsize,hp,ha,hr,hq,hw⟩

end PTX.Model.MachineState

namespace PTX.Model.ExecutionGraph

/-- The destination completes only when the actual group-rank calculation
requires this issue and the actual wait is a full copy-family wait. -/
theorem cpAsyncEvents_full_wait_in_context (g : ExecutionGraph SymbolicByte)
    (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte)) (destination : MemoryAccess SymbolicByte)
    (before after : List (Event SymbolicByte))
    (hevents : g.events=before++cpAsyncEvents issuer instruction source destination++after)
    (wait : Nat) (point : ProgramPoint) (pending : Nat)
    (hwait : g.asyncWait? wait=some (point,⟨.copy,pending,.full⟩))
    (hrequired : g.requiredGroup before.length wait) :
    g.copyGroupCompletionOrder (before.length+1+source.toList.length) wait := by
  obtain ⟨heffect,hmemory⟩ :=
    cpAsyncEvents_write_in_context g issuer instruction source destination before after hevents
  exact ⟨⟨before.length,point,⟨.copy,pending,.full⟩,_,hrequired,heffect,hwait,hmemory,Or.inl rfl⟩,
    point,⟨.copy,pending,.full⟩,hwait,rfl⟩

theorem evalCpAsync_full_wait_in_context (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after)
    (wait : Nat) (point : ProgramPoint) (pending : Nat)
    (hwait : g.asyncWait? wait=some (point,⟨.copy,pending,.full⟩))
    (hrequired : g.requiredGroup (before.length+s.events.length) wait) :
    ∃ source destination count read write query,
      s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query ∧
      g.copyGroupCompletionOrder (before.length+s.events.length+1+read.toList.length) wait := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,hdata,he,_,_⟩ :=
    MachineState.evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec heval
  have hc : g.events=(before++s.events)++cpAsyncEvents (geometry.threadId thread) s.instruction read write++after := by
    simpa only [he,List.append_assoc] using hevents
  refine ⟨source,destination,count,read,write,query,hdata,?_⟩
  simpa only [List.length_append] using cpAsyncEvents_full_wait_in_context g (geometry.threadId thread) s.instruction read write
    (before++s.events) after hc wait point pending hwait (by simpa only [List.length_append] using hrequired)

#print axioms evalCpAsync_full_wait_in_context
end PTX.Model.ExecutionGraph

namespace PTX.Model.MachineState

theorem CpAsyncDataEvidence.positive_payloads
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0 < count)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (h : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      payload.size=count ∧ read=some access ∧
      access.footprint.size=count ∧ write.footprint.size=spec.size.bytes ∧
      HEq access.payload payload.bytes ∧
      HEq write.payload (paddedBytes payload.bytes spec.size.bytes) := by
  obtain ⟨payload,access,hsize,hp,ha,hr,_,hw⟩ :=
    CpAsyncDataEvidence.positive_source s geometry thread environment oracle spec
      source destination count positive read write query h
  obtain ⟨_,_,_,_,hrs,hrb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) .global
      source payload spec.size.bytes access ha
  obtain ⟨_,_,_,_,hws,hwb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩ spec.size.bytes write hw
  exact ⟨payload,access,hsize,hr,hrs.trans hsize,hws,hrb,hwb⟩

theorem CpAsyncDataEvidence.positive_byte_transport
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0 < count)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (h : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query) :
    ∃ access,read=some access ∧ access.footprint.size=count ∧
      write.footprint.size=spec.size.bytes ∧
      (∀ i : Fin write.footprint.size,i.val < count →
        ∃ j : Fin access.footprint.size,j.val=i.val ∧ write.payload i=access.payload j) ∧
      (∀ i : Fin write.footprint.size,count ≤ i.val → write.payload i=.bits 0) := by
  obtain ⟨payload,access,hsize,hr,hrs,hws,hrb,hwb⟩ :=
    CpAsyncDataEvidence.positive_payloads s geometry thread environment oracle spec
      source destination count positive read write query h
  refine ⟨access,hr,hrs,hws,?_,?_⟩
  · intro i hi
    let j : Fin access.footprint.size := ⟨i.val,by omega⟩
    refine ⟨j,rfl,?_⟩
    have hp : access.footprint.size=payload.size := hrs.trans hsize.symm
    rw [MemoryAccess.payload_apply_of_heq write _ hws hwb i,
      MemoryAccess.payload_apply_of_heq access _ hp hrb j]
    have hb : (i.cast hws).val < payload.size := by simp only [Fin.val_cast]; omega
    rw [paddedBytes_prefix payload.bytes (i.cast hws) hb]
    congr 1
  · intro i hi
    rw [MemoryAccess.payload_apply_of_heq write _ hws hwb i]
    apply paddedBytes_zero
    simp only [Fin.val_cast]
    omega

theorem CpAsyncDataEvidence.zero_byte_transport
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (h : s.CpAsyncDataEvidence geometry thread environment oracle spec source destination 0 read write query) :
    read=none ∧ query=s.query ∧ write.footprint.size=spec.size.bytes ∧
      ∀ i : Fin write.footprint.size,write.payload i=.bits 0 := by
  obtain ⟨hr,hq,hw⟩ :=
    CpAsyncDataEvidence.zero_source s geometry thread environment oracle spec source destination read write query h
  obtain ⟨_,_,_,_,hws,hwb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,fun _ => .bits 0⟩ spec.size.bytes write hw
  refine ⟨hr,hq,hws,?_⟩
  intro i
  exact MemoryAccess.payload_apply_of_heq write _ hws hwb i

#print axioms CpAsyncDataEvidence.positive_byte_transport
#print axioms CpAsyncDataEvidence.zero_byte_transport
end PTX.Model.MachineState

namespace PTX.Model.MachineState

theorem evalCpAsync_byte_transport
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (h : s.evalCpAsync geometry thread environment oracle spec=.ok next) :
    ∃ source destination count read write query,
      s.memoryPointer geometry thread spec.source=.ok source ∧
      s.memoryPointer geometry thread spec.destination=.ok destination ∧
      s.cpAsyncSourceCount geometry thread spec=.ok count ∧
      next.events=s.events++cpAsyncEvents (geometry.threadId thread) s.instruction read write ∧
      next.query=query ∧ write.footprint.size=spec.size.bytes ∧
      ((count=0 ∧ read=none ∧ query=s.query ∧
          ∀ i : Fin write.footprint.size,write.payload i=.bits 0) ∨
       (∃ access,read=some access ∧ access.footprint.size=count ∧ query=inputNextQuery environment (geometry.threadId thread) .global source s.query ∧
          (∀ i : Fin write.footprint.size,i.val < count →
            ∃ j : Fin access.footprint.size,j.val=i.val ∧ write.payload i=access.payload j) ∧
          (∀ i : Fin write.footprint.size,count ≤ i.val → write.payload i=.bits 0))) := by
  obtain ⟨source,destination,count,read,write,query,hsource,hdest,hcount,_,hdata,he,hq,_⟩ :=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec h
  by_cases positive : 0 < count
  · obtain ⟨access,hr,hrs,hws,hprefix,htail⟩ :=
      CpAsyncDataEvidence.positive_byte_transport s geometry thread environment oracle spec
        source destination count positive read write query hdata
    obtain ⟨_,_,_,_,_,_,hqueries,_⟩ :=
      CpAsyncDataEvidence.positive_source s geometry thread environment oracle spec
        source destination count positive read write query hdata
    exact ⟨source,destination,count,read,write,query,hsource,hdest,hcount,he,hq,hws,
      Or.inr ⟨access,hr,hrs,hqueries,hprefix,htail⟩⟩
  · have hz : count=0 := by omega
    subst count
    obtain ⟨hr,hqueries,hws,hbytes⟩ :=
      CpAsyncDataEvidence.zero_byte_transport s geometry thread environment oracle spec
        source destination read write query hdata
    exact ⟨source,destination,0,read,write,query,hsource,hdest,hcount,he,hq,hws,
      Or.inl ⟨rfl,hr,hqueries,hbytes⟩⟩

#print axioms evalCpAsync_byte_transport
end PTX.Model.MachineState
