import Common.Proof.Execution.Memory.ScalarMemoryWidthRules
import Common.Proof.Values.CodecSizeRules

namespace PTX.Model.MachineState

private theorem width_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl

private theorem width_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

private theorem vectorLoad_proxy (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next) :
    spec.attributes.proxy=.generic := by
  classical
  cases enabled : ordinaryVectorComponentType spec.type with
  | false=>simp [evalVectorLoad,enabled,width_throw,width_error_bind] at success
  | true=>
    by_cases distinct : ((List.finRange spec.count.lanes).map spec.destination).Nodup
    · by_contra wrong
      have bad : (spec.attributes.proxy != .generic)=true := by simpa using wrong
      simp [evalVectorLoad,enabled,distinct,bad,width_throw,width_error_bind] at success
    · simp [evalVectorLoad,enabled,distinct,width_throw,width_error_bind] at success

private theorem vectorStore_proxy (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (success : s.evalVectorStore geometry thread environment oracle spec=.ok next) :
    spec.attributes.proxy=.generic := by
  cases enabled : ordinaryVectorComponentType spec.type with
  | false=>simp [evalVectorStore,enabled,width_throw,width_error_bind] at success
  | true=>
    by_contra wrong
    have bad : (spec.attributes.proxy != .generic)=true := by simpa using wrong
    simp [evalVectorStore,enabled,bad,width_throw,width_error_bind] at success

theorem evalVectorLoad_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorLoad)
    (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  have proxy:=vectorLoad_proxy s next geometry thread environment oracle spec success
  obtain ⟨raw,bytes,order,accesses,_,_,small,_,frame,facts⟩:=
    evalVectorLoad_component_provenance s next geometry thread environment oracle spec success
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · obtain ⟨i,_,same⟩:=List.mem_map.mp emitted
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_generic _ proxy
    intro chosen writing
    cases writing

theorem evalVectorStore_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorStore)
    (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  have proxy:=vectorStore_proxy s next geometry thread environment oracle spec success
  obtain ⟨raw,bytes,order,accesses,_,_,small,_,frame,facts⟩:=
    evalVectorStore_component_provenance s next geometry thread environment oracle spec success
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · obtain ⟨i,_,same⟩:=List.mem_map.mp emitted
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_generic _ proxy
    intro chosen writing
    have same:=Option.some.inj writing
    subst chosen
    obtain ⟨_,_,_,_,width⟩:=(facts i).1
    omega

theorem memory_widths_of_equal (before after : List (Event SymbolicByte))
    (prior : MemoryEventsTensorMapWidthSeparated before) (same : after=before) :
    MemoryEventsTensorMapWidthSeparated after := by simpa only [same] using prior

theorem evalRegisterMemory_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : RegisterMemoryOpcode)
    (success : s.evalRegisterMemory geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  cases spec with
  | load spec=>
    obtain ⟨loaded,value,written,executed,_,_,state⟩:=
      evalRegisterLoad_provenance s next geometry thread environment oracle spec success
    have ready:=evalLoad_preserves_memory_widths s loaded geometry thread environment oracle spec.load executed prior
    apply memory_widths_of_equal _ _ ready
    rw [state]
    exact (declared_write_frame loaded spec.load.type spec.registerWidth spec.load.dst written).2.2.2
  | store spec=>
    obtain ⟨source,written,_,_,executed⟩:=
      evalRegisterStore_provenance s next geometry thread environment spec success
    exact evalStore_preserves_memory_widths s next geometry thread environment
      {spec.store with value:=.immediate written} executed prior
  | vectorLoad spec=>
    obtain ⟨loaded,written,executed,_,state⟩:=
      evalRegisterVectorLoad_provenance s next geometry thread environment oracle spec success
    have ready:=evalVectorLoad_preserves_memory_widths s loaded geometry thread environment oracle spec.load executed prior
    apply memory_widths_of_equal _ _ ready
    rw [state]
    exact (declared_vector_write_frame loaded spec.load.type spec.load.count.lanes spec.registerWidth
      spec.load.destination written).2.2.2
  | vectorStore spec=>
    obtain ⟨values,_,executed⟩:=
      evalRegisterVectorStore_provenance s next geometry thread environment oracle spec success
    exact evalVectorStore_preserves_memory_widths s next geometry thread environment oracle
      {spec.store with source:=fun i=>.immediate (values i)} executed prior

#print axioms evalVectorLoad_preserves_memory_widths
#print axioms evalVectorStore_preserves_memory_widths
#print axioms evalRegisterMemory_preserves_memory_widths
end PTX.Model.MachineState
