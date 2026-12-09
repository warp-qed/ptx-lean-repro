import Common.Proof.Correspondence.TensorMapConflictShape
import Common.Proof.Execution.Memory.MemoryEventInvariantRules

namespace PTX.Model.MemoryOperation

theorem tensorMapWidthSeparated_of_generic (operation : MemoryOperation SymbolicByte)
    (proxy : operation.attributes.proxy=.generic)
    (writes : ∀ access,operation.write=some access → access.footprint.size≤16) :
    operation.TensorMapWidthSeparated := by
  refine ⟨writes,?_⟩
  intro tensor
  have impossible:=proxy.symm.trans tensor
  cases impossible

end PTX.Model.MemoryOperation

namespace PTX.Model.MachineState

def MemoryEventsTensorMapWidthSeparated (events : List (Event SymbolicByte)) : Prop :=
  ∀ event operation,event∈events → event.memory?=some operation →
    operation.TensorMapWidthSeparated

theorem memory_widths_of_fresh (before after : List (Event SymbolicByte))
    (prior : MemoryEventsTensorMapWidthSeparated before)
    (fresh : ∀ event operation,event∈after → event∉before →
      event.memory?=some operation → operation.TensorMapWidthSeparated) :
    MemoryEventsTensorMapWidthSeparated after := by
  classical
  intro event operation member selected
  by_cases old : event∈before
  · exact prior event operation old selected
  · exact fresh event operation member old selected

theorem evalLoad_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarLoad)
    (success : s.evalLoad geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,proxy,_,_,_,state⟩:=
    evalLoad_data_provenance s next geometry thread environment oracle spec success
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [state] at member
  simp only [writeMemoryValue_events] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    apply MemoryOperation.tensorMapWidthSeparated_of_generic _ proxy
    intro chosen writing
    cases writing

theorem evalStore_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : ScalarStore)
    (success : s.evalStore geometry thread environment spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,small,proxy,_,_,made,_,_,_,state⟩:=
    evalStore_data_provenance s next geometry thread environment spec success
  have width : access.footprint.size=encoded.size := by
    obtain ⟨_,_,_,_,size,_⟩:=makeMemoryAccess_sound environment (geometry.threadId thread)
      spec.space raw encoded encoded.size access made
    exact size
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [state] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    apply MemoryOperation.tensorMapWidthSeparated_of_generic _ proxy
    intro chosen writing
    have same:=Option.some.inj writing
    subst chosen
    omega

#print axioms evalLoad_preserves_memory_widths
#print axioms evalStore_preserves_memory_widths
end PTX.Model.MachineState
