import Common.Proof.Execution.State.AtomicDataRules
import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.MachineState

/-- Successful atomics emit an actual legal RMW with mapped read/write
facets. Complete virtual overlap follows from the existing operation guard,
not from an extra Kernel Pre or an assumed Oracle answer. -/
theorem evalAtomic_fresh_memory_shape_and_mapping
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (success : s.evalAtomic geometry thread environment oracle spec=.ok next)
    (member : event∈next.events) (fresh : event∉s.events)
    (selected : event.memory?=some operation) :
    operation.wellFormed ∧
      (∀ access,(operation.read=some access ∨ operation.write=some access) →
        access.footprint.allocated environment.layout) ∧
      ∃ read write,operation.read=some read ∧ operation.write=some write ∧
        read.footprint.completelyOverlap write.footprint := by
  obtain ⟨data,valid⟩ :=
    evalAtomic_data_provenance s next geometry thread environment oracle spec success
  rcases valid with ⟨pointer,answer,oldType,argument,argType,replacement,newValue,
    oldEncoding,newEncoding,readOK,writeOK,space,parameter,proxy,shape,state⟩
  have events : next.events=s.events++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .memory (data.operation geometry thread spec)⟩] := by
    rw [state]
    cases destination : spec.dst <;> simp only [AtomicData.next,destination] <;> rfl
  rw [events] at member
  rcases List.mem_append.mp member with prior | emitted
  · exact False.elim (fresh prior)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    refine ⟨shape,?_,data.read,data.write,rfl,rfl,?_⟩
    · intro access facet
      rcases facet with reading | writing
      · have same:=Option.some.inj reading
        subst access
        exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.space
          data.raw data.oldBytes data.oldBytes.size data.read readOK
      · have same:=Option.some.inj writing
        subst access
        exact makeMemoryAccess_allocated environment (geometry.threadId thread) spec.space
          data.raw data.newBytes data.newBytes.size data.write writeOK
    · exact MemoryOperation.wellFormed_read_write_interval
        (data.operation geometry thread spec) shape data.read data.write rfl rfl

#print axioms evalAtomic_fresh_memory_shape_and_mapping
end PTX.Model.MachineState
