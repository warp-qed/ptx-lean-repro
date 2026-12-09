import Common.Proof.Correspondence.UniformRaceCoherenceCorrespondence

namespace PTX.Model.MemoryOperation

/-- A derived event-width property only;never a new admission filter,
Kernel Pre or candidate constraint. Actual evaluator preservation is required
before applying this to arbitrary executions. -/
def TensorMapWidthSeparated (operation : MemoryOperation SymbolicByte) : Prop :=
  (∀ access,operation.write=some access → access.footprint.size≤16) ∧
  (operation.attributes.proxy=.tensormap →
    ∃ access,operation.read=some access ∧ operation.write=none ∧ access.footprint.size=128)

theorem tensorMapWidthSeparated_of_not_tensormap (operation : MemoryOperation SymbolicByte)
    (proxy : operation.attributes.proxy≠.tensormap)
    (writes : ∀ access,operation.write=some access → access.footprint.size≤16) :
    operation.TensorMapWidthSeparated :=
  ⟨writes,fun tensor=>False.elim (proxy tensor)⟩

end PTX.Model.MemoryOperation

namespace PTX.Model.ExecutionGraph

theorem uniform_conflicts_avoid_tensormap_of_separated_widths
    (graph : ExecutionGraph SymbolicByte)
    (widths : ∀ id operation,graph.memory? id=some operation →
      operation.TensorMapWidthSeparated) :
    graph.UniformConflictsAvoidTensorMap := by
  have excludes (x y : Nat) (uniform : graph.toByteGraph.uniformSize x y)
      (conflict : graph.toByteGraph.conflict x y) : ¬graph.memoryProxy x .tensormap := by
    rintro ⟨tensor,foundTensor,proxy⟩
    obtain ⟨descriptor,reading,readonly,large⟩:=(widths x tensor foundTensor).2 proxy
    obtain ⟨byte,conflicting⟩:=conflict
    rcases conflicting.2.2 with ⟨writing,_⟩ | ⟨_,writing⟩
    · obtain ⟨value,actual,found,access,wrote,payload⟩:=writing
      have same:=Option.some.inj (found.symm.trans foundTensor)
      subst actual
      rw [readonly] at wrote
      cases wrote
    · obtain ⟨value,other,foundOther,access,wrote,payload⟩:=writing
      have small:=(widths y other foundOther).1 access wrote
      have same:=(uniform tensor other descriptor access foundTensor foundOther
        (Or.inl reading) (Or.inr wrote)).2.2
      omega
  intro x y uniform conflict
  refine ⟨excludes x y uniform conflict,excludes y x
    (graph.toByteGraph.uniformSize_reversed x y uniform) ?_⟩
  obtain ⟨byte,conflicting⟩:=conflict
  exact ⟨byte,graph.toByteGraph.conflictAt_reversed byte x y conflicting⟩

#print axioms uniform_conflicts_avoid_tensormap_of_separated_widths
end PTX.Model.ExecutionGraph
