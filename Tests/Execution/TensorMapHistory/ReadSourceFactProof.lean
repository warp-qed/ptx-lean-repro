import Tests.Execution.TensorMapHistory.PayloadSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- The original ForwardSingleWriter payload obligation specialized to this
actual graph. This proof-side abbreviation is not execution admission. -/
def SourceFact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte) : Prop :=
  (value=(baseGraph profile first second).initial byte ∧
    ∀ write written,(baseGraph profile first second).toByteGraph.writes write byte written → ¬write<read) ∨
  ∃ write,write<read ∧ (baseGraph profile first second).toByteGraph.writes write byte value

noncomputable def rawWitness (profile : MachineProfile) (first second : BitVec 64) : ConsistencyWitness :=
  {historyWitness profile first second with rf:=fun _ _ _=>False,co:=fun _ _ _=>False}

theorem no_writer_for_allocation (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (notDescriptor : byte.allocation≠0) (notShared : byte.allocation≠6)
    (write : Nat) (value : SymbolicByte) :
    ¬(baseGraph profile first second).toByteGraph.writes write byte value := by
  intro written
  rcases actual_write_bytes (rawWitness profile first second) profile first second write byte value written with
    ⟨_,i,equal,_⟩ | ⟨_,i,equal,_⟩ | ⟨_,i,equal,_⟩
  · exact notDescriptor (congrArg PhysicalByte.allocation equal)
  · exact notShared (congrArg PhysicalByte.allocation equal)
  · exact notShared (congrArg PhysicalByte.allocation equal)

theorem parameter_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (grid : Fin 2) (slot : Fin 2) (i : Fin 8) :
    SourceFact profile first second read ⟨3+2*grid.val,8*slot.val+i.val⟩
      (integerBytes 8 (parameterPointer slot) i) := by
  apply Or.inl
  refine ⟨(parameter_W0 profile first second grid slot i).symm,?_⟩
  intro write value written
  have bound:=grid.isLt
  exact False.elim (no_writer_for_allocation profile first second _ (by change 3+2*grid.val≠0;omega)
    (by change 3+2*grid.val≠6;omega) write value written)

theorem old_descriptor_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (i : Fin 128) : SourceFact profile first second 4 ⟨0,i.val⟩ (.tensorMapFragment oldMap i) := by
  apply Or.inl
  refine ⟨(descriptor_W0_original profile first second i).symm,?_⟩
  intro write value written earlier
  rcases actual_write_bytes (rawWitness profile first second) profile first second write _ value written with
    ⟨index,_,_,_⟩ | ⟨_,j,equal,_⟩ | ⟨_,j,equal,_⟩
  · omega
  · have impossible:=congrArg PhysicalByte.allocation equal;cases impossible
  · have impossible:=congrArg PhysicalByte.allocation equal;cases impossible

theorem new_descriptor_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (afterUpdate : 5<read) (i : Fin 128) :
    SourceFact profile first second read ⟨0,i.val⟩ (.tensorMapFragment newMap i) :=
  Or.inr ⟨5,afterUpdate,actual_descriptor_writes (rawWitness profile first second) profile first second i⟩

theorem tensor_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (slot : Fin 2) (i : Fin 8) :
    SourceFact profile first second read ⟨2,8*slot.val+i.val⟩
      (integerBytes 8 (wordAt first second slot) i) := by
  apply Or.inl
  refine ⟨(tensor_W0 profile first second slot i).symm,?_⟩
  intro write value written
  exact False.elim (no_writer_for_allocation profile first second _ (by norm_num [oldTensorSite,newTensorSite]) (by norm_num [oldTensorSite,newTensorSite]) write value written)

theorem shared_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (slot : Fin 2) (afterWrite : 180+2*slot.val<read) (i : Fin 8) :
    SourceFact profile first second read ⟨6,8*slot.val+i.val⟩
      (integerBytes 8 (wordAt first second slot) i) :=
  Or.inr ⟨180+2*slot.val,afterWrite,
    actual_shared_writes (rawWitness profile first second) profile first second slot i⟩

theorem observer_source_fact (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (afterUpdate : 5<read) (site : GlobalObservationSite) (member : site∈globalSites) :
    SourceFact profile first second read site.physical (proposedOutput first second site.physical) := by
  simp only [globalSites,List.mem_append,List.mem_ofFn] at member
  rcases member with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · change SourceFact profile first second read ⟨0,i.val⟩ _
    have payload : proposedOutput first second (descriptorSite i).physical=.tensorMapFragment newMap i:=by
      simp [proposedOutput,descriptorSite,i.isLt]
    rw [payload]
    exact new_descriptor_source_fact profile first second read afterUpdate i
  · apply Or.inl
    refine ⟨?_,?_⟩
    · change inputImage first second ⟨1,i.val⟩=memoryPlan.initialImage (history profile first second) ⟨1,i.val⟩
      exact (persistent_W0 profile first second _ (by norm_num [oldTensorSite,newTensorSite])).symm
    · intro write value written
      exact False.elim (no_writer_for_allocation profile first second _ (by norm_num [oldTensorSite,newTensorSite]) (by norm_num [oldTensorSite,newTensorSite]) write value written)
  · apply Or.inl
    refine ⟨?_,?_⟩
    · change inputImage first second ⟨2,i.val⟩=memoryPlan.initialImage (history profile first second) ⟨2,i.val⟩
      exact (persistent_W0 profile first second _ (by norm_num [oldTensorSite,newTensorSite])).symm
    · intro write value written
      exact False.elim (no_writer_for_allocation profile first second _ (by norm_num [oldTensorSite,newTensorSite]) (by norm_num [oldTensorSite,newTensorSite]) write value written)

#print axioms parameter_source_fact
#print axioms observer_source_fact
end PTX.Model.Tests.TensorMapHistory
