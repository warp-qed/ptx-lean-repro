import Tests.Execution.TensorMapHistory.MemoryPlanProof
import Common.Proof.Composition.SequentialTraceBoundaryRules
import Common.Proof.Composition.SequentialMemoryRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

noncomputable def producerSnapshot (profile : MachineProfile) (first second : BitVec 64) : SequentialSnapshot :=
  ⟨(producerStage profile).launch (inputImage first second),producerObserved profile first second⟩
noncomputable def consumerSnapshot (profile : MachineProfile) (first second : BitVec 64) : SequentialSnapshot :=
  ⟨(consumerStage profile).launch (producerObserved profile first second).observe,
    consumerObserved profile first second⟩

theorem actual_snapshots (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).snapshots=
      [producerSnapshot profile first second,consumerSnapshot profile first second] := by
  unfold history
  rfl

theorem located_snapshot_cases (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located) :
    (located.stage=0 ∧ located.snapshot=producerSnapshot profile first second) ∨
      (located.stage=1 ∧ located.snapshot=consumerSnapshot profile first second) := by
  have selected:=(history profile first second).locate_snapshot id located found
  rw [actual_snapshots] at selected
  cases stage : located.stage with
  | zero=>simp only [stage,List.getElem?_cons_zero,Option.some.injEq] at selected;exact Or.inl ⟨rfl,selected.symm⟩
  | succ rest=>
    cases rest with
    | zero=>simp only [stage,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at selected;exact Or.inr ⟨rfl,selected.symm⟩
    | succ rest=>simp [stage] at selected

theorem located_metadata (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located) :
    ∃ grid : Fin 2,located.stage=grid.val ∧ located.snapshot.kernel.memory=memory grid.val ∧
      located.snapshot.kernel.geometry=geometry grid.val := by
  rcases located_snapshot_cases profile first second id located found with ⟨stage,snapshot⟩ | ⟨stage,snapshot⟩
  · exact ⟨⟨0,by decide⟩,stage,by rw [snapshot];rfl,by rw [snapshot];rfl⟩
  · exact ⟨⟨1,by decide⟩,stage,by rw [snapshot];rfl,by rw [snapshot];rfl⟩

/-- Complete address classes of the literal source layout, including unused
mapped bytes. Values, Oracle choices and expected outputs do not enter. -/
def MappedAddress (grid : Nat) (address : ByteAddress) (byte : PhysicalByte) : Prop :=
  (address.space=.global 0 ∧ byte.allocation<3) ∨
  (address.space=.kernelParam 0 grid ∧ byte.allocation=3+2*grid ∧
    byte.offset=address.offset.toNat ∧ byte.offset<16) ∨
  (address.space=.shared (thread grid).cta ∧ byte.allocation=4+2*grid ∧
    byte.offset=address.offset.toNat ∧ byte.offset<136)

theorem memory_address_class (grid : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (memory grid).layout address=some byte) : MappedAddress grid address byte := by
  cases space : address.space with
  | global device=>
    cases device with
    | succ device=>simp [memory,space] at resolved
    | zero=>
      simp only [memory,space] at resolved
      split at resolved
      · have same:=Option.some.inj resolved
        rw [←same]
        exact Or.inl ⟨space,by change 0<3;decide⟩
      · split at resolved
        · have same:=Option.some.inj resolved
          rw [←same]
          exact Or.inl ⟨space,by change 1<3;decide⟩
        · split at resolved
          · have same:=Option.some.inj resolved
            rw [←same]
            exact Or.inl ⟨space,by change 2<3;decide⟩
          · cases resolved
  | kernelParam device launch=>
    cases device with
    | succ device=>simp [memory,space] at resolved
    | zero=>
      simp only [memory,space] at resolved
      split at resolved
      next valid=>
        have same:=Option.some.inj resolved
        rw [←same]
        exact Or.inr (Or.inl ⟨by rw [space,valid.1],rfl,rfl,valid.2⟩)
      next=>cases resolved
  | shared owner=>
    simp only [memory,space] at resolved
    split at resolved
    next valid=>
      have same:=Option.some.inj resolved
      rw [←same]
      exact Or.inr (Or.inr ⟨by rw [space,valid.1],rfl,rfl,valid.2⟩)
    next=>cases resolved
  | _=>simp [memory,space] at resolved

theorem located_address_class (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    ∃ grid : Fin 2,located.stage=grid.val ∧ located.snapshot.kernel.memory=memory grid.val ∧
      located.snapshot.kernel.geometry=geometry grid.val ∧ MappedAddress grid.val address byte := by
  obtain ⟨grid,stage,mem,geo⟩:=located_metadata profile first second id located found
  change located.snapshot.kernel.memory.layout address=some byte at resolved
  rw [mem] at resolved
  exact ⟨grid,stage,mem,geo,memory_address_class grid.val address byte resolved⟩

theorem resolve_identity (profile : MachineProfile) (first second : BitVec 64)
    (stage : Nat) (byte physical : PhysicalByte)
    (resolved : memoryPlan.resolve (history profile first second) stage byte=some physical) : physical=byte := by
  obtain ⟨life,binding,_,_,offset,_⟩:=(memoryPlan.resolve_spec (history profile first second) stage byte physical).mp resolved
  have allocation:=local_allocation_identity stage byte.allocation physical.allocation binding
  cases byte;cases physical
  simp_all

theorem located_storage_resolves (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    memoryPlan.resolve (history profile first second) located.stage byte=some byte := by
  obtain ⟨grid,stage,_,_,classes⟩:=located_address_class profile first second id located found address byte resolved
  rw [stage]
  rcases classes with ⟨_,global⟩ | ⟨_,parameter,_,_⟩ | ⟨_,shared,_,_⟩
  · exact persistent_resolution profile first second grid.val byte global
  · apply private_resolution profile first second
    fin_cases grid <;> simp_all
  · apply private_resolution profile first second
    fin_cases grid <;> simp_all

theorem actual_history_covers (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.Covers (history profile first second) := by
  intro id located operation byte value found record used
  rcases used with ⟨access,_,address,_,resolved⟩ | ⟨access,_,address,_,resolved⟩ <;>
    rw [located_storage_resolves profile first second id located found address byte resolved] <;> rfl

#print axioms memory_address_class
#print axioms actual_history_covers
end PTX.Model.Tests.TensorMapHistory
