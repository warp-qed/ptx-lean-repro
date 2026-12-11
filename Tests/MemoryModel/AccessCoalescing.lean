import Common.Proof.Correspondence.ReadValueSpecification
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.Tests.AccessCoalescing

/-- Relation-level boundary only. This does not assert an ISA-mandated copy
partition or a complete interpreter/protocol candidate. Two8B weak writes
are compared with one16B weak write carrying the identical byte payload. -/
inductive Slice where
  | low | high | whole | isolated
  deriving DecidableEq

def Slice.footprint : Slice → Footprint
  | .low=>⟨.global 0,0,8,by decide,by decide⟩
  | .high=>⟨.global 0,8,8,by decide,by decide⟩
  | .whole=>⟨.global 0,0,16,by decide,by decide⟩
  | .isolated=>⟨.global 0,32,1,by decide,by decide⟩

def access (slice : Slice) (value : Nat) : MemoryAccess Nat :=⟨slice.footprint,fun _=>value⟩

def layout (address : ByteAddress) : Option PhysicalByte :=
  if address.space=.global 0 then some ⟨0,address.offset.toNat⟩ else none

def participant (block : Nat) : Participant:=.gpuThread ⟨⟨⟨0,0,0⟩,block⟩,0,0⟩
def attributes : MemoryAttributes:=⟨.weak,none,.generic⟩
def store (block : Nat) (slice : Slice) (value : Nat) : MemoryOperation Nat :=
  ⟨participant block,.store,attributes,none,some (access slice value)⟩
def reader : MemoryOperation Nat:=⟨participant 2,.load,attributes,some (access .isolated 9),none⟩

def operation (coalesced : Bool) (id : Nat) : Option (MemoryOperation Nat) :=
  if id=0 then some (store 0 (if coalesced then .whole else .low) 0)
  else if id=1 then (if coalesced then none else some (store 0 .high 0))
  else if id=2 then some (store 1 .whole 2)
  else if id=3 then some reader else none

def graph (coalesced : Bool) : ByteGraph Nat:=
  ⟨layout,fun _=>0,operation coalesced,fun _ _ _=>False,fun _ _ _=>False,none⟩
def po (_ _ : Nat) : Prop:=False
def cause (_ : PhysicalByte) (_ _ : Nat) : Prop:=False
def isolatedByte : PhysicalByte:=⟨0,32⟩

theorem access_range (slice : Slice) (stored value : Nat) (byte : PhysicalByte) :
    (access slice stored).atPhysical layout byte value ↔
      byte.allocation=0 ∧ slice.footprint.base.toNat≤byte.offset ∧
      byte.offset<slice.footprint.base.toNat+slice.footprint.size ∧ value=stored := by
  rw [MemoryAccess.atPhysical_iff_index]
  have space (i : Fin slice.footprint.size) :
      ((access slice stored).footprint.byteAt i).space=.global 0 := by cases slice <;> rfl
  constructor
  · rintro ⟨i,mapped,payload⟩
    rw [layout,ite_eq_left (space i)] at mapped
    have same:=Option.some.inj mapped
    have allocation:=congrArg PhysicalByte.allocation same
    have offset:=congrArg PhysicalByte.offset same
    change ((access slice stored).footprint.byteAt i).offset.toNat=byte.offset at offset
    rw [(access slice stored).footprint.at_toNat i] at offset
    change slice.footprint.base.toNat+i.val=byte.offset at offset
    have bound : i.val<slice.footprint.size:=i.isLt
    exact ⟨allocation.symm,by omega,by omega,payload.symm⟩
  · rintro ⟨allocation,lower,upper,sameValue⟩
    subst value
    let i : Fin slice.footprint.size:=⟨byte.offset-slice.footprint.base.toNat,by omega⟩
    refine ⟨i,?_,rfl⟩
    have offset : ((access slice stored).footprint.byteAt i).offset.toNat=byte.offset := by
      change (slice.footprint.byteAt i).offset.toNat=byte.offset
      rw [Footprint.at_toNat]
      dsimp only [i]
      omega
    rw [layout,ite_eq_left (space i),offset]
    cases byte
    simp_all

private theorem writes_of_store (coalesced : Bool) (id block : Nat) (slice : Slice) (stored : Nat)
    (found : (graph coalesced).operation id=some (store block slice stored))
    (byte : PhysicalByte) (value : Nat) :
    (graph coalesced).writes id byte value ↔ (access slice stored).atPhysical layout byte value := by
  constructor
  · rintro ⟨op,here,a,selected,hit⟩
    have same:=Option.some.inj (found.symm.trans here)
    subst op
    have sameAccess:=Option.some.inj selected
    subst a
    exact hit
  · intro hit
    exact ⟨store block slice stored,found,access slice stored,rfl,hit⟩

/-- Coalescing preserves every first-writer byte and value in this fixture. -/
theorem same_first_write_bytes (byte : PhysicalByte) (value : Nat) :
    (graph true).writes 0 byte value ↔
      (graph false).writes 0 byte value ∨ (graph false).writes 1 byte value := by
  rw [writes_of_store true 0 0 .whole 0 rfl,writes_of_store false 0 0 .low 0 rfl,
    writes_of_store false 1 0 .high 0 rfl]
  rw [access_range,access_range,access_range]
  change (byte.allocation=0 ∧ 0≤byte.offset ∧ byte.offset<16 ∧ value=0) ↔
    (byte.allocation=0 ∧ 0≤byte.offset ∧ byte.offset<8 ∧ value=0) ∨
    (byte.allocation=0 ∧ 8≤byte.offset ∧ byte.offset<16 ∧ value=0)
  constructor
  · rintro ⟨allocation,lower,upper,rfl⟩
    by_cases before : byte.offset<8
    · exact Or.inl ⟨allocation,by omega,by omega,rfl⟩
    · exact Or.inr ⟨allocation,by omega,by omega,rfl⟩
  · rintro (⟨allocation,lower,upper,rfl⟩ | ⟨allocation,lower,upper,rfl⟩)
    all_goals exact ⟨allocation,by omega,by omega,rfl⟩

theorem no_write_to_isolated (coalesced : Bool) (id value : Nat) :
    ¬(graph coalesced).writes id isolatedByte value := by
  rintro ⟨op,found,a,selected,hit⟩
  cases coalesced <;> rcases id with _ | (_ | (_ | (_ | tail))) <;>
    simp [graph,operation] at found
  all_goals subst op
  all_goals try simp only [reader,reduceCtorEq] at selected
  all_goals
    have sameAccess:=Option.some.inj selected
    subst a
    change (access _ _).atPhysical layout isolatedByte value at hit
    rw [access_range] at hit
    norm_num [Slice.footprint,isolatedByte] at hit

theorem isolated_untainted (coalesced : Bool) : ¬(graph coalesced).tainted po cause 3 isolatedByte := by
  rintro (⟨write,value,writing,_⟩ | ⟨write,other,value,otherValue,writing,_⟩)
  all_goals exact no_write_to_isolated coalesced write value writing

theorem missing_source (coalesced : Bool) : ¬(graph coalesced).ReadSourceLaw po cause := by
  intro sources
  have reading : (graph coalesced).reads 3 isolatedByte 9 := by
    refine ⟨reader,by rfl,access .isolated 9,rfl,?_⟩
    exact (access_range .isolated 9 9 isolatedByte).mpr ⟨rfl,by decide,by decide,rfl⟩
  obtain ⟨source,_,selected,_⟩:=sources 3 isolatedByte ⟨9,reading⟩ (isolated_untainted coalesced)
  exact selected

theorem fine_is_mixed : (graph false).dataRace po cause 0 2 ∧ ¬(graph false).uniformSize 0 2 := by
  have first : (graph false).writes 0 ⟨0,0⟩ 0 := by
    refine ⟨store 0 .low 0,rfl,access .low 0,rfl,?_⟩
    exact (access_range .low 0 0 ⟨0,0⟩).mpr ⟨rfl,by decide,by decide,rfl⟩
  have second : (graph false).writes 2 ⟨0,0⟩ 2 := by
    refine ⟨store 1 .whole 2,rfl,access .whole 2,rfl,?_⟩
    exact (access_range .whole 2 2 ⟨0,0⟩).mpr ⟨rfl,by decide,by decide,rfl⟩
  have overlap : (graph false).virtualOverlap 0 2 := by
    exact ⟨store 0 .low 0,store 1 .whole 2,access .low 0,access .whole 2,rfl,rfl,
      Or.inr rfl,Or.inr rfl,⟨.global 0,0⟩,by decide,by decide⟩
  have weak : ¬(graph false).strong po 0 2 := by
    simp [ByteGraph.strong,graph,operation,store,MemoryOperation.morallyStrong,po,attributes,
      MemoryAttributes.effectiveScope]
  refine ⟨⟨⟨0,0⟩,⟨by decide,overlap,Or.inl ⟨⟨0,first⟩,Or.inr ⟨2,second⟩⟩⟩,
    (fun h=>h),(fun h=>h),weak⟩,?_⟩
  intro uniform
  have same:=uniform (store 0 .low 0) (store 1 .whole 2) (access .low 0) (access .whole 2)
    rfl rfl (Or.inr rfl) (Or.inr rfl)
  have impossible : (8 : Nat)=16:=same.2.2
  omega

private theorem coarse_cases (id : Nat) (op : MemoryOperation Nat)
    (found : (graph true).operation id=some op) :
    (id=0 ∧ op=store 0 .whole 0) ∨ (id=2 ∧ op=store 1 .whole 2) ∨ (id=3 ∧ op=reader) := by
  rcases id with _ | (_ | (_ | (_ | tail))) <;> simp_all [graph,operation]

theorem coarse_no_mixed : (graph true).noMixedSizeRace po cause := by
  intro x y race
  rcases race with ⟨byte,⟨_,overlap,_⟩,_,_,_⟩
  obtain ⟨m,n,a,b,foundM,foundN,chosenA,chosenB,address,insideA,insideB⟩:=overlap
  rcases coarse_cases x m foundM with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases coarse_cases y n foundN with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    simp only [store,reader,Option.some.injEq,reduceCtorEq,false_or,or_false] at chosenA chosenB
    subst a
    subst b
  all_goals first
    | (have lowerA:=insideA.2.1;have upperA:=insideA.2.2
       have lowerB:=insideB.2.1;have upperB:=insideB.2.2
       norm_num [access,Slice.footprint] at lowerA upperA lowerB upperB
       omega)
    | (intro u v aa bb hu hv hca hcb
       have sameU:=Option.some.inj hu
       have sameV:=Option.some.inj hv
       subst u
       subst v
       simp only [store,reader,Option.some.injEq,reduceCtorEq,false_or,or_false] at hca hcb
       subst aa
       subst bb
       exact ⟨rfl,rfl,rfl⟩)

/-- Identical byte payloads do not imply identical global memory guarantees:
merging only weak operations can enable the global guard and reject a read
that was unrestricted in the finer graph. No full ISA counterexample claimed. -/
theorem coalescing_changes_global_guarantees :
    (graph false).MemoryAxioms po cause ∧
      (graph true).noMixedSizeRace po cause ∧ ¬(graph true).MemoryAxioms po cause := by
  refine ⟨?_,coarse_no_mixed,?_⟩
  · intro applicable
    exact False.elim (fine_is_mixed.2 (applicable 0 2 fine_is_mixed.1))
  · intro laws
    exact missing_source true (laws coarse_no_mixed).sources

#print axioms same_first_write_bytes
#print axioms coalescing_changes_global_guarantees
end PTX.Model.Tests.AccessCoalescing
