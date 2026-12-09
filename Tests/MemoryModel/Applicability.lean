import Common.Proof.Correspondence.ReadValueSpecification
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.Tests.MemoryApplicability
open PTX.Model

/-- ByteGraph applicability regression only. These relations are supplied
explicitly; this is not a source/step/Complete execution witness. -/
def wide : MemoryAccess Nat:=⟨⟨.global 0,0,4,by decide,by decide⟩,fun _=>1⟩
def narrow : MemoryAccess Nat:=⟨⟨.global 0,2,2,by decide,by decide⟩,fun _=>2⟩
def isolated : MemoryAccess Nat:=⟨⟨.global 0,8,1,by decide,by decide⟩,fun _=>9⟩
def participant (block : Nat) : Participant:=.gpuThread ⟨⟨⟨0,0,0⟩,block⟩,0,0⟩
def attributes : MemoryAttributes:=⟨.weak,none,.generic⟩
def first : MemoryOperation Nat:=⟨participant 0,.store,attributes,none,some wide⟩
def second : MemoryOperation Nat:=⟨participant 1,.store,attributes,none,some narrow⟩
def reader : MemoryOperation Nat:=⟨participant 2,.load,attributes,some isolated,none⟩
def operation (id : Nat) : Option (MemoryOperation Nat):=
  if id=0 then some first else if id=1 then some second else if id=2 then some reader else none
def layout (address : ByteAddress) : Option PhysicalByte:=
  if address.space=.global 0 then some ⟨0,address.offset.toNat⟩ else none
def graph : ByteGraph Nat:=⟨layout,fun _=>0,operation,fun _ _ _=>False,fun _ _ _=>False,none⟩
def po (_ _ : Nat) : Prop:=False
def unordered (_ : PhysicalByte) (_ _ : Nat) : Prop:=False
def ordered (_ : PhysicalByte) (x y : Nat) : Prop:=x<y
def sharedByte : PhysicalByte:=⟨0,2⟩
def isolatedByte : PhysicalByte:=⟨0,8⟩

theorem first_writes : graph.writes 0 sharedByte 1 := by
  refine ⟨first,rfl,wide,rfl,⟨.global 0,2⟩,?_,rfl⟩
  exact wide.atAddress_byteAt ⟨2,by decide⟩
theorem second_writes : graph.writes 1 sharedByte 2 := by
  refine ⟨second,rfl,narrow,rfl,⟨.global 0,2⟩,?_,rfl⟩
  exact narrow.atAddress_byteAt ⟨0,by decide⟩
theorem isolated_reads : graph.reads 2 isolatedByte 9 := by
  refine ⟨reader,rfl,isolated,rfl,⟨.global 0,8⟩,?_,rfl⟩
  exact isolated.atAddress_byteAt ⟨0,by decide⟩

theorem partial_overlap : graph.virtualOverlap 0 1 := by
  exact ⟨first,second,wide,narrow,rfl,rfl,Or.inr rfl,Or.inr rfl,
    ⟨.global 0,2⟩,by decide,by decide⟩
theorem not_uniform : ¬graph.uniformSize 0 1 := by
  intro uniform
  have equal:=uniform first second wide narrow rfl rfl (Or.inr rfl) (Or.inr rfl)
  have impossible : 4=2:=equal.2.2
  omega
theorem not_strong : ¬graph.strong po 0 1 := by
  simp [ByteGraph.strong,graph,operation,first,second,MemoryOperation.morallyStrong,
    po,attributes,MemoryAttributes.effectiveScope]

private theorem small_access_cannot_touch_isolated (access : MemoryAccess Nat)
    (small : access.footprint.base.toNat+access.footprint.size≤4) (value : Nat) :
    ¬access.atPhysical layout isolatedByte value := by
  rintro ⟨address,hit,physical⟩
  have inside : access.footprint.contains address:=by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at hit
  have offset : address.offset.toNat=8:=by
    unfold layout at physical
    split at physical
    · have equal:=Option.some.inj physical
      exact congrArg PhysicalByte.offset equal
    · cases physical
  have bound:=inside.2.2
  omega

theorem no_write_to_isolated (id value : Nat) : ¬graph.writes id isolatedByte value := by
  rintro ⟨op,found,access,selected,hit⟩
  by_cases h0 : id=0
  · subst id
    have equal : op=first:=Option.some.inj found.symm
    subst op
    have equal : access=wide:=Option.some.inj selected.symm
    subst access
    exact small_access_cannot_touch_isolated wide (by decide) value hit
  · by_cases h1 : id=1
    · subst id
      have equal : op=second:=Option.some.inj found.symm
      subst op
      have equal : access=narrow:=Option.some.inj selected.symm
      subst access
      exact small_access_cannot_touch_isolated narrow (by decide) value hit
    · by_cases h2 : id=2
      · subst id
        have equal : op=reader:=Option.some.inj found.symm
        subst op
        cases selected
      · simp [graph,operation,h0,h1,h2] at found

theorem isolated_untainted (cause : PhysicalByte → Rel Nat) :
    ¬graph.tainted po cause 2 isolatedByte := by
  rintro (⟨write,value,writing,rest⟩ | ⟨write,other,value,otherValue,writing,rest⟩)
  · exact no_write_to_isolated write value writing
  · exact no_write_to_isolated write value writing

theorem partial_unordered_is_mixed : graph.dataRace po unordered 0 1 := by
  refine ⟨sharedByte,⟨by decide,partial_overlap,?_⟩,?_,?_,not_strong⟩
  · exact Or.inl ⟨⟨1,first_writes⟩,Or.inr ⟨2,second_writes⟩⟩
  · exact id
  · exact id

theorem missing_isolated_source (cause : PhysicalByte → Rel Nat) :
    ¬graph.ReadSourceLaw po cause := by
  intro sources
  obtain ⟨source,existsSource,selected,unique⟩:=
    sources 2 isolatedByte ⟨9,isolated_reads⟩ (isolated_untainted cause)
  exact selected

/-- A mixed-size race anywhere disables this paper memory-law bundle even
for a different, untainted byte. This does not certify full consistency. -/
theorem mixed_global_guard_disables_unrelated_read_law :
    graph.MemoryAxioms po unordered ∧ ¬graph.ReadSourceLaw po unordered ∧
      ¬graph.tainted po unordered 2 isolatedByte := by
  refine ⟨?_,missing_isolated_source unordered,isolated_untainted unordered⟩
  intro applicable
  exact False.elim (not_uniform (applicable 0 1 partial_unordered_is_mixed))

/-- Partial overlap alone is not a mixed-size data race: actual causal
comparability prevents the race, retaining the memory-law obligation. -/
theorem ordered_partial_overlap_retains_guard :
    graph.virtualOverlap 0 1 ∧ ¬graph.uniformSize 0 1 ∧
      graph.noMixedSizeRace po ordered ∧ ¬graph.MemoryAxioms po ordered := by
  have applicable : graph.noMixedSizeRace po ordered:=by
    intro x y race
    obtain ⟨byte,conflict,notForward,notBackward,notStrong⟩:=race
    have different:=conflict.1
    change ¬x<y at notForward
    change ¬y<x at notBackward
    omega
  refine ⟨partial_overlap,not_uniform,applicable,?_⟩
  intro laws
  exact missing_isolated_source ordered (laws applicable).sources

#print axioms mixed_global_guard_disables_unrelated_read_law
#print axioms ordered_partial_overlap_retains_guard
end PTX.Model.Tests.MemoryApplicability
