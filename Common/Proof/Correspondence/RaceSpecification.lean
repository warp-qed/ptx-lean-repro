import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.ByteGraph
variable {Byte : Type}

/-- Operation-level projection used only for representation comparison.
This does not replace the computed, non-transitive byte cause. -/
def ByteUnionCause (cause : PhysicalByte → Rel Nat) : Rel Nat :=
  fun x y=>∃ byte,cause byte x y

/-- Conflict plus absence of causality anywhere on the operation pair.
This is an explicit operation-level comparison, not a claim that the
entire ISA causality relation has already been reconstructed. -/
def OperationRaceSpecification (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (x y : Nat) : Prop :=
  g.VirtualConflictSpecification x y ∧
    ¬ByteUnionCause cause x y ∧ ¬ByteUnionCause cause y x ∧ ¬g.strong po x y

/-- Byte-local race detection contains operation-level races for the same
graph and projected cause. Allocation/shape are required only at the
compared endpoints; no global race-freedom is assumed. -/
theorem operation_race_implies_dataRace (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (x y : Nat)
    (wellFormed : ∀ id op,(id=x ∨ id=y) → g.operation id=some op → op.wellFormed)
    (allocated : ∀ id op access,(id=x ∨ id=y) → g.operation id=some op →
      (op.read=some access ∨ op.write=some access) → access.footprint.allocated g.layout)
    (race : g.OperationRaceSpecification po cause x y)
    (fixed : g.eventLayouts=none := by first | assumption | rfl) :
    g.dataRace po cause x y := by
  rcases g with ⟨layout,initial,operation,rf,co,contexts⟩
  cases fixed
  let g : ByteGraph Byte := ⟨layout,initial,operation,rf,co,none⟩

  obtain ⟨conflict,forward,backward,weak⟩:=race
  obtain ⟨byte,atByte⟩:=
    (g.conflict_iff_virtual_specification x y wellFormed allocated).mpr conflict
  exact ⟨byte,atByte,fun h=>forward ⟨byte,h⟩,fun h=>backward ⟨byte,h⟩,weak⟩

/-- Equality needs an additional transfer property: a causal edge anywhere
on a conflicting pair must hold at every byte where that pair conflicts.
The actual integrated cause is NOT assumed to satisfy this property. -/
theorem dataRace_iff_operation_race_of_uniform_cause
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (x y : Nat)
    (wellFormed : ∀ id op,(id=x ∨ id=y) → g.operation id=some op → op.wellFormed)
    (allocated : ∀ id op access,(id=x ∨ id=y) → g.operation id=some op →
      (op.read=some access ∨ op.write=some access) → access.footprint.allocated g.layout)
    (transfer : ∀ byte,g.conflictAt byte x y →
      (ByteUnionCause cause x y → cause byte x y) ∧
      (ByteUnionCause cause y x → cause byte y x))
    (fixed : g.eventLayouts=none := by first | assumption | rfl) :
    g.dataRace po cause x y ↔ g.OperationRaceSpecification po cause x y := by
  rcases g with ⟨layout,initial,operation,rf,co,contexts⟩
  cases fixed
  let g : ByteGraph Byte := ⟨layout,initial,operation,rf,co,none⟩

  constructor
  · rintro ⟨byte,conflict,forward,backward,weak⟩
    refine ⟨(g.conflict_iff_virtual_specification x y wellFormed allocated).mp ⟨byte,conflict⟩,
      fun h=>forward ((transfer byte conflict).1 h),
      fun h=>backward ((transfer byte conflict).2 h),weak⟩
  · exact g.operation_race_implies_dataRace po cause x y wellFormed allocated

/-- Therefore the model's global no-mixed-size guard implies the analogous
guard based on projected operation races. The converse needs more evidence
and is intentionally not asserted or added to Kernel Pre. -/
theorem noMixedSizeRace_implies_operation_guard
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (wellFormed : ∀ id op,g.operation id=some op → op.wellFormed)
    (allocated : ∀ id op access,g.operation id=some op →
      (op.read=some access ∨ op.write=some access) → access.footprint.allocated g.layout)
    (guard : g.noMixedSizeRace po cause)
    (fixed : g.eventLayouts=none := by first | assumption | rfl) :
    ∀ x y,g.OperationRaceSpecification po cause x y → g.uniformSize x y := by
  rcases g with ⟨layout,initial,operation,rf,co,contexts⟩
  cases fixed
  let g : ByteGraph Byte := ⟨layout,initial,operation,rf,co,none⟩

  intro x y race
  apply guard x y
  exact g.operation_race_implies_dataRace po cause x y
    (fun id op _ h=>wellFormed id op h)
    (fun id op access _ h facet=>allocated id op access h facet) race

/-- The paper's two taint cases, with the explicitly projected
operation-race comparison substituted for byte-local race detection.
It is a comparison predicate, never the runtime taint definition. -/
def OperationTaintSpecification (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (read : Nat) (byte : PhysicalByte) : Prop :=
  (∃ write value,g.writes write byte value ∧
    g.OperationRaceSpecification po cause read write ∧ g.uniformSize read write) ∨
  (∃ write other value otherValue,g.writes write byte value ∧
    g.writes other byte otherValue ∧
    g.OperationRaceSpecification po cause write other ∧ g.uniformSize write other)

/-- For the same mapped, well-formed graph, projected operation taint is
included in actual byte-model taint. This comparison alone does not prove
inclusion of full memory-law bundles: their coherence-race constraints
also depend on the exact byte race relation. -/
theorem operation_taint_implies_tainted (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (wellFormed : ∀ id op,g.operation id=some op → op.wellFormed)
    (allocated : ∀ id op access,g.operation id=some op →
      (op.read=some access ∨ op.write=some access) → access.footprint.allocated g.layout)
    (read : Nat) (byte : PhysicalByte)
    (taint : g.OperationTaintSpecification po cause read byte)
    (fixed : g.eventLayouts=none := by first | assumption | rfl) :
    g.tainted po cause read byte := by
  rcases g with ⟨layout,initial,operation,rf,co,contexts⟩
  cases fixed
  let g : ByteGraph Byte := ⟨layout,initial,operation,rf,co,none⟩

  have race (x y : Nat) (h : g.OperationRaceSpecification po cause x y) :
      g.dataRace po cause x y :=
    g.operation_race_implies_dataRace po cause x y
      (fun id op _ found=>wellFormed id op found)
      (fun id op access _ found facet=>allocated id op access found facet) h
  rcases taint with ⟨write,value,writing,racing,uniform⟩ |
    ⟨write,other,value,otherValue,writing,otherWriting,racing,uniform⟩
  · exact Or.inl ⟨write,value,writing,race read write racing,uniform⟩
  · exact Or.inr ⟨write,other,value,otherValue,writing,otherWriting,
      race write other racing,uniform⟩

#print axioms operation_taint_implies_tainted
#print axioms operation_race_implies_dataRace
#print axioms dataRace_iff_operation_race_of_uniform_cause
#print axioms noMixedSizeRace_implies_operation_guard
end PTX.Model.ByteGraph
