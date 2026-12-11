import Tests.Execution.TensorMapHistory.ProducerProof
import Tests.Execution.TensorMapHistory.HistoryProof
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model.Tests.TensorMapHistory
namespace ReplacementSelfSource

/-- Diagnostic collapsed projection of the preparation-shape record. This is
only a byte graph, NOT the two separate facets emitted by the interpreter. Initialization is
arbitrary; the selected read comes from the operation's own unchanged write. -/
def operation : MemoryOperation SymbolicByte := (replacement newMap).operation (thread 0)

def bytePresent (byte : PhysicalByte) : Prop :=
  ∃ value,(descriptorAccess newMap).atPhysical (memory 0).layout byte value

noncomputable def graph (initial : InitialMemory) : ByteGraph SymbolicByte where
  layout := (memory 0).layout
  initial := initial
  operation := fun id=>if id=0 then some operation else none
  rf := fun byte source read=>bytePresent byte ∧ source=.event 0 ∧ read=0
  co := fun byte source target=>bytePresent byte ∧ source=.initial ∧ target=.event 0

theorem operation_read_write :
    operation.read=some (descriptorAccess newMap) ∧
    operation.write=some (descriptorAccess newMap) := ⟨rfl,rfl⟩

theorem operation_well_formed : operation.wellFormed :=
  (replacement_valid newMap).wellFormed

theorem reads_iff (initial : InitialMemory) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph initial).reads id byte value ↔
      id=0 ∧ (descriptorAccess newMap).atPhysical (memory 0).layout byte value := by
  by_cases zero:id=0
  · subst id
    simp [ByteGraph.reads,graph,ByteGraph.layoutAt,MemoryOperation.reads,operation_read_write.1]
  · simp [ByteGraph.reads,graph,zero]

theorem writes_iff (initial : InitialMemory) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph initial).writes id byte value ↔
      id=0 ∧ (descriptorAccess newMap).atPhysical (memory 0).layout byte value := by
  by_cases zero:id=0
  · subst id
    simp [ByteGraph.writes,graph,ByteGraph.layoutAt,MemoryOperation.writes,operation_read_write.2]
  · simp [ByteGraph.writes,graph,zero]

theorem no_strong (initial : InitialMemory) (x y : Nat) :
    ¬(graph initial).strong (fun _ _=>False) x y := by
  rintro ⟨first,last,foundFirst,foundLast,strong⟩
  have firstEq:first=operation := by
    by_cases zero:x=0
    · simpa [graph,zero] using foundFirst.symm
    · simp [graph,zero] at foundFirst
  have lastEq:last=operation := by
    by_cases zero:y=0
    · simpa [graph,zero] using foundLast.symm
    · simp [graph,zero] at foundLast
  subst first
  subst last
  rcases strong.1 with impossible | impossible | ⟨sx,sy,scope,_⟩
  · exact impossible
  · exact impossible
  · change (none : Option Scope)=some sx at scope
    cases scope

theorem no_race (initial : InitialMemory) (x y : Nat) :
    ¬(graph initial).dataRace (fun _ _=>False) (fun _ _ _=>False) x y := by
  rintro ⟨byte,⟨different,_,conflict⟩,_⟩
  rcases conflict with ⟨⟨vx,wx⟩,⟨vy,ry⟩ | ⟨vy,wy⟩⟩ | ⟨⟨vx,rx⟩,⟨vy,wy⟩⟩
  · exact different (((writes_iff initial x byte vx).mp wx).1.trans
      ((reads_iff initial y byte vy).mp ry).1.symm)
  · exact different (((writes_iff initial x byte vx).mp wx).1.trans
      ((writes_iff initial y byte vy).mp wy).1.symm)
  · exact different (((reads_iff initial x byte vx).mp rx).1.trans
      ((writes_iff initial y byte vy).mp wy).1.symm)

theorem no_mixed (initial : InitialMemory) :
    (graph initial).noMixedSizeRace (fun _ _=>False) (fun _ _ _=>False) := by
  intro x y race
  exact False.elim (no_race initial x y race)

/-- All eleven enabled memory fields permit the self-source in this collapsed byte
projection. No global mixed-size guard is disabled. This does NOT assert
CandidateConstraints or Consistent for an actual whole execution; the
interpreter emits distinct read/write identities with internal source order. -/
theorem enabled_laws (initial : InitialMemory) :
    (graph initial).EnabledMemoryLaws (fun _ _=>False) (fun _ _ _=>False) := by
  constructor
  · intro read byte reading _
    obtain ⟨value,readValue⟩:=reading
    obtain ⟨rfl,present⟩:=(reads_iff initial read byte value).mp readValue
    refine ⟨.event 0,⟨value,(writes_iff initial 0 byte value).mpr ⟨rfl,present⟩⟩,
      ⟨⟨value,present⟩,rfl,rfl⟩,?_⟩
    intro other chosen
    exact chosen.2.1
  · intro read byte source value reading _ chosen
    obtain ⟨rfl,present⟩:=(reads_iff initial read byte value).mp reading
    rw [chosen.2.1]
    exact (writes_iff initial 0 byte value).mpr ⟨rfl,present⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rintro byte source ⟨_,rfl,impossible⟩
      cases impossible
    · rintro byte first middle last ⟨_,_,rfl⟩ ⟨_,impossible,_⟩
      cases impossible
    · rintro byte source target ⟨⟨value,present⟩,rfl,rfl⟩
      exact ⟨⟨initial byte,rfl⟩,⟨value,(writes_iff initial 0 byte value).mpr ⟨rfl,present⟩⟩⟩
    · intro byte write value writing
      obtain ⟨rfl,present⟩:=(writes_iff initial write byte value).mp writing
      exact ⟨⟨value,present⟩,rfl,rfl⟩
  · intro byte x y vx vy different wx wy _
    exact False.elim (different (((writes_iff initial x byte vx).mp wx).1.trans
      ((writes_iff initial y byte vy).mp wy).1.symm))
  · intro byte x y race
    exact False.elim (no_race initial x y ⟨byte,race⟩)
  · intro x y byte vx vy wx wy impossible
    exact False.elim impossible
  · intro read write byte other source strong
    exact False.elim (no_strong initial read write strong)
  · intro atom write byte other source _ strong
    exact False.elim (no_strong initial atom write strong)
  · intro slice _ id path
    have impossible : Rel.Subset
        (Rel.restrict (Rel.union (fun _ _ : Nat=>False)
          (Rel.inter ((graph initial).strong (fun _ _=>False)) (graph initial).communication)) slice)
        (fun _ _=>False) := by
      rintro x y ⟨_,edge,_⟩
      rcases edge with bad | ⟨strong,_⟩
      · exact bad
      · exact no_strong initial x y strong
    exact Rel.tc_of_transitive (fun {_ _ _} bad _=>bad) (Rel.tc_mono impossible path)
  · intro read write byte _ _ impossible
    exact False.elim impossible
  · intro write read byte source value _ _ impossible
    exact False.elim impossible

theorem memory_axioms (initial : InitialMemory) :
    (graph initial).MemoryAxioms (fun _ _=>False) (fun _ _ _=>False) :=
  fun _=>enabled_laws initial

theorem own_source_selected (initial : InitialMemory) (byte : PhysicalByte)
    (present : bytePresent byte) : (graph initial).rf byte (.event 0) 0 :=
  ⟨present,rfl,rfl⟩

/-- The boundary is nonempty and uses this fixture's real old descriptor
image. Even a different initial fragment does not rule out this self-source
at the memory-component level alone. The complete history remains separate. -/
theorem actual_initial_image_boundary (first second : BitVec 64) :
    let g:=graph (inputImage first second)
    g.MemoryAxioms (fun _ _=>False) (fun _ _ _=>False) ∧
    g.noMixedSizeRace (fun _ _=>False) (fun _ _ _=>False) ∧
    ∃ byte value,g.reads 0 byte value ∧ g.initial byte≠value ∧ g.rf byte (.event 0) 0 := by
  have present : (descriptorAccess newMap).atPhysical (memory 0).layout ⟨0,0⟩
      (.tensorMapFragment newMap ⟨0,by decide⟩) := by
    refine ⟨⟨.global 0,256⟩,?_,rfl⟩
    exact (descriptorAccess newMap).atAddress_byteAt ⟨0,by decide⟩
  refine ⟨memory_axioms _,no_mixed _,⟨0,0⟩,.tensorMapFragment newMap ⟨0,by decide⟩,
    (reads_iff _ _ _ _).mpr ⟨rfl,present⟩,?_,own_source_selected _ _ ⟨_,present⟩⟩
  change SymbolicByte.tensorMapFragment oldMap ⟨0,by decide⟩≠
    SymbolicByte.tensorMapFragment newMap ⟨0,by decide⟩
  intro same
  have base:=congrArg TensorMap2D.base (SymbolicByte.tensorMapFragment.inj same).1
  have different : (512 : BitVec 64)≠1024 := by decide
  exact different base

#print axioms operation_well_formed
#print axioms enabled_laws
#print axioms no_mixed
#print axioms memory_axioms
#print axioms own_source_selected
#print axioms actual_initial_image_boundary
end ReplacementSelfSource
end PTX.Model.Tests.TensorMapHistory
