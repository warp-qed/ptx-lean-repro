import Common.Proof

namespace PTX.Model.ForwardSingleWriter
universe u
variable {Byte : Type u}
set_option autoImplicit false

/-- A concrete witness construction,not a runtime ordering axiom. Unlike
the all-writers-before-all-reads construction,this source depends on the
read's identity and retains W0 before a future unique writer. -/
noncomputable def selectedSource (g : ByteGraph Byte) (byte : PhysicalByte) (read : Nat) : WriteSource := by
  classical
  exact if h : ∃ write value,write<read ∧ g.writes write byte value
    then .event (Classical.choose h) else .initial

noncomputable def rf (g : ByteGraph Byte) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource g byte read ∧ g.readsByte read byte

def co (g : ByteGraph Byte) (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ write value,target=.event write ∧ g.writes write byte value

/-- Only relation fields are chosen;actual operations,per-event layouts
and the initial image are retained exactly. This is a proof component and
does not replace ExecutionContext or Consistent. -/
noncomputable def realized (g : ByteGraph Byte) : ByteGraph Byte :=
  {g with rf:=rf g,co:=co g}

/-- Concrete execution facts required before using this construction.
These are not added to any Kernel Pre:the consumer must prove the real
payload of EVERY read and its order relative to the real unique writer. -/
structure Evidence (g : ByteGraph Byte) : Prop where
  singleWriter : ∀ x y byte vx vy,g.writes x byte vx → g.writes y byte vy → x=y ∧ vx=vy
  payload : ∀ read byte value,g.reads read byte value →
    (value=g.initial byte ∧ ∀ write written,g.writes write byte written → ¬write<read) ∨
      ∃ write,write<read ∧ g.writes write byte value

variable (g : ByteGraph Byte) (facts : Evidence g)
include facts

omit facts in
theorem selected_source_exists (byte : PhysicalByte) (read : Nat) :
    g.sourceExists byte (selectedSource g byte read) := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨value,_,written⟩:=Classical.choose_spec h
    exact ⟨value,written⟩
  · exact ⟨g.initial byte,rfl⟩

theorem selected_source_of_prior_write (write read : Nat) (byte : PhysicalByte) (value : Byte)
    (before : write<read) (written : g.writes write byte value) :
    selectedSource g byte read=.event write := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨otherValue,_,otherWritten⟩:=Classical.choose_spec h
    exact congrArg WriteSource.event (facts.singleWriter _ _ _ _ _ otherWritten written).1
  · rename_i absent
    exact False.elim (absent ⟨write,value,before,written⟩)

omit facts in
theorem selected_event_is_prior (byte : PhysicalByte) (read write : Nat)
    (selected : selectedSource g byte read=.event write) :
    ∃ value,g.writes write byte value ∧ write<read := by
  unfold selectedSource at selected
  split at selected
  · rename_i h
    obtain ⟨value,before,written⟩:=Classical.choose_spec h
    have same:=WriteSource.event.inj selected
    exact ⟨value,same ▸ written,same ▸ before⟩
  · cases selected

omit facts in
theorem source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (realized g).ReadSourceLaw po cause := by
  intro read byte reading _
  refine ⟨selectedSource g byte read,selected_source_exists g byte read,⟨rfl,reading⟩,?_⟩
  intro other otherSource
  exact otherSource.1

theorem values (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (realized g).ValueAgreement po cause := by
  intro read byte source value reading _ selected
  have sourceSame : source=selectedSource g byte read:=selected.1
  rw [sourceSame]
  cases chosen : selectedSource g byte read with
  | initial=>
    rcases facts.payload read byte value reading with ⟨equal,_⟩ | ⟨write,before,written⟩
    · exact equal.symm
    · have impossible:=selected_source_of_prior_write g facts write read byte value before written
      rw [chosen] at impossible
      cases impossible
  | event write=>
    obtain ⟨writtenValue,written,before⟩:=selected_event_is_prior g byte read write chosen
    rcases facts.payload read byte value reading with ⟨_,noPrior⟩ | ⟨other,_,otherWritten⟩
    · exact False.elim (noPrior write writtenValue written before)
    · have payloadSame:=(facts.singleWriter write other byte writtenValue value written otherWritten).2
      rw [←payloadSame]
      exact written

omit facts in
theorem rf_forward (byte : PhysicalByte) (write read : Nat)
    (selected : (realized g).rf byte (.event write) read) : write<read :=
  (selected_event_is_prior g byte read write selected.1.symm).choose_spec.2

omit facts in
theorem co_endpoints : ∀ byte source target,(realized g).co byte source target →
    (realized g).sourceExists byte source ∧ (realized g).sourceExists byte target := by
  rintro byte source target ⟨rfl,write,value,rfl,written⟩
  exact ⟨⟨g.initial byte,rfl⟩,⟨value,written⟩⟩

omit facts in
theorem coherence_structure : (realized g).CoherenceStructure := by
  refine ⟨?_,?_,co_endpoints g,?_⟩
  · rintro byte source ⟨rfl,write,value,equal,_⟩
    cases equal
  · rintro byte source middle target ⟨rfl,write,value,rfl,_⟩ next
    cases next.1
  · intro byte write value written
    exact ⟨rfl,write,value,rfl,written⟩

theorem from_read_forward (byte : PhysicalByte) (read write : Nat) (different : read≠write)
    (edge : (realized g).fr byte read write) : read<write := by
  obtain ⟨source,selected,ordered⟩:=edge
  obtain ⟨sourceInitial,actual,value,targetSame,written⟩:=ordered
  subst source
  have same : write=actual:=WriteSource.event.inj targetSame
  subst actual
  have notPrior : ¬write<read := by
    intro before
    have expected:=selected_source_of_prior_write g facts write read byte value before written
    have impossible : WriteSource.initial=.event write:=selected.1.trans expected
    cases impossible
  omega

theorem communication_forward (x y : Nat) (edge : (realized g).communication x y) : x<y := by
  obtain ⟨byte,edge⟩:=edge
  rcases edge with selected | ordered | ⟨different,fromRead⟩
  · exact rf_forward g byte x y selected
  · cases ordered.1
  · exact from_read_forward g facts byte x y different fromRead

theorem sc_per_location (po : Rel Nat) (poForward : ∀ x y,po x y → x<y) :
    (realized g).SCPerLocation po := by
  intro slice _ id path
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ path
  rintro x y ⟨_,edge,_⟩
  rcases edge with ordered | ⟨_,communicated⟩
  · exact poForward x y ordered
  · exact communication_forward g facts x y communicated

theorem single_copy (po : Rel Nat) : (realized g).SingleCopyAtomicity po := by
  rintro read write byte other source _ _ ⟨value,written⟩ selected ⟨rfl,actual,otherValue,targetSame,otherWritten⟩ selectedInitial
  have same : write=actual:=WriteSource.event.inj targetSame
  subst actual
  have before:=rf_forward g byte write read selected
  have expected:=selected_source_of_prior_write g facts write read other otherValue before otherWritten
  have impossible : WriteSource.initial=.event write:=selectedInitial.1.trans expected
  cases impossible

omit facts in
theorem rmw_atomicity (po : Rel Nat) : (realized g).RMWAtomicity po := by
  intro atom write byte other source _ _ _ _ ordered
  cases ordered.1

theorem comparability (po : Rel Nat) : (realized g).CoherenceComparability po := by
  intro byte x y vx vy different left right _
  exact False.elim (different (facts.singleWriter x y byte vx vy left right).1)

omit facts in
theorem co_races (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (realized g).CoherenceRaceFreedom po cause := by
  intro byte x y _
  constructor <;> intro edge <;> cases edge.1

theorem coherence_axiom (cause : PhysicalByte → Rel Nat)
    (causeForward : ∀ byte x y,cause byte x y → x<y) :
    (realized g).CoherenceAxiom cause := by
  intro x y byte vx vy left right caused
  have same:=(facts.singleWriter x y byte vx vy left right).1
  have before:=causeForward byte x y caused
  omega

omit facts in
theorem read_before_write (cause : PhysicalByte → Rel Nat)
    (causeForward : ∀ byte x y,cause byte x y → x<y) :
    (realized g).CausalityReadBeforeWrite cause := by
  intro read write byte _ _ caused selected
  have before:=causeForward byte read write caused
  have backward:=rf_forward g byte write read selected
  omega

theorem write_before_read (cause : PhysicalByte → Rel Nat)
    (causeForward : ∀ byte x y,cause byte x y → x<y) :
    (realized g).CausalityWriteBeforeRead cause := by
  rintro write read byte source value written _ caused ⟨rfl,actual,otherValue,targetSame,otherWritten⟩ selected
  have same : write=actual:=WriteSource.event.inj targetSame
  subst actual
  have expected:=selected_source_of_prior_write g facts write read byte value (causeForward byte write read caused) written
  have impossible : WriteSource.initial=.event write:=selected.1.trans expected
  cases impossible

/-- The original guarded eleven memory fields are discharged for this
concrete construction. Po/cause order and actual payload evidence remain
consumer obligations;this theorem is not a full consistency certificate. -/
theorem memory_axioms (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (poForward : ∀ x y,po x y → x<y)
    (causeForward : ∀ byte x y,cause byte x y → x<y) :
    (realized g).MemoryAxioms po cause := by
  intro _
  exact ⟨source_law g po cause,values g facts po cause,coherence_structure g,
    comparability g facts po,co_races g po cause,coherence_axiom g facts cause causeForward,
    single_copy g facts po,rmw_atomicity g po,sc_per_location g facts po poForward,
    read_before_write g cause causeForward,write_before_read g facts cause causeForward⟩

#print axioms selected_source_exists
#print axioms selected_source_of_prior_write
#print axioms selected_event_is_prior
#print axioms source_law
#print axioms values
#print axioms rf_forward
#print axioms co_endpoints
#print axioms coherence_structure
#print axioms from_read_forward
#print axioms communication_forward
#print axioms sc_per_location
#print axioms single_copy
#print axioms rmw_atomicity
#print axioms comparability
#print axioms co_races
#print axioms coherence_axiom
#print axioms read_before_write
#print axioms write_before_read
#print axioms memory_axioms
end PTX.Model.ForwardSingleWriter
