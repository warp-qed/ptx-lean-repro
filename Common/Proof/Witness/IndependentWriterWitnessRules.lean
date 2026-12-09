import Common.Proof
namespace PTX.Model
namespace IndependentWriterWitness

variable {K : KernelLaunch}
noncomputable def baseGraph (e : ObservedExecution K) : ExecutionGraph SymbolicByte :=
  e.toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

/-- Obligations on the actual graph, before choosing rf/co. No consistency
assumption is used to construct the witness. In particular every read payload
must already be justified by initialization of an unwritten byte or by its
unique actual writer, and each such writer must precede every read of that byte.
This lemma is inapplicable to RMW counters and overwritten scratch buffers. -/
structure Evidence (e : ObservedExecution K) : Prop where
  complete : e.execution.Complete
  plain : (baseGraph e).PlainEvents
  ownership : (baseGraph e).eventOwnership
  points : (baseGraph e).uniqueProgramPoints
  noRelease : ∀ id event,(baseGraph e).event? id=some event → event.hasRelease=false
  poForward : ∀ x y,(baseGraph e).po x y → x<y
  completionForward : ∀ x y,(baseGraph e).completionSW x y → x<y
  singleWriter : ∀ x y byte vx vy,
    (baseGraph e).toByteGraph.writes x byte vx →
    (baseGraph e).toByteGraph.writes y byte vy → x=y ∧ vx=vy
  payload : ∀ read byte value,(baseGraph e).toByteGraph.reads read byte value →
    (value=K.initial byte ∧ ∀ write written,¬(baseGraph e).toByteGraph.writes write byte written) ∨
    ∃ write,(baseGraph e).toByteGraph.writes write byte value
  writeBeforeRead : ∀ write read byte written value,
    (baseGraph e).toByteGraph.writes write byte written →
    (baseGraph e).toByteGraph.reads read byte value → write<read

noncomputable def selectedSource (e : ObservedExecution K) (byte : PhysicalByte) : WriteSource := by
  classical
  exact if h : ∃ id value,(baseGraph e).toByteGraph.writes id byte value
    then .event (Classical.choose h) else .initial
noncomputable def rf (e : ObservedExecution K) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource e byte ∧ (baseGraph e).toByteGraph.readsByte read byte
noncomputable def co (e : ObservedExecution K) (byte : PhysicalByte)
    (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ id value,target=.event id ∧ (baseGraph e).toByteGraph.writes id byte value
noncomputable def witness (e : ObservedExecution K) : ConsistencyWitness :=
  { rf:=rf e
    co:=co e
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }
noncomputable def graph (e : ObservedExecution K) : ExecutionGraph SymbolicByte :=
  (witness e).graph e

variable (e : ObservedExecution K) (facts : Evidence e)
local notation "g" => graph e
local notation "b" => baseGraph e
include facts

omit facts in
theorem selected_source_exists (byte : PhysicalByte) :
    (b).toByteGraph.sourceExists byte (selectedSource e byte) := by
  unfold selectedSource
  split
  · rename_i h
    exact Classical.choose_spec h
  · exact ⟨K.initial byte,rfl⟩
theorem selected_source_of_write (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (b).toByteGraph.writes id byte value) :
    selectedSource e byte=.event id := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨other,hw⟩:=Classical.choose_spec h
    exact congrArg WriteSource.event ((facts.singleWriter _ _ _ _ _ hw written).1)
  · rename_i h
    exact False.elim (h ⟨id,value,written⟩)

omit facts in
theorem source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (g).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource e byte,selected_source_exists e byte,⟨rfl,hr⟩,?_⟩
  intro other hother
  exact hother.1

theorem values (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (g).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hread _ hrf
  have hs : source=selectedSource e byte:=hrf.1
  rw [hs]
  cases chosen : selectedSource e byte with
  | initial=>
    rcases facts.payload read byte value hread with ⟨hv,none⟩ | ⟨write,hw⟩
    · exact hv.symm
    · have eq:=selected_source_of_write e facts write byte value hw
      rw [chosen] at eq
      cases eq
  | event write=>
    have sourceExists:=selected_source_exists e byte
    rw [chosen] at sourceExists
    obtain ⟨written,hw⟩:=sourceExists
    rcases facts.payload read byte value hread with ⟨hv,none⟩ | ⟨other,ho⟩
    · exact False.elim (none write written hw)
    · have same:=(facts.singleWriter write other byte written value hw ho).2
      rw [←same]
      exact hw

omit facts in
theorem rf_endpoints : (g).rfEndpoints := by
  intro byte source read hrf
  refine ⟨hrf.2,?_⟩
  rw [hrf.1]
  exact selected_source_exists e byte

omit facts in
theorem co_endpoints : (g).coEndpoints := by
  rintro byte source target ⟨rfl,id,value,rfl,hw⟩
  exact ⟨⟨K.initial byte,rfl⟩,⟨value,hw⟩⟩

omit facts in
theorem coherence_structure : (g).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,co_endpoints e,?_⟩
  · rintro byte source ⟨rfl,id,value,he,hw⟩
    cases he
  · rintro byte source middle target ⟨rfl,id,value,rfl,hw⟩ hnext
    cases hnext.1
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩

theorem rf_forward (byte : PhysicalByte) (write read : Nat)
    (h : (g).rf byte (.event write) read) : write<read := by
  have hs : WriteSource.event write=selectedSource e byte:=h.1
  have sourceExists:=selected_source_exists e byte
  rw [←hs] at sourceExists
  obtain ⟨written,hw⟩:=sourceExists
  obtain ⟨value,hr⟩:=h.2
  exact facts.writeBeforeRead write read byte written value hw hr

theorem from_read_empty (byte : PhysicalByte) (read write : Nat)
    (h : (g).toByteGraph.fr byte read write) : False := by
  obtain ⟨source,hrf,hco⟩:=h
  obtain ⟨hsource,id,value,htarget,hw⟩:=hco
  subst source
  have hs:=selected_source_of_write e facts id byte value hw
  have eq : WriteSource.initial=.event id:=hrf.1.trans hs
  cases eq

theorem single_copy : (g).toByteGraph.SingleCopyAtomicity (g).po := by
  rintro read write byte other source _ _ ⟨value,hw⟩ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write e facts actual other written hwrite
  have eq : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases eq

omit facts in
theorem rmw_atomicity : (g).toByteGraph.RMWAtomicity (g).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1

theorem comparability : (g).toByteGraph.CoherenceComparability (g).po := by
  intro byte x y vx vy different hx hy _
  exact False.elim (different (facts.singleWriter x y byte vx vy hx hy).1)

omit facts in
theorem co_races (cause : PhysicalByte → Rel Nat) :
    (g).toByteGraph.CoherenceRaceFreedom (g).po cause := by
  intro byte x y _
  constructor <;> intro h <;> cases h.1

theorem communication_forward (x y : Nat) (h : (g).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,h⟩:=h
  rcases h with hr | hc | hf
  · exact rf_forward e facts byte x y hr
  · cases hc.1
  · exact False.elim (from_read_empty e facts byte x y hf.2)

theorem sc_per_location : (g).toByteGraph.SCPerLocation (g).po := by
  intro slice _ id path
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ path
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact facts.poForward x y hpo
  · exact communication_forward e facts x y hc

theorem cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (g).wgmmaAwareCause (witness e).barriers (witness e).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (g) facts.plain facts.noRelease
    (fun _ _ h=>h) facts.poForward facts.completionForward
    (rf_forward e facts) (witness e).barriers (witness e).mbarriers byte x y h

theorem coherence_axiom : (g).toByteGraph.CoherenceAxiom ((witness e).cause e) := by
  intro x y byte vx vy hx hy hc
  have eq:=(facts.singleWriter x y byte vx vy hx hy).1
  have lt:=cause_forward e facts byte x y hc
  omega

theorem read_before_write : (g).toByteGraph.CausalityReadBeforeWrite ((witness e).cause e) := by
  intro read write byte _ _ hc hrf
  have hf:=cause_forward e facts byte read write hc
  have hb:=rf_forward e facts byte write read hrf
  omega

theorem write_before_read : (g).toByteGraph.CausalityWriteBeforeRead ((witness e).cause e) := by
  rintro write read byte source value hw _ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write e facts actual byte written hwrite
  have eq : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases eq

theorem memory_axioms : (g).toByteGraph.MemoryAxioms (g).po ((witness e).cause e) := by
  intro _
  exact ⟨source_law e _ _,values e facts _ _,coherence_structure e,
    comparability e facts,co_races e _,coherence_axiom e facts,single_copy e facts,
    rmw_atomicity e,sc_per_location e facts,read_before_write e facts,write_before_read e facts⟩

theorem sc_structure : (g).SCStructure := by
  have noSC : ∀ id,¬(g).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=facts.plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have empty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>empty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem candidate_constraints : CandidateConstraints e (witness e) := by
  have plain : (g).PlainEvents:=facts.plain
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (g) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ facts.complete
      ownership:=facts.ownership
      programPoints:=facts.points
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (g) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (g) plain
      readsFromEndpoints:=rf_endpoints e
      coherenceEndpoints:=co_endpoints e
      scStructure:=sc_structure e facts
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (g) plain K.geometry (witness e).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (g) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((witness e).base e)
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (g) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (g) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (g) plain K.geometry (witness e).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (g) plain K.geometry (witness e).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (g) plain K.geometry (witness e).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (g) plain e.execution
        (witness e).wgmma (witness e).wgmmaControls ((witness e).cause e)
      memory:=memory_axioms e facts }
  · intro id point fence h
    change (g).proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence (g) plain] at h
    cases h
  · intro id point use h
    change (g).barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (g) plain] at h
    cases h
  · intro id point use h
    change (g).barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (g) plain] at h
    cases h

theorem consistent (admitted : KernelAdmitted K) : Consistent e :=
  ⟨admitted,⟨witness e,candidate_constraints e facts⟩⟩

#print axioms selected_source_exists
#print axioms selected_source_of_write
#print axioms source_law
#print axioms values
#print axioms rf_endpoints
#print axioms co_endpoints
#print axioms coherence_structure
#print axioms rf_forward
#print axioms from_read_empty
#print axioms single_copy
#print axioms rmw_atomicity
#print axioms comparability
#print axioms co_races
#print axioms communication_forward
#print axioms sc_per_location
#print axioms cause_forward
#print axioms coherence_axiom
#print axioms read_before_write
#print axioms write_before_read
#print axioms memory_axioms
#print axioms sc_structure
#print axioms candidate_constraints
#print axioms consistent
end IndependentWriterWitness
end PTX.Model
