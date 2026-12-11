import Common.Proof.Correspondence.LdMatrixSpecification

namespace PTX.Model.PaperLdMatrix

/-- Actual control event, independent of the protocol lookup helper. -/
def SyncEvent (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : LdMatrixRecord) : Prop :=
  graph.event? id = some ⟨.program point, .ldMatrix record⟩

/-- PTX m8n8.b16 fragment table: matrix selects eight address suppliers;
transpose exchanges source row/column. No common stride or row adjacency. -/
def RowAddress (count : LdMatrixCount) (transpose : Bool) (lane : Fin 32)
    (matrix : Fin count.registers) (half : Fin 2)
    (addresses : Fin 32 → Option ByteAddress) : Option ByteAddress :=
  let row := if transpose then 2 * (lane.val % 4) + half.val else lane.val / 4
  let column := if transpose then lane.val / 4 else 2 * (lane.val % 4) + half.val
  let supplier : Fin 32 := ⟨8 * matrix.val + row, by
    have bound := count.bounds
    dsimp [row]
    split <;> omega⟩
  (addresses supplier).map (fun address =>
    ⟨address.space, address.offset + BitVec.ofNat 64 (2 * column)⟩)

/-- Group metadata is stated at actual events. Dynamic instruction counters
are deliberately not equated across lanes; static PC and qualifiers are. -/
def Group (graph : ExecutionGraph SymbolicByte) (matching : LdMatrixMatching)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord) (group : LdMatrixGroup) : Prop :=
  ∀ lane, SyncEvent graph (group.id lane) (group.point lane) (group.record lane) ∧
    (group.point lane).thread.cta = point.thread.cta ∧
    (group.point lane).thread.warp = point.thread.warp ∧
    (group.point lane).thread.lane = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).pc = record.pc ∧
    (group.record lane).count = record.count ∧
    (group.record lane).transpose = record.transpose ∧
    (group.record lane).format = record.format

/-- All six retained matching fields, using actual controls and the ISA
row-address formula. Memory values still use original byte axioms; this
protocol does not introduce memory synchronization or atomicity. -/
structure FullRules (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : LdMatrixMatching) : Prop where
  form : ∀ id point record, SyncEvent graph id point record →
    record.format.isHalf = true ∧
      (point.thread.lane.val < 8 * record.count.registers →
        ∃ address, record.address = some address ∧ address.space = .shared point.thread.cta)
  rowAlignment : ∀ id point record, SyncEvent graph id point record →
    point.thread.lane.val < 8 * record.count.registers →
    ∀ address, record.address = some address → address.offset.toNat % 16 = 0
  complete : ∀ id point record, SyncEvent graph id point record →
    ∃ group, Group graph matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb, SyncEvent graph a p ra → SyncEvent graph b q rb →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb, SyncEvent graph a p ra → SyncEvent graph b q rb →
    graph.po a b → matching.generation a < matching.generation b
  sources : ∀ id point record group, SyncEvent graph id point record →
    Group graph matching id point record group → ∀ matrix half,
      some (record.source (ldMatrixComponentIndex record.count matrix half)) =
        RowAddress record.count record.transpose point.thread.lane matrix half
          (fun lane => (group.record lane).address)

theorem event_view (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : LdMatrixRecord) :
    graph.ldMatrix? id = some (point, record) ↔ SyncEvent graph id point record := by
  constructor
  · intro found
    unfold ExecutionGraph.ldMatrix? at found
    cases actual : graph.event? id with
    | none => simp [actual] at found
    | some event =>
        cases event with
        | mk origin kind =>
            cases origin <;> cases kind <;> simp_all [SyncEvent]
  · intro found
    unfold SyncEvent at found
    simp only [ExecutionGraph.ldMatrix?, found]

theorem group_iff (graph : ExecutionGraph SymbolicByte) (matching : LdMatrixMatching)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord) (group : LdMatrixGroup) :
    graph.validLdMatrixGroup matching id point record group ↔ Group graph matching id point record group := by
  simp only [ExecutionGraph.validLdMatrixGroup, Group, event_view]

theorem source_address_iff (count : LdMatrixCount) (transpose : Bool) (lane : Fin 32)
    (matrix : Fin count.registers) (half : Fin 2) (addresses : Fin 32 → Option ByteAddress) :
    ldMatrixExpectedAddress count transpose lane matrix half addresses =
      RowAddress count transpose lane matrix half addresses := rfl

theorem rules_iff (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : LdMatrixMatching) : graph.LdMatrixProtocol geometry matching ↔ FullRules graph geometry matching := by
  constructor
  · intro rules
    exact {
      form := by simpa only [event_view] using rules.form
      rowAlignment := by simpa only [event_view] using rules.rowAlignment
      complete := by simpa only [event_view, group_iff] using rules.complete
      unique := by simpa only [event_view] using rules.unique
      generationOrder := by simpa only [event_view] using rules.generationOrder
      sources := by simpa only [event_view, group_iff, source_address_iff] using rules.sources }
  · intro rules
    exact {
      form := by simpa only [event_view] using rules.form
      rowAlignment := by simpa only [event_view] using rules.rowAlignment
      complete := by simpa only [event_view, group_iff] using rules.complete
      unique := by simpa only [event_view] using rules.unique
      generationOrder := by simpa only [event_view] using rules.generationOrder
      sources := by simpa only [event_view, group_iff, source_address_iff] using rules.sources }

/-- The chosen full-warp group cannot silently select a different supplier
for the same lane/generation. All groups are compared on this actual graph. -/
theorem FullRules.group_ids_unique {graph : ExecutionGraph SymbolicByte}
    {geometry : LaunchGeometry} {matching : LdMatrixMatching}
    (rules : FullRules graph geometry matching) {id : Nat} {point : ProgramPoint}
    {record : LdMatrixRecord} {first last : LdMatrixGroup}
    (left : Group graph matching id point record first)
    (right : Group graph matching id point record last) (lane : Fin 32) :
    first.id lane = last.id lane := by
  obtain ⟨leftFound, leftCTA, leftWarp, leftLane, leftGeneration, _⟩ := left lane
  obtain ⟨rightFound, rightCTA, rightWarp, rightLane, rightGeneration, _⟩ := right lane
  have cta := leftCTA.trans rightCTA.symm
  have warp := leftWarp.trans rightWarp.symm
  have lanes := leftLane.trans rightLane.symm
  have sameThread : (first.point lane).thread = (last.point lane).thread := by
    cases l : (first.point lane).thread
    cases r : (last.point lane).thread
    simp_all
  exact rules.unique _ _ _ _ _ _ leftFound rightFound sameThread
    (leftGeneration.trans rightGeneration.symm)

/-- Successful actual execution emits the selected two-byte weak reads.
Row alignment is sixteen bytes; it is not an assertion of row atomicity.
The Oracle, prefix state, memory layout and all matrix counts remain arbitrary. -/
theorem eval_read_components (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : LdMatrixInstruction)
    (success : s.evalLdMatrix geometry thread environment oracle spec = .ok next) :
    ∃ d : MachineState.LdMatrixData spec, d.Valid s next geometry thread environment oracle ∧
      ∀ i : Fin (2 * spec.count.registers),
        d.readEvent s geometry thread i ∈ next.events ∧
        (d.accesses i).footprint.space = .shared (geometry.threadId thread).cta ∧
        (d.accesses i).footprint.size = 2 ∧
        (d.accesses i).footprint.base.toNat % 2 = 0 ∧
        ¬(d.readEvent s geometry thread i).strongRead ∧
        ¬(d.readEvent s geometry thread i).strongWrite := by
  obtain ⟨d, valid⟩ := MachineState.evalLdMatrix_data_provenance
    s next geometry thread environment oracle spec success
  have width : spec.format.bytes = 2 := by
    have half := valid.format
    cases h : spec.format <;> simp_all [FloatFormat.isHalf, FloatFormat.bytes]
  refine ⟨d, valid, ?_⟩
  intro i
  obtain ⟨baseValue, base, answer, pointer, made, space⟩ :=
    MachineState.ldMatrixDataAccess_provenance s geometry thread environment oracle
      spec d.values i (d.accesses i) (valid.accesses i)
  obtain ⟨address, resolved, accessSpace, accessBase, size, payload, positive,
      rawAligned, aligned, footprint, allocated⟩ := MachineState.makeMemoryAccess_sound
        environment (geometry.threadId thread) spec.space _ _ spec.format.bytes (d.accesses i) made
  refine ⟨?_, space, size.trans width, ?_, ?_, ?_⟩
  · rw [valid.nextState]
    exact d.read_mem s geometry thread i
  · simpa only [accessBase, width] using aligned
  · simp [MachineState.LdMatrixData.readEvent, Event.strongRead, Event.memory?,
      MemoryAttributes.effectiveScope]
  · simp [MachineState.LdMatrixData.readEvent, Event.strongWrite, Event.memory?]

#print axioms eval_read_components
#print axioms event_view
#print axioms group_iff
#print axioms source_address_iff
#print axioms rules_iff
#print axioms FullRules.group_ids_unique
end PTX.Model.PaperLdMatrix

namespace PTX.Model

theorem CandidateConstraints.paper_ldmatrix (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => PaperLdMatrix.FullRules graph snapshot.kernel.geometry witness.ldMatrix) := by
  cases context with
  | single observed => exact (PaperLdMatrix.rules_iff _ _ _).mp checks.ldMatrix
  | stream trace memory =>
      intro snapshot member
      exact (PaperLdMatrix.rules_iff _ _ _).mp (checks.ldMatrix snapshot member)

theorem Consistent.paper_ldmatrix (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => PaperLdMatrix.FullRules graph snapshot.kernel.geometry witness.ldMatrix) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.paper_ldmatrix context witness⟩

#print axioms CandidateConstraints.paper_ldmatrix
#print axioms Consistent.paper_ldmatrix
end PTX.Model
