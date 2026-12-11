import Common.Proof.Correspondence.ShuffleProtocolCorrespondence

namespace PTX.Model.PaperShuffle

/-- A peer is an actual shuffle event from the requested thread and
generation, with the receiving instruction's mode and member mask. Neither
the lane-local offset/clamp nor the peer's input is prescribed here. -/
def QualifiedPeer (graph : ExecutionGraph SymbolicByte) (matching : ShuffleMatching)
    (generation : Nat) (receiver : ShuffleRecord) (thread : ThreadId) (id : Nat) : Prop :=
  ∃ point record, SyncEvent graph id point record ∧ point.thread = thread ∧
    matching.generation id = generation ∧ receiver.mode = record.mode ∧
    receiver.control.members = record.control.members

/-- A real same-generation peer and the model's strict earlier-generation
exit exemption are mutually exclusive. This uses actual event evidence,
not the fact that a completed kernel eventually has thread-exit events. -/
theorem peer_not_exempt {graph : ExecutionGraph SymbolicByte} {matching : ShuffleMatching}
    {generation : Nat} {receiver : ShuffleRecord} {thread : ThreadId} {id : Nat}
    (peer : QualifiedPeer graph matching generation receiver thread id) :
    ¬Exempt graph matching thread generation := by
  rintro exempt
  obtain ⟨point, record, actual, sameThread, sameGeneration, _⟩ := peer
  have earlier := exempt.2 id point record actual sameThread
  omega

/-- Readiness, qualifier agreement and same-thread uniqueness jointly give
one qualified actual peer for a launched member that is not exit-exempt.
Unlike a value rule alone, this conclusion constructs the source event. -/
theorem FullRules.member_peer {graph : ExecutionGraph SymbolicByte}
    {geometry : LaunchGeometry} {matching : ShuffleMatching}
    (rules : FullRules graph geometry matching) {id : Nat} {point : ProgramPoint}
    {record : ShuffleRecord} (actual : SyncEvent graph id point record)
    {thread : ThreadId} (launched : thread ∈ geometry.threads)
    (warp : SameWarp thread point.thread) (member : Includes record.control thread.lane)
    (notExempt : ¬Exempt graph matching thread (matching.generation id)) :
    ∃! other, QualifiedPeer graph matching (matching.generation id) record thread other := by
  obtain ⟨other, otherPoint, otherRecord, found, sameThread, sameGeneration⟩ :=
    (rules.ready id point record actual thread launched warp member).resolve_right notExempt
  have peerWarp : SameWarp point.thread otherPoint.thread := by
    rw [sameThread]
    exact ⟨warp.1.symm, warp.2.symm⟩
  have qualifiers := rules.qualifiers id other point otherPoint record otherRecord
    actual found peerWarp sameGeneration.symm
  refine ⟨other, ⟨otherPoint, otherRecord, found, sameThread, sameGeneration, qualifiers⟩, ?_⟩
  intro candidate peer
  obtain ⟨candidatePoint, candidateRecord, candidateFound, candidateThread,
    candidateGeneration, _⟩ := peer
  exact rules.uniqueLane candidate other candidatePoint otherPoint candidateRecord otherRecord
    candidateFound found (candidateThread.trans sameThread.symm)
    (candidateGeneration.trans sameGeneration.symm)

/-- The two readiness outcomes are exclusive, not a choice that can hide a
same-generation participant behind its eventual exit event. -/
theorem FullRules.member_rendezvous {graph : ExecutionGraph SymbolicByte}
    {geometry : LaunchGeometry} {matching : ShuffleMatching}
    (rules : FullRules graph geometry matching) {id : Nat} {point : ProgramPoint}
    {record : ShuffleRecord} (actual : SyncEvent graph id point record)
    {thread : ThreadId} (launched : thread ∈ geometry.threads)
    (warp : SameWarp thread point.thread) (member : Includes record.control thread.lane) :
    ((∃! other, QualifiedPeer graph matching (matching.generation id) record thread other) ∧
      ¬Exempt graph matching thread (matching.generation id)) ∨
    (Exempt graph matching thread (matching.generation id) ∧
      ¬∃ other, QualifiedPeer graph matching (matching.generation id) record thread other) := by
  classical
  by_cases exempt : Exempt graph matching thread (matching.generation id)
  · right
    refine ⟨exempt, ?_⟩
    rintro ⟨other, peer⟩
    exact peer_not_exempt peer exempt
  · exact Or.inl ⟨rules.member_peer actual launched warp member exempt, exempt⟩

/-- If that member is the independently specified ISA source lane, the
receiver's arbitrary Oracle result equals the unique actual peer's input.
No peer event or correct Oracle answer is assumed as an extra premise. -/
theorem FullRules.selected_member_input {graph : ExecutionGraph SymbolicByte}
    {geometry : LaunchGeometry} {matching : ShuffleMatching}
    (rules : FullRules graph geometry matching) {id : Nat} {point : ProgramPoint}
    {record : ShuffleRecord} (actual : SyncEvent graph id point record)
    {thread : ThreadId} (launched : thread ∈ geometry.threads)
    (warp : SameWarp thread point.thread) (member : Includes record.control thread.lane)
    (notExempt : ¬Exempt graph matching thread (matching.generation id))
    (source : (thread.lane.val : Int) = SourceLane record.mode point.thread.lane record.control) :
    ∃! other, QualifiedPeer graph matching (matching.generation id) record thread other ∧
      ∃ otherPoint otherRecord, SyncEvent graph other otherPoint otherRecord ∧
        otherPoint.thread = thread ∧ record.output = otherRecord.input := by
  obtain ⟨other, peer, unique⟩ := rules.member_peer actual launched warp member notExempt
  obtain ⟨otherPoint, otherRecord, found, sameThread, sameGeneration, qualifiers⟩ := peer
  have peerWarp : SameWarp point.thread otherPoint.thread := by
    rw [sameThread]
    exact ⟨warp.1.symm, warp.2.symm⟩
  have value := rules.value id other point otherPoint record otherRecord actual found
    peerWarp sameGeneration.symm (by simpa only [sameThread] using source)
    (by simpa only [sameThread] using member)
  exact ⟨other, ⟨⟨otherPoint, otherRecord, found, sameThread, sameGeneration, qualifiers⟩,
      otherPoint, otherRecord, found, sameThread, value⟩,
    fun candidate evidence => unique candidate evidence.1⟩

/-- The quantified member/selected-source consequence used for checking the
existing protocol. This is a derived property, not a new consistency field
or a hardware convergence/scheduling assertion. -/
def MemberCommunication (graph : ExecutionGraph SymbolicByte)
    (geometry : LaunchGeometry) (matching : ShuffleMatching) : Prop :=
  ∀ id point record, SyncEvent graph id point record →
    ∀ thread, thread ∈ geometry.threads → SameWarp thread point.thread →
      Includes record.control thread.lane →
      ¬Exempt graph matching thread (matching.generation id) →
      (∃! other, QualifiedPeer graph matching (matching.generation id) record thread other) ∧
      ((thread.lane.val : Int) = SourceLane record.mode point.thread.lane record.control →
        ∃! other, QualifiedPeer graph matching (matching.generation id) record thread other ∧
          ∃ otherPoint otherRecord, SyncEvent graph other otherPoint otherRecord ∧
            otherPoint.thread = thread ∧ record.output = otherRecord.input)

theorem FullRules.member_communication {graph : ExecutionGraph SymbolicByte}
    {geometry : LaunchGeometry} {matching : ShuffleMatching}
    (rules : FullRules graph geometry matching) : MemberCommunication graph geometry matching := by
  intro id point record actual thread launched warp member notExempt
  exact ⟨rules.member_peer actual launched warp member notExempt,
    fun source => rules.selected_member_input actual launched warp member notExempt source⟩

#print axioms peer_not_exempt
#print axioms FullRules.member_peer
#print axioms FullRules.member_rendezvous
#print axioms FullRules.selected_member_input
#print axioms FullRules.member_communication
end PTX.Model.PaperShuffle

namespace PTX.Model

/-- Both context forms retain the SAME unified witness and its generation
map. Streams use each actual launch's existing protocol projection. -/
theorem CandidateConstraints.shuffle_member_communication (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph =>
        PaperShuffle.MemberCommunication graph snapshot.kernel.geometry witness.shuffles) := by
  have protocol := checks.paper_shuffle context witness
  cases context with
  | single observed => exact protocol.member_communication
  | stream trace memory =>
    intro snapshot member
    exact (protocol snapshot member).member_communication

theorem Consistent.shuffle_member_communication (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph =>
          PaperShuffle.MemberCommunication graph snapshot.kernel.geometry witness.shuffles) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.shuffle_member_communication context witness⟩

#print axioms CandidateConstraints.shuffle_member_communication
#print axioms Consistent.shuffle_member_communication
end PTX.Model
