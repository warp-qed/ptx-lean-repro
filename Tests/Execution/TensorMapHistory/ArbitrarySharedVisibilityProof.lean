import Tests.Execution.TensorMapHistory.ArbitrarySharedReadOrderProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Any event-local address of physical shared allocation6 retains the same
consumer CTA and exact byte offset;cross-launch private aliases are excluded. -/
theorem arbitrary_consumer_shared_address (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (mapped : (witness.graph (.stream trace memoryPlan)).layoutAt id address=some byte)
    (shared : byte.allocation=6) :
    address.space=.shared (thread 1).cta ∧ byte.offset=address.offset.toNat := by
  obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness id address byte mapped
  rcases classification with ⟨_,allocation⟩ | ⟨_,allocation,_⟩ | ⟨space,allocation,offset,_⟩
  · omega
  · omega
  · have same : grid=1:=by omega
    subst grid
    exact ⟨space,offset⟩

/-- Every actual TMA shared write precedes every actual shared read of its
physical byte,via the original nontransitive bulk-completion cause branch.
This uses the SAME full constraint witness and no memory-law/noMixed premise. -/
theorem actual_shared_write_read_cause (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (write read : Nat) (byte : PhysicalByte) (written observed : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes write byte written)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed)
    (shared : byte.allocation=6) : witness.cause (.stream trace memoryPlan) byte write read := by
  obtain ⟨writeOp,writeFound,writeAccess,writeFacet,writeAddress,writePayload,writeMapped⟩:=writing
  obtain ⟨readOp,readFound,readAccess,readFacet,readAddress,readPayload,readMapped⟩:=reading
  change (witness.graph (.stream trace memoryPlan)).memory? write=some writeOp at writeFound
  change (witness.graph (.stream trace memoryPlan)).memory? read=some readOp at readFound
  have writeInside : writeAccess.footprint.contains writeAddress := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at writePayload
  have readInside : readAccess.footprint.contains readAddress := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at readPayload
  have writeClass:=arbitrary_consumer_shared_address profile trace witness write writeAddress byte writeMapped shared
  have readClass:=arbitrary_consumer_shared_address profile trace witness read readAddress byte readMapped shared
  have writeShared:=writeInside.1.symm.trans writeClass.1
  have readShared:=readInside.1.symm.trans readClass.1
  obtain ⟨map,rounds,_,projected,anchors,issue,_,linked,_,_,acquired⟩:=
    accepted_actual_acquiring_completion profile trace complete witness constraints
  obtain ⟨event,lookup,identity,proxy⟩:=complete_stream_shared_write_identity profile trace complete witness
    write writeOp writeAccess writeFound writeFacet writeShared
  have effect:=actual_completion_data_effect profile trace witness map rounds anchors issue linked write event lookup identity
  have done:=acquired write effect (by rw [writeFound];rfl)
  have tail:=actual_shared_read_after_wait profile trace complete witness map rounds projected anchors read readOp readAccess
    readFound readFacet readShared
  have equal : writeAddress=readAddress := by
    have spaces:=writeClass.1.trans readClass.1.symm
    have offsets : writeAddress.offset=readAddress.offset := by
      apply BitVec.eq_of_toNat_eq
      exact writeClass.2.symm.trans readClass.2
    cases writeAddress
    cases readAddress
    simp_all
  have sourceAccess : (witness.graph (.stream trace memoryPlan)).accessesAddress write writeAddress byte:=
    ⟨writeMapped,writeOp,writeAccess,writeFound,Or.inr writeFacet,writeInside⟩
  have destinationAccess : (witness.graph (.stream trace memoryPlan)).accessesAddress read readAddress byte:=
    ⟨readMapped,readOp,readAccess,readFound,Or.inl readFacet,readInside⟩
  exact Or.inl (Or.inr (Or.inl ⟨anchors.waited.id,writeAddress,readAddress,done,sourceAccess,destinationAccess,
    ⟨writeOp,writeFound,proxy⟩,Or.inl tail.2,Or.inl ⟨equal,witness.stream_po_into_base trace memoryPlan _ _ tail.1⟩⟩))

/-- Both orientations of an actual shared read/write pair are excluded from
raceAt by the derived byte cause;no taint/expected-value assumption is used. -/
theorem actual_shared_write_read_not_races (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (write read : Nat) (byte : PhysicalByte) (written observed : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes write byte written)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed)
    (shared : byte.allocation=6) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.raceAt
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) byte write read ∧
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.raceAt
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) byte read write := by
  have cause:=actual_shared_write_read_cause profile trace complete witness constraints write read byte written observed writing reading shared
  exact ⟨fun race=>race.2.1 cause,fun race=>race.2.2.1 cause⟩

#print axioms arbitrary_consumer_shared_address
#print axioms actual_shared_write_read_cause
#print axioms actual_shared_write_read_not_races
end PTX.Model.Tests.TensorMapHistory
