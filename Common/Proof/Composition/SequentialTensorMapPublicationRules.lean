import Common.Proof.Composition.SequentialMemoryOrderingRules
import Common.Proof.Correspondence.TensormapFenceGuardSpecification
import Common.Proof.Relations.TensormapCauseRules

namespace PTX.Model.SequentialTrace

/-- A shared history contains the real events of its original common runs.
No source admission or selected Consistent execution is needed for this
proxy-record invariant. Foreign layouts do not alter the fence records. -/
theorem events_proxy_fence_validity {stages : List SequentialStage}
    {incoming final : InitialMemory} (trace : SequentialTrace stages incoming final) :
    MachineState.ProxyFenceEventsValid trace.events := by
  induction trace with
  | nil memory=>
    intro event fence member selected
    simp only [events_nil,List.not_mem_nil] at member
  | cons head tail ih=>
    intro event fence member selected
    rw [events_cons] at member
    rcases List.mem_append.mp member with first | later
    · exact head.events_proxy_fence_validity event fence first selected
    · exact ih event fence later selected

#print axioms events_proxy_fence_validity
end PTX.Model.SequentialTrace

namespace PTX.Model.ConsistencyWitness
variable {stages : List SequentialStage} {incoming final : InitialMemory}

/-- The REAL stream API edge connects a producer's directional release to a
consumer's directional acquire in the same computed base. The endpoint byte,
proxy,mutual scopes,acquire range,consumer CTA and alias path are retained.
This is a derived propagation rule,not a stream admission predicate. -/
theorem stream_tensormap_publication (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (write release finish start acquire read : Nat)
    (source destination : ByteAddress)
    (writer : (w.graph (.stream trace memory)).accessesAddress write source byte)
    (reader : (w.graph (.stream trace memory)).accessesAddress read destination byte)
    (generic : (w.graph (.stream trace memory)).memoryProxy write .generic)
    (tensormap : (w.graph (.stream trace memory)).memoryProxy read .tensormap)
    (fences : (w.graph (.stream trace memory)).directionalProxyFences
      release acquire source destination)
    (consumer : (w.graph (.stream trace memory)).sameCTA acquire read)
    (writeRelease : w.base (.stream trace memory) write release)
    (releaseFinish : w.base (.stream trace memory) release finish)
    (api : trace.apiSW finish start)
    (startAcquire : w.base (.stream trace memory) start acquire)
    (aliasPath : (w.graph (.stream trace memory)).directionalProxyAliasPath
      (w.base (.stream trace memory)) write release acquire source destination)
    (acquireRead : w.base (.stream trace memory) acquire read) :
    w.cause (.stream trace memory) byte write read := by
  have releaseAcquire : w.base (.stream trace memory) release acquire :=
    w.stream_base_transitive trace memory releaseFinish
      (w.stream_base_transitive trace memory
        (w.actual_api_into_stream_base trace memory finish start api) startAcquire)
  have publication : (w.graph (.stream trace memory)).directionalProxyPreservedBase
      (w.base (.stream trace memory)) byte write read :=
    ⟨source,destination,release,acquire,writer,reader,generic,tensormap,fences,
      consumer,writeRelease,Or.inl releaseAcquire,aliasPath,acquireRead⟩
  exact Or.inl (Or.inl (Or.inl (Or.inr publication)))

/-- The same candidate's original guarded Causality law rules out every
coherence-earlier descriptor source once the explicit publication path above
has been established. There is no initialization reset or cached-value filter.
CandidateConstraints is used deliberately: admission of mutable global
TMA streams is a separate pending obligation. -/
theorem stream_published_tensormap_excludes_earlier_source (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (accepted : CandidateConstraints (.stream trace memory) w)
    (noMixed : (w.graph (.stream trace memory)).toByteGraph.noMixedSizeRace
      (w.graph (.stream trace memory)).po (w.cause (.stream trace memory)))
    (byte : PhysicalByte) (write read : Nat) (written : SymbolicByte)
    (actualWrite : (w.graph (.stream trace memory)).toByteGraph.writes write byte written)
    (actualRead : (w.graph (.stream trace memory)).toByteGraph.readsByte read byte)
    (published : w.cause (.stream trace memory) byte write read)
    (source : WriteSource)
    (earlier : (w.graph (.stream trace memory)).co byte source (.event write)) :
    ¬(w.graph (.stream trace memory)).rf byte source read := by
  exact (accepted.enabled_memory_laws noMixed).writeBeforeRead
    write read byte source written actualWrite actualRead published earlier

/-- Initialization is a particular older source;the edge is supplied by the
same memory laws,not a user-provided descriptor-freshness assumption. -/
theorem stream_published_tensormap_excludes_initial (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (accepted : CandidateConstraints (.stream trace memory) w)
    (noMixed : (w.graph (.stream trace memory)).toByteGraph.noMixedSizeRace
      (w.graph (.stream trace memory)).po (w.cause (.stream trace memory)))
    (byte : PhysicalByte) (write read : Nat) (written : SymbolicByte)
    (actualWrite : (w.graph (.stream trace memory)).toByteGraph.writes write byte written)
    (actualRead : (w.graph (.stream trace memory)).toByteGraph.readsByte read byte)
    (published : w.cause (.stream trace memory) byte write read) :
    ¬(w.graph (.stream trace memory)).rf byte .initial read := by
  have laws:=accepted.enabled_memory_laws noMixed
  exact w.stream_published_tensormap_excludes_earlier_source trace memory accepted noMixed
    byte write read written actualWrite actualRead published .initial
    (laws.coherenceStructure.2.2.2 byte write written actualWrite)


/-- The FINAL shared-history cause,including actual API/output-cut edges
and Observation prefixes,still requires a real ranged acquire for every
generic→tensormap propagation. This is derived from actual run provenance;
it does not assume the publication gate or filter Oracle descriptor values. -/
theorem stream_tensormap_cause_requires_acquire_range (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (write read : Nat)
    (generic : (w.graph (.stream trace memory)).memoryProxy write .generic)
    (tensormap : (w.graph (.stream trace memory)).memoryProxy read .tensormap)
    (cause : w.cause (.stream trace memory) byte write read) :
    ∃ acquire point fence range address,
      (w.graph (.stream trace memory)).proxyFence? acquire=some (point,fence) ∧
      fence.mode=.acquire ∧ fence.range=some range ∧ range.size=128 ∧
      range.contains address ∧
      (w.graph (.stream trace memory)).accessesAddress read address byte ∧
      (w.graph (.stream trace memory)).sameCTA acquire read := by
  have valid : MachineState.ProxyFenceEventsValid (w.graph (.stream trace memory)).events :=
    trace.events_proxy_fence_validity
  exact (w.graph (.stream trace memory)).generic_tensormap_causeForBaseAndSync_requires_acquire_range
    valid w.mbarriers (w.base (.stream trace memory)) (w.synchronization (.stream trace memory))
    byte write read generic tensormap cause

#print axioms stream_tensormap_cause_requires_acquire_range

#print axioms stream_tensormap_publication
#print axioms stream_published_tensormap_excludes_earlier_source
#print axioms stream_published_tensormap_excludes_initial
end PTX.Model.ConsistencyWitness
