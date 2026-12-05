import Kernels.HopperMatmul.DescriptorBootstrapSourceTransferProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Evidence from the evaluator,not a choice of completion or phase in a
consistency witness. The original stage1 expect-tx remains2304; this A copy
contributes2240 and the corresponding B copy64. -/
structure A1CompletionEvidence {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (w : ConsistencyWitness) where
  state : MachineState
  next : MachineState
  transfer : TmaTransfer params (coord params 0) (e.execution.oracle (coord params 0))
    (initialTmaSpec 1 0) state next
  mapRead : MachineState.readTensorMap2D (e.execution.oracle (coord params 0)) state.query=.ok (alternativeMap 0)
  retained : next.events⊆e.execution.threadEvents (coord params 0)
  issue : Nat
  complete : Nat
  issueHere : (w.graph e).asyncIssue? issue=some
    (⟨(geometry params).threadId (coord params 0),state.instruction,0,0⟩,
      ⟨⟨(geometry params).threadId (coord params 0),state.instruction,0⟩,
        .mbarrier (objectAddress params (coord params 0) 1) 2240⟩)
  completeHere : (w.graph e).event? complete=some
    ⟨.asynchronous ((geometry params).threadId (coord params 0)) state.instruction 0 1121,
      .mbarrier ⟨objectAddress params (coord params 0) 1,.release,.cluster,.update (.completeTx 2240) none⟩⟩
  own : (w.graph e).bulkCompleteTxOf issue complete

/-- Preserve the evaluator snapshot while packaging its own issue and
completion evidence. This is proof construction,not an acceptance rule. -/
theorem completion_evidence_of_transfer
    {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (w : ConsistencyWitness)
    (state next : MachineState)
    (transfer : TmaTransfer params (coord params 0) (e.execution.oracle (coord params 0)) (initialTmaSpec 1 0) state next)
    (mapRead : MachineState.readTensorMap2D (e.execution.oracle (coord params 0)) state.query=.ok (alternativeMap 0))
    (retained : next.events⊆e.execution.threadEvents (coord params 0)) :
    ∃ copy : A1CompletionEvidence e w,copy.state=state:=by
  obtain ⟨barrier,issue,complete,address,issueHere,completeHere,own⟩:=
    transfer.own_completion_in_same_graph e w (coord params 0) state next _ _ mapRead retained
  have barrierEq:=Except.ok.inj (address.symm.trans
    (initial_tma_completion_address params (coord params 0) state 1 0 (alternativeMap 0)))
  subst barrier
  refine ⟨⟨state,next,transfer,mapRead,retained,issue,complete,?_,?_,own⟩,rfl⟩
  · simp only [ExecutionGraph.asyncIssue?,issueHere]
    rfl
  · simpa only [show (alternativeMap 0).elements=560 from by decide,
      show (alternativeMap 0).transferBytes=2240 from by decide] using completeHere

theorem investigation_A1_completion_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness) :
    Nonempty (A1CompletionEvidence e w):=by
  obtain ⟨state,next,transfer,mapRead,retained⟩:=investigation_A1_transfer_exists profile initial a b pre answers tail
  have actualTransfer : TmaTransfer params (coord params 0) (e.execution.oracle (coord params 0))
      (initialTmaSpec 1 0) state next:=by rw [same];exact transfer
  have actualMap : MachineState.readTensorMap2D (e.execution.oracle (coord params 0)) state.query=
      .ok (alternativeMap 0):=by rw [same];exact mapRead
  have actualRetained : next.events⊆e.execution.threadEvents (coord params 0):=by rw [same];exact retained
  obtain ⟨copy,source⟩:=completion_evidence_of_transfer e w state next actualTransfer actualMap actualRetained
  exact ⟨copy⟩

theorem investigation_A1_completion_with_clock
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness) :
    ∃ copy : A1CompletionEvidence e w,copy.state.instruction=17:=by
  obtain ⟨state,next,transfer,mapRead,clock,retained⟩:=investigation_A1_transfer_with_clock profile initial a b pre answers tail
  have actualTransfer : TmaTransfer params (coord params 0) (e.execution.oracle (coord params 0))
      (initialTmaSpec 1 0) state next:=by rw [same];exact transfer
  have actualMap : MachineState.readTensorMap2D (e.execution.oracle (coord params 0)) state.query=
      .ok (alternativeMap 0):=by rw [same];exact mapRead
  have actualRetained : next.events⊆e.execution.threadEvents (coord params 0):=by rw [same];exact retained
  obtain ⟨copy,source⟩:=completion_evidence_of_transfer e w state next actualTransfer actualMap actualRetained
  exact ⟨copy,by rw [source];exact clock⟩

/-- Once a caller supplies the SAME graph's existing completion protocol,
no unrelated implicit completion can stand in for this source copy. -/
theorem A1CompletionEvidence.unique {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (evidence : A1CompletionEvidence e w) (rules : (w.graph e).BulkCompletionProtocol)
    (other : Nat) (completion : (w.graph e).bulkCompleteTxOf evidence.issue other) :
    other=evidence.complete:=rules.unique evidence.issue other evidence.complete completion evidence.own

#print axioms completion_evidence_of_transfer
#print axioms investigation_A1_completion_with_clock
#print axioms investigation_A1_completion_exists
#print axioms A1CompletionEvidence.unique
end HopperMatmul.DescriptorBootstrap
