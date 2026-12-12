import Common.Proof.Witness.ForwardSingleWriterSourceRules
import Common.Proof.Witness.IndependentWriterWitnessRules
import Common.Proof.Relations.PlainAcquireReleaseRules

namespace PTX.Model.ForwardSingleWriterCandidate
variable {K : KernelLaunch}

noncomputable abbrev baseGraph (e : ObservedExecution K) := IndependentWriterWitness.baseGraph e

/-- Actual finite-execution facts used to construct ONE candidate witness.
These conditions are not a Kernel Pre or a different Consistent. Release
and acquire events are explicitly allowed, with their real communication. -/
structure Evidence (e : ObservedExecution K) : Prop where
  complete : e.execution.Complete
  plain : (baseGraph e).PlainEvents
  ownership : (baseGraph e).eventOwnership
  points : (baseGraph e).uniqueProgramPoints
  poForward : ∀ x y, (baseGraph e).po x y → x < y
  completionForward : ∀ x y, (baseGraph e).completionSW x y → x < y
  memory : ForwardSingleWriter.Evidence (baseGraph e).toByteGraph

noncomputable def witness (e : ObservedExecution K) : ConsistencyWitness :=
  {rf := ForwardSingleWriter.rf (baseGraph e).toByteGraph
   co := ForwardSingleWriter.co (baseGraph e).toByteGraph
   sc := fun _ _ => False
   barriers := ⟨fun _ => 0⟩
   mbarriers := ExecutionGraph.emptyMBarrierMatching
   shuffles := ⟨fun _ => 0⟩
   mma := ⟨fun _ => 0⟩
   ldMatrix := ⟨fun _ => 0⟩
   wgmma := ⟨fun _ => 0⟩
   wgmmaControls := ⟨fun _ => 0⟩}

noncomputable def graph (e : ObservedExecution K) := (witness e).graph e

variable (e : ObservedExecution K) (facts : Evidence e)
local notation "g" => graph e
local notation "b" => baseGraph e

include facts

theorem cause_forward : ∀ byte x y, (witness e).cause e byte x y → x < y := by
  exact ExecutionGraph.PlainEvents.cause_forward_with_communication g facts.plain
    (witness e).barriers (witness e).mbarriers facts.poForward
    (fun _ _ h => False.elim h) facts.completionForward
    (fun byte x y selected => ForwardSingleWriter.rf_forward (b).toByteGraph byte x y selected)

omit facts in
theorem rf_endpoints : (g).rfEndpoints := by
  intro byte source read selected
  refine ⟨selected.2, ?_⟩
  rw [selected.1]
  exact ForwardSingleWriter.selected_source_exists (b).toByteGraph byte read

omit facts in
theorem co_endpoints : (g).coEndpoints := ForwardSingleWriter.co_endpoints (b).toByteGraph

theorem memory_axioms : (g).toByteGraph.MemoryAxioms (g).po ((witness e).cause e) :=
  ForwardSingleWriter.memory_axioms (b).toByteGraph facts.memory (g).po ((witness e).cause e)
    facts.poForward (cause_forward e facts)

theorem sc_structure : (g).SCStructure := by
  have noSC : ∀ id, ¬(g).isSC id := by
    rintro id ⟨event, found, scope, kind⟩
    have ordinary := facts.plain id event found
    simp only [PlainEvent, kind] at ordinary
    exact ordinary.2
  refine ⟨?_, ?_, ?_⟩
  · intro id path
    have empty : ∀ x y : Nat, ¬Rel.TC (fun _ _ : Nat => False) x y := by
      intro x y edge
      induction edge with
      | edge impossible => exact impossible
      | tail _ impossible _ => exact impossible
    exact empty id id path
  · intro x y impossible
    exact False.elim impossible
  · intro x y _ actual _ _
    exact False.elim (noSC x actual)

/-- The existing22 fields are assembled on the SAME observed execution.
No assumed desired Oracle,output or noRelease premise enters this builder. -/
theorem candidate_constraints : CandidateConstraints e (witness e) := by
  have plain : (g).PlainEvents := facts.plain
  refine
    {hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead g plain)
     faultFree := ExecutionCandidate.complete_faultFree _ facts.complete
     ownership := facts.ownership
     programPoints := facts.points
     asyncIdentities := ExecutionGraph.PlainEvents.async_identities g plain
     asyncSlots := ExecutionGraph.PlainEvents.async_origins_unique g plain
     readsFromEndpoints := rf_endpoints e
     coherenceEndpoints := co_endpoints e
     scStructure := sc_structure e facts
     proxyFenceForms := ?_
     fullBarrierArrivals := ?_
     fullBarrierReturns := ?_
     barriers := ExecutionGraph.PlainEvents.barriers g plain K.geometry (witness e).barriers
     mbarriers := ExecutionGraph.PlainEvents.mbarriers g plain
     mbarrierSerialization := ExecutionGraph.empty_mbarrier_serialization ((witness e).base e)
     bulkCompletion := ExecutionGraph.PlainEvents.bulk_completion g plain
     copyMBarrierCompletion := ExecutionGraph.PlainEvents.copy_mbarrier_completion g plain
     shuffles := ExecutionGraph.PlainEvents.shuffles g plain K.geometry (witness e).shuffles
     mma := ExecutionGraph.PlainEvents.mma g plain K.geometry (witness e).mma
     ldMatrix := ExecutionGraph.PlainEvents.ldMatrix g plain K.geometry (witness e).ldMatrix
     wgmma := ExecutionGraph.PlainEvents.wgmma g plain e.execution
       (witness e).wgmma (witness e).wgmmaControls ((witness e).cause e)
     memory := memory_axioms e facts}
  · intro id point fence found
    change (g).proxyFence? id = some (point,fence) at found
    rw [ExecutionGraph.PlainEvents.no_proxyFence g plain] at found
    cases found
  · intro id point use found
    change (g).barrierArrival? id = some (point,use) at found
    rw [ExecutionGraph.PlainEvents.no_barrierArrival g plain] at found
    cases found
  · intro id point use found
    change (g).barrierReturn? id = some (point,use) at found
    rw [ExecutionGraph.PlainEvents.no_barrierReturn g plain] at found
    cases found

theorem consistent (admitted : KernelAdmitted K) : Consistent e :=
  ⟨admitted, ⟨witness e, candidate_constraints e facts⟩⟩

#print axioms cause_forward
#print axioms rf_endpoints
#print axioms co_endpoints
#print axioms memory_axioms
#print axioms sc_structure
#print axioms candidate_constraints
#print axioms consistent
end PTX.Model.ForwardSingleWriterCandidate
