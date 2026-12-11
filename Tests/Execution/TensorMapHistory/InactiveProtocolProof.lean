import Tests.Execution.TensorMapHistory.VocabularyProof
import Common.Proof.Composition.SequentialTensorMapPublicationRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history
namespace HistoryEvents
variable (g : ExecutionGraph SymbolicByte) (plain : HistoryEvents g)
include plain
theorem barriers (geometry : LaunchGeometry) (matching : BarrierMatching) :
    g.FullCTABarrierRules geometry matching := by
  constructor <;> intros <;> simp_all [ExecutionGraph.PairedBarrierReturns,HistoryEvents.no_barrierArrival g plain,HistoryEvents.no_barrierReturn g plain]

theorem shuffles (geometry : LaunchGeometry) (matching : ShuffleMatching) :
    g.ShuffleRules geometry matching := by
  constructor <;> intros <;> simp_all [HistoryEvents.no_shuffle g plain]

theorem mma (geometry : LaunchGeometry) (matching : Mma16816Matching) :
    g.Mma16816Protocol geometry matching := by
  constructor <;> intros <;> simp_all [HistoryEvents.no_mma16816 g plain]

theorem ldMatrix (geometry : LaunchGeometry) (matching : LdMatrixMatching) :
    g.LdMatrixProtocol geometry matching := by
  constructor <;> intros <;> simp_all [HistoryEvents.no_ldMatrix g plain]

theorem wgmma {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    g.WgmmaProtocol execution matching controls cause := by
  constructor
  · constructor <;> intros <;> simp_all [HistoryEvents.no_wgmmaIssue g plain]
  · constructor <;> intros <;> simp_all [HistoryEvents.no_wgmmaControl g plain]
  · simp [ExecutionGraph.WgmmaResultRule,HistoryEvents.no_wgmmaIssue g plain]
end HistoryEvents

theorem actual_hardware_placement (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).PlacementRules
      (ExecutionContext.stream (history profile first second) memoryPlan).threads w.hardware :=
  ExecutionGraph.placement_rules_of_no_reads _ _ _
    (HistoryEvents.no_placementRead _ (actual_history_vocabulary w profile first second))

theorem actual_collective_protocols (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    let e : ExecutionContext:=.stream (history profile first second) memoryPlan
    e.forEachProtocol (w.graph e)
      (fun snapshot graph=>graph.FullCTABarrierRules snapshot.kernel.geometry w.barriers ∧
        graph.ShuffleRules snapshot.kernel.geometry w.shuffles ∧
        graph.Mma16816Protocol snapshot.kernel.geometry w.mma ∧
        graph.LdMatrixProtocol snapshot.kernel.geometry w.ldMatrix ∧
        graph.WgmmaProtocol snapshot.observed.execution w.wgmma w.wgmmaControls (w.cause e)) := by
  dsimp only
  change ∀ snapshot∈(history profile first second).snapshots,_
  intro snapshot member
  have vocabulary:=history_events_protocol_view _
    (actual_history_vocabulary w profile first second) snapshot.launch
  exact ⟨HistoryEvents.barriers _ vocabulary _ _,HistoryEvents.shuffles _ vocabulary _ _,
    HistoryEvents.mma _ vocabulary _ _,HistoryEvents.ldMatrix _ vocabulary _ _,
    HistoryEvents.wgmma _ vocabulary _ _ _ _⟩

theorem actual_barrier_arrivals (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    ∀ id point use,(w.graph (.stream (history profile first second) memoryPlan)).barrierArrival? id=
      some (point,use) → use.validCount := by
  intros
  simp_all [HistoryEvents.no_barrierArrival _ (actual_history_vocabulary w profile first second)]

theorem actual_barrier_returns (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    ∀ id point use,(w.graph (.stream (history profile first second) memoryPlan)).barrierReturn? id=
      some (point,use) → use.validCount := by
  intros
  simp_all [HistoryEvents.no_barrierReturn _ (actual_history_vocabulary w profile first second)]

theorem actual_proxy_fence_forms (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    ∀ id point fence,(w.graph (.stream (history profile first second) memoryPlan)).proxyFence? id=
      some (point,fence) → fence.supportedFor point.thread := by
  intro id point fence selected
  cases found : (w.graph (.stream (history profile first second) memoryPlan)).event? id with
  | none=>simp [ExecutionGraph.proxyFence?,found] at selected
  | some event=>
    have member : event∈(history profile first second).events :=
      List.mem_iff_getElem?.mpr ⟨id,found⟩
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp [ExecutionGraph.proxyFence?,found] at selected
    next original originalFence=>
      obtain ⟨rfl,rfl⟩:=selected
      obtain ⟨source,owner,valid⟩:=
        (history profile first second).events_proxy_fence_validity _ _ member rfl
      have same : original=source:=EventOrigin.program.inj owner
      exact same ▸ valid

#print axioms actual_collective_protocols
#print axioms actual_proxy_fence_forms
end PTX.Model.Tests.TensorMapHistory
