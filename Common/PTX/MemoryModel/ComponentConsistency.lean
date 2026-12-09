import Common.PTX.Semantics.SpecialRegisters
import Common.PTX.Observation.Completion
import Common.PTX.MemoryModel.Relations.RelationWellFormed
import Common.PTX.MemoryModel.Protocols.Barrier
import Common.PTX.MemoryModel.Protocols.MmaProtocol
import Common.PTX.MemoryModel.Protocols.LdMatrixProtocol
import Common.PTX.MemoryModel.Protocols.WgmmaProtocol
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model

/-- A witness selects relations and construct matching, never expected read
values, an output map, a postcondition, or a synchronized-result callback. -/
structure ConsistencyWitness where
  hardware : HardwarePlacementWitness := .empty
  rf : PhysicalByte → WriteSource → Nat → Prop
  co : PhysicalByte → WriteSource → WriteSource → Prop
  sc : Rel Nat
  barriers : BarrierMatching
  mbarriers : MBarrierMatching
  shuffles : ShuffleMatching
  mma : Mma16816Matching
  ldMatrix : LdMatrixMatching
  wgmma : WgmmaMatching
  wgmmaControls : WgmmaControlMatching

namespace ConsistencyWitness

noncomputable def graph {kernel : KernelLaunch} (w : ConsistencyWitness)
    (e : ObservedExecution kernel) : ExecutionGraph SymbolicByte :=
  e.toGraph w.rf w.co w.sc

noncomputable def base {kernel : KernelLaunch} (w : ConsistencyWitness)
    (e : ObservedExecution kernel) : Rel Nat :=
  (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers

noncomputable def cause {kernel : KernelLaunch} (w : ConsistencyWitness)
    (e : ObservedExecution kernel) : PhysicalByte → Rel Nat :=
  (w.graph e).wgmmaAwareCause w.barriers w.mbarriers

end ConsistencyWitness

/-- A single assembly of the implemented components on the SAME generated
execution and observer graph. This is intentionally a component acceptance
predicate, not the finished paper Consistent API or a semantic certificate.

Named-count/reduction barriers and other unsupported forms must not pass via
the full-CTA readiness implication. Remaining protocol/ISA correspondence,
directional proxy patterns, frontend coverage and composition still require
implementation and review; complete paper coverage and PTX semantic
correspondence remain uncertified. -/
structure CandidateConstraints {kernel : KernelLaunch}
    (e : ObservedExecution kernel) (w : ConsistencyWitness) : Prop where
  hardwarePlacement : (w.graph e).PlacementRules kernel.geometry.threads w.hardware
  faultFree : e.execution.FaultFree
  ownership : (w.graph e).eventOwnership
  programPoints : (w.graph e).uniqueProgramPoints
  asyncIdentities : (w.graph e).AsyncIdentityRules
  asyncSlots : (w.graph e).uniqueAsyncOrigins
  readsFromEndpoints : (w.graph e).rfEndpoints
  coherenceEndpoints : (w.graph e).coEndpoints
  scStructure : (w.graph e).SCStructure
  proxyFenceForms : ∀ id point fence,
    (w.graph e).proxyFence? id = some (point,fence) → fence.supportedFor point.thread
  fullBarrierArrivals : ∀ id point use,
    (w.graph e).barrierArrival? id = some (point,use) → use.count = none
  fullBarrierReturns : ∀ id point use,
    (w.graph e).barrierReturn? id = some (point,use) → use.count = none
  barriers : (w.graph e).FullCTABarrierRules kernel.geometry w.barriers
  mbarriers : (w.graph e).MBarrierProtocol w.mbarriers
  mbarrierSerialization : ExecutionGraph.mbarrierCausalityCompatible w.mbarriers (w.base e)
  bulkCompletion : (w.graph e).BulkCompletionProtocol
  copyMBarrierCompletion : (w.graph e).CopyMBarrierProtocol w.mbarriers
  shuffles : (w.graph e).ShuffleRules kernel.geometry w.shuffles
  mma : (w.graph e).Mma16816Protocol kernel.geometry w.mma
  ldMatrix : (w.graph e).LdMatrixProtocol kernel.geometry w.ldMatrix
  wgmma : (w.graph e).WgmmaProtocol e.execution w.wgmma w.wgmmaControls (w.cause e)
  memory : (w.graph e).toByteGraph.MemoryAxioms (w.graph e).po (w.cause e)

/-- Existence of one common relation/matching witness for the implemented
component assembly. Concrete kernel proofs may establish this predicate using
the same generated graph and witness; complete paper coverage is a separate obligation. -/
def ComponentConsistent {kernel : KernelLaunch} (e : ObservedExecution kernel) : Prop :=
  ∃ w : ConsistencyWitness, CandidateConstraints e w

theorem CandidateConstraints.enabled_memory_laws {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness}
    (h : CandidateConstraints e w)
    (hnomixed : (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e)) :
    (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e) :=
  h.memory hnomixed

theorem CandidateConstraints.observation_endpoints {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness}
    (h : CandidateConstraints e w) (write read : Nat)
    (hobs : (w.graph e).toByteGraph.Observation (w.graph e).po write read) :
    (∃ byte value, (w.graph e).toByteGraph.writes write byte value) ∧
      (∃ byte value, (w.graph e).toByteGraph.reads read byte value) :=
  (w.graph e).observation_has_actual_endpoints h.readsFromEndpoints write read hobs

theorem ComponentConsistent.fault_free {kernel : KernelLaunch}
    (e : ObservedExecution kernel) (h : ComponentConsistent e) : e.execution.FaultFree := by
  obtain ⟨w,hw⟩ := h
  exact hw.faultFree

end PTX.Model
