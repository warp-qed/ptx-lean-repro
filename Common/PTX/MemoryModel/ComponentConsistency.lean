import Common.PTX.MemoryModel.ExecutionContext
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

noncomputable def graph (w : ConsistencyWitness) (e : ExecutionContext) : ExecutionGraph SymbolicByte :=
  match e with
  | .single observed=>observed.toGraph w.rf w.co w.sc
  | .stream _ _=>e.graph w.rf w.co w.sc

/-- Actual adjacent-task API edges and the logical output/input cut extend
the existing base closure.
Byte causality itself is NOT transitively closed. -/
noncomputable def base (w : ConsistencyWitness) (e : ExecutionContext) : Rel Nat :=
  match e with
  | .single _=>(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers
  | .stream trace _=>Rel.TC (Rel.union
      ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers)
      (Rel.union trace.apiSW trace.outputCutSW))

/-- Stream output observations are logical boundary cuts,not concurrent
host loads. Both their handoff and actual launch API edges enter the one base;
proxy visibility keeps the original synchronization formula and exception. -/
noncomputable def synchronization (w : ConsistencyWitness) (e : ExecutionContext) : Rel Nat :=
  match e with
  | .single _=>(w.graph e).completionSW
  | .stream trace _=>Rel.union (w.graph e).completionSW trace.outputCutSW

noncomputable def cause (w : ConsistencyWitness) (e : ExecutionContext) : PhysicalByte → Rel Nat :=
  match e with
  | .single _=>(w.graph e).wgmmaAwareCause w.barriers w.mbarriers
  | .stream _ _=>(w.graph e).wgmmaCauseForBaseAndSync w.mbarriers (w.base e) (w.synchronization e)

end ConsistencyWitness

/-- A single assembly of the implemented components on the SAME generated
execution and observer graph. This is intentionally a component acceptance
predicate, not the finished paper Consistent API or a semantic certificate.

Named-count/reduction barriers and other unsupported forms must not pass via
the full-CTA readiness implication. Remaining protocol/ISA correspondence,
directional proxy patterns, frontend coverage and composition still require
implementation and review; complete paper coverage and PTX semantic
correspondence remain uncertified. -/
structure CandidateConstraints (e : ExecutionContext) (w : ConsistencyWitness) : Prop where
  hardwarePlacement : (w.graph e).PlacementRules e.threads w.hardware
  faultFree : e.FaultFree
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
  barriers : e.forEachProtocol (w.graph e)
    (fun snapshot graph=>graph.FullCTABarrierRules snapshot.kernel.geometry w.barriers)
  mbarriers : (w.graph e).MBarrierProtocol w.mbarriers
  mbarrierSerialization : ExecutionGraph.mbarrierCausalityCompatible w.mbarriers (w.base e)
  bulkCompletion : (w.graph e).BulkCompletionProtocol
  copyMBarrierCompletion : (w.graph e).CopyMBarrierProtocol w.mbarriers
  shuffles : e.forEachProtocol (w.graph e)
    (fun snapshot graph=>graph.ShuffleRules snapshot.kernel.geometry w.shuffles)
  mma : e.forEachProtocol (w.graph e)
    (fun snapshot graph=>graph.Mma16816Protocol snapshot.kernel.geometry w.mma)
  ldMatrix : e.forEachProtocol (w.graph e)
    (fun snapshot graph=>graph.LdMatrixProtocol snapshot.kernel.geometry w.ldMatrix)
  wgmma : e.forEachProtocol (w.graph e)
    (fun snapshot graph=>graph.WgmmaProtocol snapshot.observed.execution w.wgmma w.wgmmaControls (w.cause e))
  memory : (w.graph e).toByteGraph.MemoryAxioms (w.graph e).po (w.cause e)

/-- Existence of one common relation/matching witness for the implemented
component assembly. Concrete kernel proofs may establish this predicate using
the same generated graph and witness; complete paper coverage is a separate obligation. -/
def ComponentConsistent (e : ExecutionContext) : Prop :=
  ∃ w : ConsistencyWitness, CandidateConstraints e w

theorem CandidateConstraints.enabled_memory_laws {e : ExecutionContext} {w : ConsistencyWitness}
    (h : CandidateConstraints e w)
    (hnomixed : (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e)) :
    (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e) :=
  h.memory hnomixed

theorem CandidateConstraints.observation_endpoints {e : ExecutionContext} {w : ConsistencyWitness}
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
