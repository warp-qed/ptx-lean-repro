import Tests.Execution.TensorMapHistory.MemoryPlanProof
import Common.Proof.Witness.ForwardSingleWriterSourceRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
-- Relation identities must not unfold the concrete run/observer history.
attribute [local irreducible] history

def barrierObject : PhysicalByte := ⟨6,128⟩
def barrierLife : Nat → MBarrierLife
  | 0=>MBarrierLife.initial
  | 1=>⟨0,some ⟨.v0,0,0,1,1,0,false,0⟩,fun _=>none⟩
  | 2=>⟨0,some ⟨.v0,0,0,1,0,16,false,0⟩,fun _=>none⟩
  | 3 | 4=>⟨0,some ⟨.v0,1,1,1,1,0,false,0⟩,
      fun phase=>if phase=0 then some (false,0) else none⟩
  | _=>⟨1,none,fun _=>none⟩

/-- These are proposed identities in the real common history, not an
alternative scheduler. Their actual event provenance and all protocol fields
must still be proved in the single CandidateConstraints assembly. -/
def barrierMatching : MBarrierMatching :=
  ⟨fun object=>if object=barrierObject then [173,175,183,184,187] else [],
   fun object index=>if object=barrierObject then barrierLife index else MBarrierLife.initial,
   fun _=>0⟩

theorem barrier_initialize_transition :
    (barrierLife 0).apply 0 (.initialize .v0 1)=.ok (barrierLife 1) := rfl
theorem barrier_arrive_transition :
    (barrierLife 1).apply 0 (.update (.arrive 1 false 16 false) none)=.ok (barrierLife 2) := rfl
theorem barrier_complete_transition :
    (barrierLife 2).apply 0 (.update (.completeTx 16) none)=.ok (barrierLife 3) := rfl
theorem barrier_wait_transition :
    (barrierLife 3).apply 0 (.wait ⟨.primary,.parity 0,true,none⟩)=.ok (barrierLife 4) := rfl
theorem barrier_invalidate_transition :
    (barrierLife 4).apply 0 .invalidate=.ok (barrierLife 5) := rfl

noncomputable def baseGraph (profile : MachineProfile) (first second : BitVec 64) :
    ExecutionGraph SymbolicByte := memoryPlan.graph (history profile first second)
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

/-- One shared selection of every relation and matching. Initial rf is
retained for the updater's own read; later descriptor/data reads may select
the actual earlier unique writer. This definition asserts no constraints. -/
noncomputable def historyWitness (profile : MachineProfile) (first second : BitVec 64) : ConsistencyWitness :=
  {rf:=ForwardSingleWriter.rf (baseGraph profile first second).toByteGraph
   co:=ForwardSingleWriter.co (baseGraph profile first second).toByteGraph
   sc:=fun _ _=>False
   barriers:=⟨fun _=>0⟩
   mbarriers:=barrierMatching
   shuffles:=⟨fun _=>0⟩
   mma:=⟨fun _=>0⟩
   ldMatrix:=⟨fun _=>0⟩
   wgmma:=⟨fun _=>0⟩
   wgmmaControls:=⟨fun _=>0⟩}

noncomputable def historyGraph (profile : MachineProfile) (first second : BitVec 64) :
    ExecutionGraph SymbolicByte :=
  (historyWitness profile first second).graph (.stream (history profile first second) memoryPlan)

theorem history_byte_graph (profile : MachineProfile) (first second : BitVec 64) :
    (historyGraph profile first second).toByteGraph=
      ForwardSingleWriter.realized (baseGraph profile first second).toByteGraph := rfl

theorem history_rf_endpoints (profile : MachineProfile) (first second : BitVec 64) :
    (historyGraph profile first second).rfEndpoints := by
  intro byte source read selected
  refine ⟨selected.2,?_⟩
  rw [selected.1]
  exact ForwardSingleWriter.selected_source_exists (baseGraph profile first second).toByteGraph byte read

theorem history_co_endpoints (profile : MachineProfile) (first second : BitVec 64) :
    (historyGraph profile first second).coEndpoints :=
  ForwardSingleWriter.co_endpoints (baseGraph profile first second).toByteGraph

#print axioms barrier_complete_transition
#print axioms barrier_invalidate_transition
#print axioms history_byte_graph
#print axioms history_rf_endpoints
#print axioms history_co_endpoints
end PTX.Model.Tests.TensorMapHistory
