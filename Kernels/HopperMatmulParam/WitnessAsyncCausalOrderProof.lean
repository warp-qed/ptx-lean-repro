import Kernels.HopperMatmulParam.WitnessCtaCausalOrderProof
import Kernels.HopperMatmulParam.SourceEventFormsUnusedProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_async_issue_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).asyncIssue? id = some (point,record)) :
    point.phase = 0 := by
  have here := (w.graph (matrixObserved p profile initial a b pre)).event_of_async_issue id point record found
  obtain ⟨actual,origin,phase,completion⟩ := graph_source_event_form p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre)
    w id _ here
  have equal := EventOrigin.program.inj origin
  cases equal
  exact phase

theorem matrix_graph_clock_key_async
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte)
    (owner : ThreadId) (instruction agent slot : Nat)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (origin : event.origin = .asynchronous owner instruction agent slot) :
    matrixGraphClockKey p profile initial a b pre w id =
      matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p owner) instruction 0 true := by
  simp only [matrixGraphClockKey,here]
  rcases event with ⟨actual,kind⟩
  cases origin
  cases kind <;> rfl

theorem matrix_source_issue_before_async
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (instruction : Nat) :
    (matrixSourceClockKey p profile initial a b pre thread instruction 0 false).Before
      (matrixSourceClockKey p profile initial a b pre thread instruction 0 true) := by
  unfold matrixSourceClockKey MatrixClockKey.Before
  dsimp only
  exact Or.inr ⟨rfl,Or.inr ⟨rfl,Or.inl (by decide)⟩⟩

/-- Only the EXISTING lawful issue-to-data edge is checked. It neither
orders WGMMA data after its issue nor orders implicit complete-tx controls. -/
theorem matrix_async_issue_order_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).asyncIssueOrder first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  obtain ⟨effect,memory,point,record,found,notWgmma⟩ := edge
  obtain ⟨actualPoint,actualRecord,event,actualIssue,eventHere,identity⟩ := effect
  have records := Option.some.inj (actualIssue.symm.trans found)
  cases records
  have issueHere := g.event_of_async_issue first point record found
  have phase := matrix_async_issue_phase p profile initial a b pre w first point record found
  have owner := (graph_source_async_identity_rules p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w).issueOwner first point record found
  have origin : ∃ agent slot,event.origin = .asynchronous point.thread point.instruction agent slot := by
    cases actual : event.origin with
    | asynchronous issuer instruction agent slot =>
      have equal : (⟨issuer,instruction,agent⟩ : AsyncIdentity) = record.identity := by
        simpa only [actual,EventOrigin.asyncIdentity?,Option.some.injEq] using identity
      have issuerEq : issuer = point.thread := (congrArg AsyncIdentity.issuer equal).trans owner.1
      have instructionEq : instruction = point.instruction := (congrArg AsyncIdentity.instruction equal).trans owner.2
      exact ⟨agent,slot,by rw [issuerEq,instructionEq]⟩
    | program _ => simp [actual,EventOrigin.asyncIdentity?] at identity
    | observer _ _ => simp [actual,EventOrigin.asyncIdentity?] at identity
    | boundary _ => simp [actual,EventOrigin.asyncIdentity?] at identity
  obtain ⟨agent,slot,origin⟩ := origin
  rw [matrix_graph_clock_key_program p profile initial a b pre w first _ point issueHere rfl,
    matrix_graph_clock_key_async p profile initial a b pre w last event point.thread point.instruction agent slot eventHere origin]
  change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
    point.instruction point.phase false).Before _
  rw [phase]
  exact matrix_source_issue_before_async p profile initial a b pre (matrixOwnerCoord p point.thread) point.instruction

#print axioms matrix_async_issue_phase
#print axioms matrix_source_issue_before_async
#print axioms matrix_async_issue_order_clock_key
end HopperMatmulParam.Witness
