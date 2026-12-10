import Kernels.MoEPipeline.HistoryWriterUniquenessProof
import Common.Proof.Witness.ForwardSingleWriterSourceRules

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false

/-- The actual common graph before selecting relations. All event records,
per-launch layouts and real initial images already belong to the trace. -/
noncomputable def baseGraph (trace : SequentialTrace (stages cfg profile) initial final) :
    ExecutionGraph SymbolicByte :=
  historyMemoryPlan.graph trace (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

/-- Concrete common relations:source selection is read-dependent,co
orders initialization before the actual unique writer,and sc is empty.
Unused protocol matchings remain subject to the original protocol checks;
this definition alone is not a CandidateConstraints certificate. -/
noncomputable def witness (trace : SequentialTrace (stages cfg profile) initial final) : ConsistencyWitness :=
  {rf:=ForwardSingleWriter.rf (baseGraph trace).toByteGraph
   co:=ForwardSingleWriter.co (baseGraph trace).toByteGraph
   sc:=fun _ _=>False
   barriers:=⟨fun _=>0⟩
   mbarriers:=ExecutionGraph.emptyMBarrierMatching
   shuffles:=⟨fun _=>0⟩
   mma:=⟨fun _=>0⟩
   ldMatrix:=⟨fun _=>0⟩
   wgmma:=⟨fun _=>0⟩
   wgmmaControls:=⟨fun _=>0⟩}

noncomputable def graph (trace : SequentialTrace (stages cfg profile) initial final) :
    ExecutionGraph SymbolicByte := (witness trace).graph (.stream trace historyMemoryPlan)

/-- The selected graph retains every actual operation,layout and W0;only
the original public rf/co fields are selected. -/
theorem byte_graph (trace : SequentialTrace (stages cfg profile) initial final) :
    (graph trace).toByteGraph=ForwardSingleWriter.realized (baseGraph trace).toByteGraph := rfl

theorem rf_endpoints (trace : SequentialTrace (stages cfg profile) initial final) :
    (graph trace).rfEndpoints := by
  intro byte source read selected
  refine ⟨selected.2,?_⟩
  rw [selected.1]
  exact ForwardSingleWriter.selected_source_exists (baseGraph trace).toByteGraph byte read

theorem co_endpoints (trace : SequentialTrace (stages cfg profile) initial final) :
    (graph trace).coEndpoints :=
  ForwardSingleWriter.co_endpoints (baseGraph trace).toByteGraph

/-- Actual write identity is obtained from just the independently provable
program-point field,not from a circular assumption of all22 constraints. -/
theorem single_writer (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (points : (graph trace).uniqueProgramPoints) :
    ∀ x y byte vx vy,(baseGraph trace).toByteGraph.writes x byte vx →
      (baseGraph trace).toByteGraph.writes y byte vy → x=y ∧ vx=vy := by
  intro x y byte vx vy left right
  exact actual_history_store_unique_of_program_points cfg profile valid trace complete (witness trace)
    points x y byte vx vy left right

theorem sc_structure (trace : SequentialTrace (stages cfg profile) initial final)
    (plain : (graph trace).PlainEvents) : (graph trace).SCStructure := by
  have noSC : ∀ id,¬(graph trace).isSC id := by
    rintro id ⟨event,found,scope,kind⟩
    have actual:=plain id event found
    simp [PlainEvent,kind] at actual
  refine ⟨?_,?_,?_⟩
  · have empty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y path
      induction path with
      | edge edge=>cases edge
      | tail _ edge _=>cases edge
    exact fun id path=>empty id id path
  · intro x y edge
    cases edge
  · intro x y _ left _ _
    exact False.elim (noSC x left)

/-- The generic memory construction is connected to THIS actual common
graph and THIS witness. Its real payload and ordering obligations must
still be derived for the candidate used for joint nonvacuity. -/
theorem memory_axioms (trace : SequentialTrace (stages cfg profile) initial final)
    (facts : ForwardSingleWriter.Evidence (baseGraph trace).toByteGraph)
    (poForward : ∀ x y,(graph trace).po x y → x<y)
    (causeForward : ∀ byte x y,(witness trace).cause (.stream trace historyMemoryPlan) byte x y → x<y) :
    (graph trace).toByteGraph.MemoryAxioms (graph trace).po
      ((witness trace).cause (.stream trace historyMemoryPlan)) := by
  rw [byte_graph]
  exact ForwardSingleWriter.memory_axioms (baseGraph trace).toByteGraph facts _ _ poForward causeForward

#print axioms byte_graph
#print axioms rf_endpoints
#print axioms co_endpoints
#print axioms single_writer
#print axioms sc_structure
#print axioms memory_axioms
end MoEPipeline.HistoryWitness
