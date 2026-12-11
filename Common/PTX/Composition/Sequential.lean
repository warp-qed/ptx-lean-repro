import Common.PTX.Composition.SequentialStage
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model
/-- Each stage uses the same unified Consistent and actual Complete predicate
as standalone kernels. The recursive input is precisely head.observe. -/
inductive SequentialHistory : List SequentialStage → InitialMemory → InitialMemory → Type
  | nil (initial : InitialMemory) : SequentialHistory [] initial initial
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {initial final : InitialMemory}
      (head : ObservedExecution (stage.launch initial))
      (consistent : Consistent head) (complete : head.execution.Complete)
      (tail : SequentialHistory rest head.observe final) :
      SequentialHistory (stage::rest) initial final

/-- The public execution object always carries the checked stream plan;
unsupported tensor-map handoff and incompatible global layouts cannot enter
by omitting a side condition from a later proof. -/
structure SequentialExecution (stages : List SequentialStage)
    (initial final : InitialMemory) where
  plan : SequentialPlan stages
  history : SequentialHistory stages initial final

/-- Specifications are proof obligations for the unchanged actual stage;
they are not execution fields or oracle constraints. -/
structure SequentialStageContract (stage : SequentialStage)
    (pre post : InitialMemory → Prop) : Prop where
  correct : ∀ initial,pre initial → ∀ e : ObservedExecution (stage.launch initial),
    Consistent e → e.execution.Complete → post e.observe
  nonvacuous : ∀ initial,pre initial →
    ∃ e : ObservedExecution (stage.launch initial),Consistent e ∧ e.execution.Complete

/-- Intermediate assertions are used only to compose verified contracts. -/
inductive SequentialDerivation :
    List SequentialStage → (InitialMemory → Prop) → (InitialMemory → Prop) → Prop
  | nil (predicate : InitialMemory → Prop) : SequentialDerivation [] predicate predicate
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {pre middle post : InitialMemory → Prop}
      (head : SequentialStageContract stage pre middle)
      (tail : SequentialDerivation rest middle post) :
      SequentialDerivation (stage::rest) pre post

private theorem SequentialDerivation.history_correct
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post)
    {initial final : InitialMemory} (hpre : pre initial)
    (execution : SequentialHistory stages initial final) : post final := by
  induction derivation generalizing initial final with
  | nil predicate => cases execution;exact hpre
  | cons head tail ih =>
    cases execution with
    | cons e hc he tailExecution =>
      exact ih (head.correct initial hpre e hc he) tailExecution

theorem SequentialDerivation.universal_correctness
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post)
    {initial final : InitialMemory} (hpre : pre initial)
    (execution : SequentialExecution stages initial final) : post final :=
  derivation.history_correct hpre execution.history

theorem SequentialDerivation.nonvacuity
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post) (plan : SequentialPlan stages)
    (initial : InitialMemory) (hpre : pre initial) :
    ∃ final,Nonempty (SequentialExecution stages initial final) ∧ post final := by
  induction derivation generalizing initial with
  | nil predicate => exact ⟨initial,⟨⟨plan,.nil initial⟩⟩,hpre⟩
  | cons head tail ih =>
    obtain ⟨e,hc,he⟩:=head.nonvacuous initial hpre
    obtain ⟨final,⟨tailExecution⟩,hpost⟩:=
      ih plan.tail e.observe (head.correct initial hpre e hc he)
    exact ⟨final,⟨⟨plan,.cons e hc he tailExecution.history⟩⟩,hpost⟩

/-- Public pipeline closure uses the entire static stream plan.
Existence is for every admissible initial map, not only one fixture. -/
theorem SequentialDerivation.correctness_and_nonvacuity
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post) (plan : SequentialPlan stages)
    (initial : InitialMemory) (hpre : pre initial) :
    (∀ final,SequentialExecution stages initial final → post final) ∧
      ∃ final,Nonempty (SequentialExecution stages initial final) ∧ post final :=
  ⟨fun _ execution=>derivation.universal_correctness hpre execution,
    derivation.nonvacuity plan initial hpre⟩

#print axioms SequentialStage.input_global
#print axioms SequentialStage.input_parameter
#print axioms SequentialStage.input_private
#print axioms SequentialPlan.tail
#print axioms SequentialPlan.tensormap_requires_source_protocol
#print axioms SequentialPlan.tensormap_source_execution
#print axioms SequentialStage.protocol_rejected_of_unrepresented_tma_source
#print axioms SequentialPlan.global_handoff
#print axioms SequentialDerivation.universal_correctness
#print axioms SequentialDerivation.nonvacuity
#print axioms SequentialDerivation.correctness_and_nonvacuity

end PTX.Model
