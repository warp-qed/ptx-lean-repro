import Tests.Execution.SequentialInitialization
import Common.Proof.Composition.ExecutionContextRules
import Common.Proof.Composition.SequentialMemoryAdmissionRules

namespace PTX.Model.Tests.SequentialContext
open SequentialInitialization (geometry memory)

/-- Actual interpreted raw candidates for the representation boundary. This
regression is not a shared-history Consistent or hardware-Allowed witness. -/
def layout (allocation : Nat) : Layout := fun address=>
  if address=⟨.global 0,8192⟩ then some ⟨allocation,0⟩ else none

def stage (allocation grid : Nat) : SequentialStage :=
  ⟨[⟨none,.scalar .exit⟩],geometry grid,{signedDivisionRounding:=.towardZero},
    {(memory grid 0) with layout:=layout allocation},fun _=>.bits 0⟩

def domain (allocation : Nat) : GlobalObservationDomain (layout allocation) where
  sites:=[⟨⟨.global 0,8192⟩,⟨allocation,0⟩⟩]
  global:=by
    intro site member
    rcases List.mem_singleton.mp member with rfl
    exact ⟨0,rfl⟩
  resolved:=by
    intro site member
    rcases List.mem_singleton.mp member with rfl
    simp [layout]
  unique:=by simp
  covers:=by
    intro device offset physical found
    unfold layout at found
    split at found
    · cases Option.some.inj found;simp
    · cases found

def incoming : InitialMemory := fun _=>.bits 3

def nextInput : InitialMemory := fun _=>.bits 44

noncomputable def candidate (allocation grid : Nat) (input : InitialMemory) :
    ObservedExecution ((stage allocation grid).launch input) :=
  {execution:={oracle:=fun _ _=>.scalar (.bits 32 0),steps:=fun _=>1},
   domain:=domain allocation,observed:=fun _=>.bits 44}

noncomputable def first := candidate 8 0 incoming
noncomputable def second := candidate 18 1 nextInput
noncomputable def trace : SequentialTrace [stage 8 0,stage 18 1] incoming second.observe :=
  .cons first (.cons second (.nil second.observe))

def plan : SequentialMemoryPlan :=
  ⟨fun identity=>if identity=80 then some ⟨0,none,.incoming 8⟩ else none,
    fun launch allocation=>
      if (launch=0 ∧ allocation=8) ∨ (launch=1 ∧ allocation=18) then some 80 else none⟩

theorem different_local_numbers_same_resource :
    plan.resolve trace 0 ⟨8,0⟩=some ⟨80,0⟩ ∧
    plan.resolve trace 1 ⟨18,0⟩=some ⟨80,0⟩ := by
  constructor <;> simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,
    SequentialAllocationLifetime.activeAt,plan,bind,Option.bind]

theorem exported_value_follows_resource_identity :
    plan.imageBefore trace 1 ⟨80,0⟩=.bits 44 := by
  simp [SequentialMemoryPlan.imageBefore,SequentialMemoryPlan.exportPrefix,
    SequentialMemoryPlan.exportImage,trace,SequentialTrace.snapshots,first,candidate,
    domain,SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,
    SequentialAllocationLifetime.activeAt,plan,bind,Option.bind]

theorem successor_uses_actual_remapped_export :
    ((stage 18 1).launch nextInput).initial ⟨18,0⟩=plan.imageBefore trace 1 ⟨80,0⟩ := by
  rw [(stage 18 1).input_global nextInput 0 8192 ⟨18,0⟩ (by simp [stage,layout])]
  · exact exported_value_follows_resource_identity.symm
  · rintro ⟨offset,resolved⟩
    simp [stage,layout] at resolved

theorem actual_completed_output_has_successor_cut
    (completed : first.execution.Complete) :
    ∃ read,trace.outputCutSW read first.events.length :=
  SequentialTrace.completed_observer_output_cut first second (.nil second.observe)
    completed rfl ⟨⟨.global 0,8192⟩,⟨8,0⟩⟩ (by simp [first,candidate,domain])

/-- Changing representation does not add source/Pre assumptions to any old
single-launch certificate;the SAME graph and cause reduce definitionally. -/
theorem standalone_consistency_preserved {kernel : KernelLaunch}
    (e : ObservedExecution kernel) :
    Consistent e ↔ (ExecutionContext.single e).Admitted ∧
      ∃ w : ConsistencyWitness,CandidateConstraints (.single e) w := Iff.rfl

#print axioms different_local_numbers_same_resource
#print axioms exported_value_follows_resource_identity
#print axioms successor_uses_actual_remapped_export
#print axioms actual_completed_output_has_successor_cut
#print axioms standalone_consistency_preserved
end PTX.Model.Tests.SequentialContext
