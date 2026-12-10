import Kernels.MoEPipeline.Arena
import Common.Proof.Composition.SequentialMemoryRules

namespace MoEPipeline
open PTX.Model

/-- The actual arena reserves raw3 for each launch's immutable ABI. Its
nine persistent buffers use0,1,2,4,...,9;private identities start at10 so they
cannot collide with tokens/weights/expert/output buffers. This is metadata,
not an assertion of source admission or a common consistency witness. -/
def historyMemoryPlan : SequentialMemoryPlan :=
  ⟨fun identity=>
      if identity<10 ∧ identity≠3 then some ⟨0,none,.incoming identity⟩
      else if 10 ≤ identity then
        some ⟨identity-10,some (identity-10+1),.launch (identity-10) 3⟩ else none,
    fun stage allocation=>
      if allocation=3 then some (10+stage)
      else if allocation<10 then some allocation else none⟩

theorem allocation_lt_ten (buffer : Buffer) : allocation buffer<10 := by
  have bound:=buffer.isLt
  unfold allocation
  split <;> omega

theorem history_plan_noncollapsing : historyMemoryPlan.NonCollapsing := by
  intro stage first last identity hf hl
  simp only [historyMemoryPlan] at hf hl
  split_ifs at hf hl <;> simp_all <;> omega

theorem history_buffer_binding (stage : Nat) (buffer : Buffer) :
    historyMemoryPlan.localAllocation stage (allocation buffer)=some (allocation buffer) := by
  simp [historyMemoryPlan,allocation_not_parameter,allocation_lt_ten]

theorem history_parameter_binding (stage : Nat) :
    historyMemoryPlan.localAllocation stage 3=some (10+stage) := by
  simp [historyMemoryPlan]

theorem history_parameter_lifetime (stage : Nat) :
    historyMemoryPlan.allocations (10+stage)=
      some ⟨stage,some (stage+1),.launch stage 3⟩ := by
  simp [historyMemoryPlan]

theorem history_parameter_id_not_buffer (stage : Nat) (buffer : Buffer) :
    10+stage≠allocation buffer := by
  have bounded:=allocation_lt_ten buffer
  omega

theorem history_parameter_ids_unique (first last : Nat) :
    10+first=10+last ↔ first=last := by omega

theorem history_parameter_active_only_in_own_stage (birth stage : Nat) :
    (SequentialAllocationLifetime.mk birth (some (birth+1)) (.launch birth 3)).activeAt stage ↔
      stage=birth := by
  simp only [SequentialAllocationLifetime.activeAt]
  constructor <;> omega

variable {stages : List SequentialStage} {incoming final : InitialMemory}

theorem history_buffer_W0 (trace : SequentialTrace stages incoming final)
    (buffer : Buffer) (offset : Nat) :
    historyMemoryPlan.initialByte? trace ⟨allocation buffer,offset⟩=
      some (incoming ⟨allocation buffer,offset⟩) := by
  simp [SequentialMemoryPlan.initialByte?,historyMemoryPlan,allocation_lt_ten,
    allocation_not_parameter,bind,Option.bind]

theorem history_buffer_resolves (trace : SequentialTrace stages incoming final)
    (stage : Nat) (buffer : Buffer) (offset : Nat) :
    historyMemoryPlan.resolve trace stage ⟨allocation buffer,offset⟩=
      some ⟨allocation buffer,offset⟩ := by
  simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,historyMemoryPlan,
    allocation_lt_ten,allocation_not_parameter,SequentialAllocationLifetime.activeAt,bind,Option.bind]

theorem history_parameter_W0 (trace : SequentialTrace stages incoming final)
    (stage offset : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) :
    historyMemoryPlan.initialByte? trace ⟨10+stage,offset⟩=
      some (snapshot.kernel.initial ⟨3,offset⟩) := by
  simp [SequentialMemoryPlan.initialByte?,historyMemoryPlan,found,bind,Option.bind]

theorem history_parameter_resolves (trace : SequentialTrace stages incoming final)
    (stage offset : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) :
    historyMemoryPlan.resolve trace stage ⟨3,offset⟩=some ⟨10+stage,offset⟩ := by
  simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,historyMemoryPlan,
    found,SequentialAllocationLifetime.activeAt,bind,Option.bind]

#print axioms history_plan_noncollapsing
#print axioms history_parameter_id_not_buffer
#print axioms history_parameter_W0
#print axioms history_parameter_resolves
end MoEPipeline
