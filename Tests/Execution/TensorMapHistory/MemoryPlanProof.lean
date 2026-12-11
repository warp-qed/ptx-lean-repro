import Tests.Execution.TensorMapHistory.HistoryProof
namespace PTX.Model.Tests.TensorMapHistory

def allocationLifetime (allocation : Nat) : Option SequentialAllocationLifetime :=
  if allocation<3 then some ⟨0,none,.incoming allocation⟩
  else if allocation=3 ∨ allocation=4 then some ⟨0,some 1,.launch 0 allocation⟩
  else if allocation=5 ∨ allocation=6 then some ⟨1,some 2,.launch 1 allocation⟩
  else none

def localAllocation (stage allocation : Nat) : Option Nat :=
  if allocation<3 ∨ (stage=0 ∧ (allocation=3 ∨ allocation=4)) ∨
      (stage=1 ∧ (allocation=5 ∨ allocation=6)) then some allocation else none

def memoryPlan : SequentialMemoryPlan := ⟨allocationLifetime,localAllocation⟩

theorem local_allocation_identity (stage allocation identity : Nat)
    (found : localAllocation stage allocation=some identity) : allocation=identity := by
  unfold localAllocation at found
  split at found
  · exact Option.some.inj found
  · cases found

theorem memory_plan_noncollapsing : memoryPlan.NonCollapsing := by
  intro stage first last identity left right
  exact (local_allocation_identity stage first identity left).trans
    (local_allocation_identity stage last identity right).symm

/-- The producer's observed update is never substituted for the one W0
of persistent storage in the shared graph. -/
theorem persistent_initial (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (persistent : byte.allocation<3) :
    memoryPlan.initialByte? (history profile first second) byte=some (inputImage first second byte) := by
  simp [SequentialMemoryPlan.initialByte?,memoryPlan,allocationLifetime,persistent]

theorem persistent_resolution (profile : MachineProfile) (first second : BitVec 64)
    (stage : Nat) (byte : PhysicalByte) (persistent : byte.allocation<3) :
    memoryPlan.resolve (history profile first second) stage byte=some byte := by
  simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,memoryPlan,localAllocation,allocationLifetime,persistent,
    SequentialAllocationLifetime.activeAt]

theorem persistent_W0 (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (persistent : byte.allocation<3) :
    memoryPlan.initialImage (history profile first second) byte=inputImage first second byte := by
  rw [SequentialMemoryPlan.initialImage,persistent_initial profile first second byte persistent]
  rfl

/-- Concrete private lifetimes are different even when the host slots and
shared addresses use identical numeric offsets in each launch. -/
theorem private_lifetimes_distinct :
    allocationLifetime 3=some ⟨0,some 1,.launch 0 3⟩ ∧
    allocationLifetime 4=some ⟨0,some 1,.launch 0 4⟩ ∧
    allocationLifetime 5=some ⟨1,some 2,.launch 1 5⟩ ∧
    allocationLifetime 6=some ⟨1,some 2,.launch 1 6⟩ := by decide

theorem private_resolution (profile : MachineProfile) (first second : BitVec 64)
    (stage : Nat) (byte : PhysicalByte)
    (ownership : (stage=0 ∧ (byte.allocation=3 ∨ byte.allocation=4)) ∨
      (stage=1 ∧ (byte.allocation=5 ∨ byte.allocation=6))) :
    memoryPlan.resolve (history profile first second) stage byte=some byte := by
  rcases byte with ⟨allocation,offset⟩
  rcases ownership with ⟨rfl,(rfl | rfl)⟩ | ⟨rfl,(rfl | rfl)⟩ <;>
    simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,memoryPlan,
      localAllocation,allocationLifetime,SequentialAllocationLifetime.activeAt,
      history,SequentialTrace.snapshots]

theorem foreign_private_rejected (profile : MachineProfile) (first second : BitVec 64)
    (offset : Nat) :
    memoryPlan.resolve (history profile first second) 1 ⟨3,offset⟩=none ∧
      memoryPlan.resolve (history profile first second) 0 ⟨5,offset⟩=none := by
  simp [SequentialMemoryPlan.resolve,memoryPlan,localAllocation]

#print axioms memory_plan_noncollapsing
#print axioms persistent_W0
end PTX.Model.Tests.TensorMapHistory
