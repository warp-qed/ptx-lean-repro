import Tests.Execution.TensorMapHistory.ExecutionProof
import Common.PTX.Execution.Execution
namespace PTX.Model.Tests.TensorMapHistory

/-- This fixture launches exactly one real thread at each distinct launch. -/
theorem coord_unique (grid : Nat) (t : ThreadCoord (geometry grid)) : t=coord grid := by
  rcases t with ⟨⟨bx,by_,bz⟩,⟨tx,ty,tz⟩⟩
  change Fin 1 at bx by_ bz tx ty tz
  fin_cases bx;fin_cases by_;fin_cases bz;fin_cases tx;fin_cases ty;fin_cases tz
  rfl

def producerKernel (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨producerProgram,geometry 0,profile,memory 0,initial⟩
def consumerKernel (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨consumerProgram,geometry 1,profile,memory 1,initial⟩
theorem producer_admitted (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (producerKernel profile initial) := by
  constructor
  · change (geometry 0).structuralValidity
    unfold LaunchGeometry.structuralValidity
    decide
  · exact producer_instructions_admitted
  · intro t space address first last member
    simp [producerKernel,memory,AddressModel.matchingWindows] at member

theorem consumer_admitted (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (consumerKernel profile initial) := by
  constructor
  · change (geometry 1).structuralValidity
    unfold LaunchGeometry.structuralValidity
    decide
  · exact consumer_instructions_admitted
  · intro t space address first last member
    simp [consumerKernel,memory,AddressModel.matchingWindows] at member

def producerCandidate (profile : MachineProfile) (initial : InitialMemory) (old : TensorMap2D) :
    ExecutionCandidate (producerKernel profile initial) :=
  ⟨fun _=>producerOracle old,fun _=>5⟩
def consumerCandidate (profile : MachineProfile) (initial : InitialMemory) (first second : BitVec 64) :
    ExecutionCandidate (consumerKernel profile initial) :=
  ⟨fun _=>consumerOracle newMap first second,fun _=>12⟩

theorem producer_complete (profile : MachineProfile) (initial : InitialMemory) (old : TensorMap2D) :
    (producerCandidate profile initial old).Complete := by
  intro t
  have unique : t=coord 0:=coord_unique 0 t
  subst t
  exact producer_reaches_exit profile old

theorem consumer_complete (profile : MachineProfile) (initial : InitialMemory) (first second : BitVec 64) :
    (consumerCandidate profile initial first second).Complete := by
  intro t
  have unique : t=coord 1:=coord_unique 1 t
  subst t
  exact consumer_actual_exit profile first second

/-- Operational completion alone is not Consistent nonvacuity: the shared
rf/co/protocol witness and source/allocation stream admission remain separate. -/
theorem both_operationally_complete (profile : MachineProfile) (initial : InitialMemory)
    (first second : BitVec 64) :
    (producerCandidate profile initial oldMap).Complete ∧
      (consumerCandidate profile initial first second).Complete :=
  ⟨producer_complete profile initial oldMap,consumer_complete profile initial first second⟩

#print axioms producer_complete
#print axioms consumer_complete
end PTX.Model.Tests.TensorMapHistory
