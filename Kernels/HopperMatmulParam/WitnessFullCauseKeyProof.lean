import Kernels.HopperMatmulParam.WitnessSpecialCausalKeyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
  (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False)
local notation "g" => w.graph (matrixObserved p profile initial a b pre)
local notation "matching" => matrixMBarrierMatching p profile initial a b pre
local notation "base" => ExecutionGraph.wgmmaAwareBaseCausality
  (w.graph (matrixObserved p profile initial a b pre))
  (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre)
local notation "key" => matrixGraphClockKey p profile initial a b pre w
include empty

/-- Every original visibility branch respects this proof key. The original
nontransitive completion prefixes and all proxy conditions are retained. -/
theorem matrix_full_proxy_clock_key (byte : PhysicalByte) (first last : Nat)
    (edge : (g).wgmmaAwareProxyPreserved (matrixCtaMatching p profile initial a b pre w) matching byte first last) :
    (key first).Before (key last) := by
  have leg := matrix_generic_leg_clock_key p profile initial a b pre w empty
  have bulk := matrix_bulk_acquiring_clock_key p profile initial a b pre w
  rcases edge with ordinary | bulkCompletion | bulkGroup | copyCompletion |
    bulkWgmma | copyWgmma | wgmmaGroup | descriptorCompletion
  · exact matrix_proxy_preserved_clock_key p profile initial a b pre w empty byte first last ordinary
  · obtain ⟨waitId,ax,ay,acquiring,hx,hy,hpx,hpy,suffix⟩ := bulkCompletion
    exact clock_key_before_transitive (bulk first waitId acquiring) (leg waitId last ax ay suffix)
  · obtain ⟨waitId,point,wait,ax,ay,waitHere,family,completed,hx,hy,hpx,hpy,suffix⟩ := bulkGroup
    exact clock_key_before_transitive
      (matrix_group_completion_clock_key p profile initial a b pre w first waitId completed)
      (leg waitId last ax ay suffix)
  · obtain ⟨waitId,ax,ay,acquiring,rest⟩ := copyCompletion
    exact False.elim (matrix_no_copy_acquiring_completion p profile initial a b pre w first waitId acquiring)
  · obtain ⟨waitId,operation,ax,ay,acquiring,readOf,hx,hy,hpx,path⟩ := bulkWgmma
    rcases path with ⟨cta,suffix⟩ | ⟨fence,suffix,bridge⟩
    · exact clock_key_before_transitive (bulk first waitId acquiring)
        (clock_key_before_transitive (leg waitId operation ax ay suffix)
          (matrix_wgmma_operation_read_key p profile initial a b pre w operation last readOf))
    · obtain ⟨event,actualFence,destination,here,kind,found,mode,permits,cta,covers,after⟩ := bridge
      exact clock_key_before_transitive (bulk first waitId acquiring)
        (clock_key_before_transitive (leg waitId fence ax ay suffix)
          (matrix_base_clock_key p profile initial a b pre w empty fence last after))
  · obtain ⟨waitId,operation,fence,ax,ay,acquiring,rest⟩ := copyWgmma
    exact False.elim (matrix_no_copy_acquiring_completion p profile initial a b pre w first waitId acquiring)
  · obtain ⟨operation,waitId,point,wait,ax,ay,readOf,waitHere,family,full,completed,hx,hy,hpy,suffix⟩ := wgmmaGroup
    exact clock_key_before_transitive
      (matrix_group_completion_clock_key p profile initial a b pre w first waitId completed)
      (leg waitId last ax ay suffix)
  · obtain ⟨waitId,ax,ay,acquiring,hx,hy,hpy,suffix⟩ := descriptorCompletion
    exact clock_key_before_transitive
      (matrix_descriptor_acquiring_clock_key p profile initial a b pre w first waitId acquiring)
      (leg waitId last ax ay suffix)
end

theorem matrix_memory_observation_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (first last : Nat)
    (observation : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.Observation
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po first last) :
    (matrixMemoryKey p profile initial a b pre first).Before (matrixMemoryKey p profile initial a b pre last) := by
  induction observation with
  | direct strong source =>
    obtain ⟨byte,readsFrom⟩ := source
    exact matrix_memory_rf_key_before p profile initial a b pre byte _ _ readsFrom
  | throughRMW first atom last firstInduction lastInduction =>
    exact clock_key_before_transitive firstInduction lastInduction

/-- Full final COMMON cause, including Observation prefixes, for the concrete
RF/co candidate. There is no CandidateConstraints or memory-law premise. -/
theorem matrix_memory_cause_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (byte : PhysicalByte) (first last : Nat)
    (cause : (matrixMemoryWitness p profile initial a b pre).cause (matrixObserved p profile initial a b pre) byte first last) :
    (matrixMemoryKey p profile initial a b pre first).Before (matrixMemoryKey p profile initial a b pre last) := by
  let seed := matrixRelationSeed (matrixRF p profile initial a b pre) (matrixCO p profile initial a b pre)
  have ordered : ∀ x y,
      (seed.graph (matrixObserved p profile initial a b pre)).wgmmaAwareProxyPreserved
        (matrixCtaMatching p profile initial a b pre seed) (matrixMBarrierMatching p profile initial a b pre) byte x y →
      (matrixMemoryKey p profile initial a b pre x).Before (matrixMemoryKey p profile initial a b pre y) := by
    intro x y edge
    exact matrix_full_proxy_clock_key p profile initial a b pre seed rfl byte x y edge
  rcases cause with visible | ⟨middle,observed,visible⟩
  · exact ordered first last visible
  · exact clock_key_before_transitive
      (matrix_memory_observation_clock_key p profile initial a b pre first middle observed)
      (ordered middle last visible)

#print axioms matrix_full_proxy_clock_key
#print axioms matrix_memory_observation_clock_key
#print axioms matrix_memory_cause_clock_key
end HopperMatmulParam.Witness
