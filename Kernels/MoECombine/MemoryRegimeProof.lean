import Kernels.MoECombine.AdmissionProof
import Common.Proof.Execution.Memory.ScalarMemoryRegimeRules
namespace MoECombine
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem program_data_profile :
    program.all (fun instruction=>ScalarMemoryRegime.dataProfile instruction.opcode)=true := by decide

theorem run_memory_regime (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    ScalarMemoryRegime.StateMemoryRegime (kernel p profile initial)
      (MachineState.run program (geometry p) thread profile (memory p) O steps) :=
  ScalarMemoryRegime.run_memory_regime (kernel p profile initial) thread O steps program_data_profile

#print axioms program_data_profile
#print axioms run_memory_regime
end MoECombine
