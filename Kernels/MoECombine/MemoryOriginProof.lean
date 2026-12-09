import Kernels.MoECombine.MemoryRegimeProof
import Common.Proof.Execution.Memory.ScalarMemoryWellFormedRules
namespace MoECombine
open PTX.Model
theorem run_memory_origins (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    ScalarMemoryRegime.MemoryOriginsBefore ((geometry p).threadId thread)
      (MachineState.run program (geometry p) thread profile (memory p) O steps) :=
  ScalarMemoryRegime.run_memory_origins (kernel p profile initial) thread O steps program_data_profile

theorem run_records_exit (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    ScalarMemoryRegime.ExitRecorded ((geometry p).threadId thread)
      (MachineState.run program (geometry p) thread profile (memory p) O steps) :=
  ScalarMemoryRegime.run_records_exit (kernel p profile initial) thread O steps program_data_profile

theorem run_memory_well_formed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    ScalarMemoryRegime.StateMemoryWellFormed
      (MachineState.run program (geometry p) thread profile (memory p) O steps) :=
  ScalarMemoryRegime.run_memory_well_formed (kernel p profile initial) thread O steps program_data_profile

#print axioms run_memory_origins
#print axioms run_records_exit
#print axioms run_memory_well_formed
end MoECombine
