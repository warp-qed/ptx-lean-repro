import Kernels.AmpereTiledMatmul.WitnessMatrixIdentityProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Deterministic launch prefix of the existence candidate; no parameter
answers are encoded in its memory/collective Oracle. -/
theorem execution_parameter_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (count : Nat) (bound : count≤6) :
    runState p profile thread ((execution p profile initial a b pre).oracle thread) count=
      parameterPrefix p thread (answers p) count :=
  AmpereTiledMatmul.actual_parameter_prefix p profile thread _ count bound

theorem execution_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread ((execution p profile initial a b pre).oracle thread) 6).registers
      (slotDst slot)=some ((inputs p).value slot) := by
  rw [execution_parameter_prefix p profile initial a b pre thread 6 (by decide),
    parameter_prefix_register,answers_value]

#print axioms execution_parameter_prefix
#print axioms execution_parameter_registers
end AmpereTiledMatmul.Witness
