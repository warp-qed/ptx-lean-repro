import Common.Proof.Execution.Collectives.LdMatrixDeterminacyRules
import Kernels.AmpereTiledMatmul.WitnessObservedProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Actual successful data from this concrete witness must be the constructed
original-source data. No graph-uniqueness or Consistent premise is used. -/
theorem a_actual_data_unique (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s next : MachineState)
    (data : MachineState.LdMatrixData loadAInstruction)
    (query : s.query=2+26*slice.val)
    (rowRegister : s.registers 15=some (.bits 32 (sharedARow p c.thread)))
    (valid : data.Valid s next (geometry p) c.thread (memory p) (chosenOracle p c tail)) :
    data=aData p c slice :=
  MachineState.LdMatrixData.valid_unique data (aData p c slice) s next
    ((aData p c slice).next s (geometry p) c.thread) (geometry p) c.thread (memory p) (chosenOracle p c tail)
    valid (a_data_valid p c tail slice s query rowRegister)

theorem b_actual_data_unique (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s next : MachineState)
    (data : MachineState.LdMatrixData loadBInstruction)
    (query : s.query=15+26*slice.val)
    (rowRegister : s.registers 16=some (.bits 32 (sharedBRow p c.thread)))
    (valid : data.Valid s next (geometry p) c.thread (memory p) (chosenOracle p c tail)) :
    data=bData p c slice :=
  MachineState.LdMatrixData.valid_unique data (bData p c slice) s next
    ((bData p c slice).next s (geometry p) c.thread) (geometry p) c.thread (memory p) (chosenOracle p c tail)
    valid (b_data_valid p c tail slice s query rowRegister)

#print axioms a_actual_data_unique
#print axioms b_actual_data_unique
end AmpereTiledMatmul.Witness
