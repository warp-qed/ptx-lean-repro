import Common.PTX.MemoryModel.Protocols.WgmmaRegisters

namespace PTX.Tests.WgmmaRegisters
open PTX.Model

def record (n : WgmmaN) : WgmmaIssueRecord n :=
  { pc := 0, format := .f16
    destination := fun i => i.val
    aStorage := .registers (fun i => 20 + i.val)
    bDescriptor := ⟨0⟩, transposeB := false
    accumulate := true, negateA := false, negateB := false
    a := fun _ => 0, b := fun _ => 0
    accumulator := fun _ => 0, result := fun _ => 0 }

def n8 : WgmmaN := ⟨0, by decide⟩
def n16 : WgmmaN := ⟨1, by decide⟩

theorem same_shape_accumulator_chain_is_ordered :
    ExecutionGraph.defaultWgmmaAccumulatorOrder (record n8) (record n8) 0 := by decide

theorem different_shape_has_no_default_accumulator_order :
    ¬ ExecutionGraph.defaultWgmmaAccumulatorOrder (record n8) (record n16) 0 := by decide

theorem a_fragments_have_no_default_accumulator_order :
    ¬ ExecutionGraph.defaultWgmmaAccumulatorOrder (record n8) (record n8) 20 := by decide

theorem fragment_alias_of_accumulator_is_not_exempt :
    ¬ ExecutionGraph.defaultWgmmaAccumulatorOrder
      { record n8 with aStorage := .registers (fun i => i.val) } (record n8) 0 := by decide

theorem shared_a_protects_only_accumulator_registers :
    ({ record n8 with aStorage := .shared ⟨0⟩ false }).protectedRegisters = [0,1,2,3] := by decide

theorem register_a_protects_accumulators_and_a_fragments :
    (record n8).protectedRegisters = [0,1,2,3,20,21,22,23] := by decide

end PTX.Tests.WgmmaRegisters
