import Common.PTX.Execution.RegisterAccess
import Common.PTX.Base.Layouts.WgmmaMatrices

namespace PTX.Tests.WgmmaData
open PTX.Model

def spec : WgmmaInstruction :=
  { n := ⟨0, by decide⟩, format := .f16
    destination := fun i => i.val
    a := .shared 50 false, b := 51, transposeB := false
    scaleD := .immediate (.bits 32 0), negateA := false, negateB := false }

theorem scale_zero_footprint_excludes_accumulators :
    (Instruction.mk none (.wgmma spec)).registerFootprint {} =
      ⟨[50,51], [0,1,2,3]⟩ := by decide

theorem scale_one_footprint_includes_accumulators :
    (Instruction.mk none (.wgmma
      { spec with scaleD := .immediate (.bits 32 1) })).registerFootprint {} =
      ⟨[50,51,0,1,2,3], [0,1,2,3]⟩ := by decide

theorem async_accumulator_accesses_are_not_ordinary_thread_accesses :
    (Instruction.mk none (.wgmma
      { spec with scaleD := .immediate (.bits 32 1) })).ordinaryRegisterFootprint {} =
      ⟨[50,51], []⟩ := by decide

theorem fragment_inputs_are_separate_from_descriptor_parameters :
    (Instruction.mk none (.wgmma
      { spec with a := .registers (fun i => 20 + i.val) })).registerFootprint {} =
      ⟨[51,20,21,22,23], [0,1,2,3]⟩ := by decide

theorem integer_register_is_not_scale_predicate :
    MachineState.wgmmaScaleD
      { registers := fun _ => some (.bits 32 1) } (.register 27) =
      .error .operandType := by rfl

def sample : WgmmaIssueRecord ⟨0, by decide⟩ :=
  { pc := 0, format := .f16
    destination := fun i => i.val
    aStorage := .registers (fun i => 20 + i.val)
    bDescriptor := ⟨0⟩, transposeB := false
    accumulate := true, negateA := false, negateB := false
    a := fun _ => 1, b := fun _ => 2
    accumulator := fun _ => 3, result := fun _ => 999 }

theorem recorded_inputs_compute_product_plus_accumulator :
    wgmma64Expected (fun _ => sample) ⟨0, by decide⟩ ⟨0, by decide⟩ = 35 := by
  norm_num [wgmma64Expected, wgmma64AValue, wgmma64BValue, wgmmaSign, sample, realFinSum]

theorem scale_zero_ignores_recorded_old_accumulator :
    wgmma64Expected (fun _ => { sample with accumulate := false })
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 32 := by
  norm_num [wgmma64Expected, wgmma64AValue, wgmma64BValue, wgmmaSign, sample, realFinSum]

theorem sign_scale_negates_product_only :
    wgmma64Expected (fun _ => { sample with negateA := true })
      ⟨0, by decide⟩ ⟨0, by decide⟩ = -29 := by
  norm_num [wgmma64Expected, wgmma64AValue, wgmma64BValue, wgmmaSign, sample, realFinSum]

end PTX.Tests.WgmmaData
