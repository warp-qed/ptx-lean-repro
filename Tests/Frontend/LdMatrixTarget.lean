import Frontend.Module

namespace PTX.Model.Tests.LdMatrixTarget
open Source

def sourceModule (target : String) (count : String) (destinations : List PTX.Syntax.Operand) :
    PTX.Syntax.Module :=
  ⟨"",[[".version","7.0"],[".target",target],[".address_size","64"]],[],
    [⟨"ldmatrix_target",[".entry","ldmatrix_target","(",")"],
      [.declaration [".reg",".b32","%r","<","4",">"],
       .declaration [".reg",".b64","%rd0"],
       .instruction none ("ldmatrix.sync.aligned.m8n8."++count++".shared.b16")
         [.vector destinations,.address [.register "%rd0"]],
       .instruction none "ret" []]⟩]⟩

noncomputable def addressChecks (target count : String)
    (destinations : List PTX.Syntax.Operand) : M (List Bool) := do
  let entry←decodeSingleEntryModule (sourceModule target count destinations) [] ⟨some .f16⟩
  pure (entry.program.filterMap fun instruction=>match instruction.opcode with
    | .ldMatrix spec=>some spec.checkAllLaneAddresses
    | _=>none)

theorem source_sm75_x1_checks_all_lanes :
    addressChecks "sm_75" "x1" [.register "%r0"] = .ok [true] := rfl

theorem source_sm75_x2_checks_all_lanes :
    addressChecks "sm_75" "x2" [.register "%r0",.register "%r1"] = .ok [true] := rfl

theorem source_sm80_x1_checks_suppliers :
    addressChecks "sm_80" "x1" [.register "%r0"] = .ok [false] := rfl

theorem source_sm80_x2_checks_suppliers :
    addressChecks "sm_80" "x2" [.register "%r0",.register "%r1"] = .ok [false] := rfl

#print axioms source_sm75_x1_checks_all_lanes
#print axioms source_sm75_x2_checks_all_lanes
#print axioms source_sm80_x1_checks_suppliers
#print axioms source_sm80_x2_checks_suppliers
end PTX.Model.Tests.LdMatrixTarget
