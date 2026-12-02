import Frontend.Matrix

namespace PTX.Model.Tests.MatrixSource
open Source
def env : OperandEnvironment:=⟨[⟨"%r".toList,20,32⟩,⟨"%rd".toList,1,64⟩],[]⟩
def r (i : Nat) : PTX.Syntax.Operand:=.register ("%r"++toString i)
def tuple4 (start : Nat) : PTX.Syntax.Operand:=.vector [r start,r (start+1),r (start+2),r (start+3)]
def args : List PTX.Syntax.Operand:=[tuple4 0,tuple4 4,.vector [r 8,r 9],tuple4 10]
def halfMma : String:="mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
def operandRegister? : PTX.Model.Operand → Option Register | .register r=>some r | _=>none
def mmaView (op : Opcode) : Option (FloatFormat × List Register × List (Option Register) ×
    List (Option Register) × List (Option Register)) :=
  match op with
  | .mma16816 spec=>some (spec.format,(List.finRange 4).map spec.destination,
      (List.finRange 4).map (fun i=>operandRegister? (spec.a i)),
      (List.finRange 2).map (fun i=>operandRegister? (spec.b i)),
      (List.finRange 4).map (fun i=>operandRegister? (spec.accumulator i)))
  | _=>none

theorem mma_preserves_actual_fragment_registers :
    (decodeMma16816Opcode env halfMma args).map mmaView=
      .ok (some (.f16,[0,1,2,3],[some 4,some 5,some 6,some 7],
        [some 8,some 9],[some 10,some 11,some 12,some 13])) := rfl
theorem mma_bfloat_format_preserved :
    (decodeMma16816Opcode env "mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32" args).map
      (fun op=>match op with | .mma16816 spec=>some spec.format | _=>none)=.ok (some .bf16) := rfl
theorem mma_mixed_format_rejected :
    (decodeMma16816Opcode env "mma.sync.aligned.m16n8k16.row.col.f32.f16.bf16.f32" args).toOption=none := rfl
theorem mma_short_a_tuple_rejected :
    (decodeMma16816Opcode env halfMma [tuple4 0,.vector [r 4,r 5],.vector [r 8,r 9],tuple4 10]).toOption=none := rfl
theorem mma_duplicate_destination_rejected :
    (decodeMma16816Opcode env halfMma [.vector [r 0,r 0,r 2,r 3],tuple4 4,.vector [r 8,r 9],tuple4 10]).toOption=none := rfl
theorem mma_unknown_qualifier_rejected :
    (decodeMma16816Opcode env "mma.sync.aligned.m16n8k16.row.col.satfinite.f32.f16.f16.f32" args).toOption=none := rfl
theorem mma_wide_input_register_rejected :
    (decodeMma16816Opcode env halfMma [tuple4 0,.vector [.register "%rd0",r 5,r 6,r 7],.vector [r 8,r 9],tuple4 10]).toOption=none := rfl

def ldArgs : List PTX.Syntax.Operand:=[tuple4 0,.address [.register "%rd0"]]
def ldView (op : Opcode) : Option (LdMatrixCount × Bool × FloatFormat × AddressSpace × List Register) :=
  match op with
  | .ldMatrix spec=>some (spec.count,spec.transpose,spec.format,spec.space,
      (List.finRange spec.count.registers).map spec.destination)
  | _=>none
theorem ld_shared_transpose_format_preserved :
    (decodeLdMatrixOpcode env (some .bf16) "ldmatrix.sync.aligned.m8n8.x4.trans.shared::cta.b16" ldArgs).map ldView=
      .ok (some (.four,true,.bf16,.sharedCTA,[0,1,2,3])) := rfl
theorem ld_generic_addressing_preserved :
    (decodeLdMatrixOpcode env (some .f16) "ldmatrix.sync.aligned.m8n8.x4.b16" ldArgs).map ldView=
      .ok (some (.four,false,.f16,.generic,[0,1,2,3])) := rfl
theorem ld_missing_interpretation_rejected :
    (decodeLdMatrixOpcode env none "ldmatrix.sync.aligned.m8n8.x4.b16" ldArgs).toOption=none := rfl
theorem ld_nonhalf_interpretation_rejected :
    (decodeLdMatrixOpcode env (some .f32) "ldmatrix.sync.aligned.m8n8.x4.b16" ldArgs).toOption=none := rfl
theorem ld_wrong_count_rejected :
    (decodeLdMatrixOpcode env (some .f16) "ldmatrix.sync.aligned.m8n8.x2.b16" ldArgs).toOption=none := rfl
theorem ld_global_space_rejected :
    (decodeLdMatrixOpcode env (some .f16) "ldmatrix.sync.aligned.m8n8.x4.global.b16" ldArgs).toOption=none := rfl

#print axioms mma_preserves_actual_fragment_registers
#print axioms mma_bfloat_format_preserved
#print axioms ld_shared_transpose_format_preserved
#print axioms ld_generic_addressing_preserved
end PTX.Model.Tests.MatrixSource
