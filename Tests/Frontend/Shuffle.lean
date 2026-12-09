import Frontend.Memory
import Frontend.Shuffle
import Common.PTX.Syntax.Admission

namespace PTX.Model.Tests.ShuffleSource
open Source
def env : OperandEnvironment:=⟨[⟨"%r".toList,8,32⟩,⟨"%p".toList,1,1⟩],[]⟩
def ops : List PTX.Syntax.Operand:=
  [.pair [.register "%r0",.register "%p0"],.register "%r1",.literal "1",
    .literal "31",.literal "0xffffffff"]

theorem predicate_pair_preserved :
    decodeShuffleOpcode env "shfl.sync.down.b32" ops=
      .ok (.shuffle ⟨.down,0,some 8,.register 1,.immediate (.bits 32 1),
        .immediate (.bits 32 31),.immediate (.bits 32 0xffffffff)⟩) := rfl

theorem four_modes_preserved :
    shuffleMode "up"=.ok .up ∧ shuffleMode "down"=.ok .down ∧
    shuffleMode "bfly"=.ok .butterfly ∧ shuffleMode "idx"=.ok .index :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem entry_dispatches_shuffle :
    decodeEntryOpcode env [] "shfl.sync.down.b32" ops=
      decodeShuffleOpcode env "shfl.sync.down.b32" ops := rfl

theorem legacy_shuffle_rejected :
    (decodeShuffleOpcode env "shfl.down.b32" ops).toOption=none := rfl

theorem wrong_width_rejected :
    (decodeShuffleOpcode env "shfl.sync.down.b64" ops).toOption=none := rfl

theorem repeated_or_unknown_qualifier_rejected :
    (decodeShuffleOpcode env "shfl.sync.sync.down.b32" ops).toOption=none ∧
    (decodeShuffleOpcode env "shfl.sync.xor.b32" ops).toOption=none := ⟨rfl,rfl⟩

theorem missing_member_mask_rejected :
    (decodeShuffleOpcode env "shfl.sync.down.b32" ops.dropLast).toOption=none := rfl

theorem source_width_checked :
    (decodeShuffleOpcode env "shfl.sync.down.b32"
      [.register "%r0",.register "%p0",.literal "1",.literal "31",.literal "0xffffffff"]).toOption=none := rfl

theorem destinations_width_checked :
    (decodeShuffleOpcode env "shfl.sync.down.b32"
      [.pair [.register "%r0",.register "%r1"],.register "%r1",.literal "1",
        .literal "31",.literal "0xffffffff"]).toOption=none := rfl

theorem predicate_alias_rejected :
    foundationOpcodeReason 1 (.shuffle ⟨.index,0,some 0,.register 1,
      .immediate (.bits 32 0),.immediate (.bits 32 31),
      .immediate (.bits 32 0xffffffff)⟩)≠none := by decide

theorem supported_typed_form_admitted :
    foundationOpcodeReason 1 (.shuffle ⟨.index,0,some 8,.register 1,
      .immediate (.bits 32 0),.immediate (.bits 32 31),
      .immediate (.bits 32 0xffffffff)⟩)=none := rfl

#print axioms predicate_pair_preserved
#print axioms four_modes_preserved
#print axioms entry_dispatches_shuffle
#print axioms supported_typed_form_admitted
end PTX.Model.Tests.ShuffleSource
