import Frontend.Memory

namespace PTX.Model.Tests.MemorySource
open Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,4,32⟩,⟨"%rd".toList,8,64⟩], [⟨"a",64,0⟩]⟩
def address : PTX.Syntax.Operand := .address [.register "%rd0"]

theorem param_load_preserves_readonly_namespace :
    decodeEntryOpcode env [] "ld.param.u64" [.register "%rd1",.address [.symbol "a"]] =
      .ok (.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,5,
        ⟨.immediate (.bits 64 0),0⟩⟩) := rfl
theorem global_load_keeps_weak_semantics :
    decodeEntryOpcode env [] "ld.global.u32" [.register "%r1",address] =
      .ok (.load ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,1,⟨.register 4,0⟩⟩) := rfl
theorem acquiring_load_keeps_scope :
    decodeEntryOpcode env [] "ld.acquire.gpu.global.u32" [.register "%r1",address] =
      .ok (.load ⟨.unsigned .w32,.global,⟨.acquire,some .gpu,.generic⟩,1,⟨.register 4,0⟩⟩) := rfl
theorem volatile_local_is_decoded :
    decodeEntryOpcode env [] "ld.volatile.local.u32" [.register "%r1",address] =
      .ok (.load ⟨.unsigned .w32,.local,⟨.volatile,none,.generic⟩,1,⟨.register 4,0⟩⟩) := rfl
theorem generic_release_store_retains_runtime_resolution :
    decodeEntryOpcode env [] "st.release.gpu.u32" [address,.register "%r1"] =
      .ok (.store ⟨.unsigned .w32,.generic,⟨.release,some .gpu,.generic⟩,
        .register 1,⟨.register 4,0⟩⟩) := rfl
theorem strong_parameter_load_rejected :
    (decodeEntryOpcode env [] "ld.acquire.gpu.param.u32" [.register "%r1",address]).toOption =
      none := rfl
theorem release_load_rejected :
    (decodeEntryOpcode env [] "ld.release.gpu.global.u32" [.register "%r1",address]).toOption =
      none := rfl
theorem acquiring_store_rejected :
    (decodeEntryOpcode env [] "st.acquire.gpu.global.u32" [address,.register "%r1"]).toOption =
      none := rfl
theorem const_store_rejected :
    (decodeEntryOpcode env [] "st.const.u32" [address,.register "%r1"]).toOption = none := rfl
theorem entry_parameter_store_rejected :
    (decodeEntryOpcode env [] "st.param.u32" [address,.register "%r1"]).toOption = none := rfl
theorem unknown_cache_operator_not_discarded :
    (decodeEntryOpcode env [] "ld.global.nc.u32" [.register "%r1",address]).toOption = none := rfl
theorem vector_access_decoded_without_scalar_fallback :
    (do
      let operation←decodeEntryOpcode env [] "ld.global.v4.u32"
        [.vector [.register "%r0",.register "%r1",.register "%r2",.register "%r3"],address]
      pure (match operation with | .vectorLoad _=>true | _=>false) : M Bool) =
      .ok true := rfl
theorem unsupported_wide_access_rejected :
    (decodeEntryOpcode env [] "ld.global.b128" [.register "%rd1",address]).toOption = none := rfl
theorem scalar_atomic_old_value_destination_preserved :
    decodeEntryOpcode env [] "atom.global.relaxed.gpu.add.u32"
      [.register "%r0",address,.literal "1"] =
      .ok (.atomic ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,
        some 0,⟨.register 4,0⟩,.immediate (.bits 32 1),none,.add⟩) := rfl
theorem atomic_default_semantics_scope :
    decodeEntryOpcode env [] "atom.global.add.u32" [.register "%r0",address,.literal "1"] =
      .ok (.atomic ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,
        some 0,⟨.register 4,0⟩,.immediate (.bits 32 1),none,.add⟩) := rfl
theorem atomic_sink_remains_atom :
    decodeEntryOpcode env [] "atom.global.add.u32" [.sink,address,.literal "1"] =
      .ok (.atomic ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,
        none,⟨.register 4,0⟩,.immediate (.bits 32 1),none,.add⟩) := rfl
theorem cas_compare_and_replacement_kept_separate :
    decodeEntryOpcode env [] "atom.global.cas.b32"
      [.register "%r0",address,.literal "1",.literal "2"] =
      .ok (.atomic ⟨.raw .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,
        some 0,⟨.register 4,0⟩,.immediate (.bits 32 1),
        some (.immediate (.bits 32 2)),.cas⟩) := rfl
theorem missing_cas_replacement_rejected :
    (decodeEntryOpcode env [] "atom.global.cas.b32"
      [.register "%r0",address,.literal "1"]).toOption = none := rfl
theorem extra_atomic_replacement_rejected :
    (decodeEntryOpcode env [] "atom.global.add.u32"
      [.register "%r0",address,.literal "1",.literal "2"]).toOption = none := rfl
theorem readonly_atomic_space_rejected :
    (decodeEntryOpcode env [] "atom.const.add.u32"
      [.register "%r0",address,.literal "1"]).toOption = none := rfl
theorem illegal_atomic_type_operator_rejected :
    (decodeEntryOpcode env [] "atom.global.add.b32"
      [.register "%r0",address,.literal "1"]).toOption = none := rfl
theorem weak_atomic_semantics_rejected :
    (decodeEntryOpcode env [] "atom.global.weak.gpu.add.u32"
      [.register "%r0",address,.literal "1"]).toOption = none := rfl
theorem integer_atomic_noftz_rejected :
    (decodeEntryOpcode env [] "atom.global.add.noftz.u32"
      [.register "%r0",address,.literal "1"]).toOption = none := rfl
theorem unimplemented_reduction_not_atomic_fallback :
    (decodeEntryOpcode env [] "red.global.add.u32" [address,.literal "1"]).toOption = none := rfl

theorem predicated_atomic_keeps_source_guard :
    decodeEntryInstruction
      {env with registers := env.registers ++ [⟨"%p".toList,1,1⟩]} []
      (.instruction (some ("%p0",true)) "atom.global.add.u32"
        [.register "%r0",address,.literal "1"]) =
      .ok ⟨some ⟨12,true⟩,.atomic ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,
        some 0,⟨.register 4,0⟩,.immediate (.bits 32 1),none,.add⟩⟩ := rfl


/-- PTX ISA 9.4 §9.7.10.11 requires .reg source storage. -/
theorem immediate_u32_store_source_rejected :
    (decodeEntryOpcode env [] "st.global.u32" [address,.literal "1"]).toOption=none := rfl
theorem immediate_u64_store_source_rejected :
    (decodeEntryOpcode env [] "st.shared.u64" [address,.literal "0"]).toOption=none := rfl
theorem named_register_store_source_preserved :
    decodeEntryOpcode ⟨[⟨"value".toList,0,64⟩],[]⟩ [] "st.shared.u64"
      [.address [.literal "0"],.symbol "value"] =
      .ok (.store ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,
        .register 0,⟨.immediate (.bits 64 0),0⟩⟩) := rfl

end PTX.Model.Tests.MemorySource
