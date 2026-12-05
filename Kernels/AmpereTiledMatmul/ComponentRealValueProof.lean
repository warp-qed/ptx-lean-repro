import Kernels.AmpereTiledMatmul.ComponentTileByteProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Equality is derived by comparing the actual constructor encoding with
the recovered input bytes, including the canonical zero-byte encoding. -/
theorem a_component_values_from_input_bytes (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16)
    (s next : MachineState) (O : Oracle) (d : MachineState.LdMatrixData loadAInstruction)
    (valid : d.Valid s next (geometry p) thread (memory p) O)
    (bytes : AComponentInputBytes p initial thread slice d) :
    ∀ (matrix : Fin 4) (half : Fin 2),
      d.values matrix half=aInputTile p initial a b pre thread active slice before
        (mma16816A ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).row
        (mma16816A ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).column := by
  intro matrix half
  refine represented_real_unique .f16 (realBytes .f16 (d.values matrix half)) _ _
    (realBytes_represents .f16 (d.values matrix half)) ?_
  intro byte
  obtain ⟨sizeCodec,encoding⟩:=MachineState.LdMatrixData.component_payload s next (geometry p) thread
    (memory p) O loadAInstruction d valid matrix half
  obtain ⟨sizeRead,input⟩:=bytes matrix half
  let access:=d.accesses (ldMatrixComponentIndex .four matrix half)
  let i : Fin access.footprint.size:=byte.cast sizeCodec.symm
  have codeCast : i.cast sizeCodec=byte:=Fin.ext rfl
  have inputCast : i.cast sizeRead=byte:=Fin.ext rfl
  have encoded:=encoding i
  rw [codeCast] at encoded
  have decoded:=a_component_initial_bytes_as_tile p initial a b pre thread active slice before
    ⟨2*matrix.val+half.val,by omega⟩ (i.cast sizeRead)
  rw [inputCast] at decoded
  exact encoded.symm.trans ((input i).trans decoded)

theorem b_component_values_from_input_bytes (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16)
    (s next : MachineState) (O : Oracle) (d : MachineState.LdMatrixData loadBInstruction)
    (valid : d.Valid s next (geometry p) thread (memory p) O)
    (bytes : BComponentInputBytes p initial thread slice d) :
    ∀ (matrix : Fin 2) (half : Fin 2),
      d.values matrix half=bInputTile p initial a b pre thread active slice before
        (mma16816B ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).row
        (mma16816B ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).column := by
  intro matrix half
  refine represented_real_unique .f16 (realBytes .f16 (d.values matrix half)) _ _
    (realBytes_represents .f16 (d.values matrix half)) ?_
  intro byte
  obtain ⟨sizeCodec,encoding⟩:=MachineState.LdMatrixData.component_payload s next (geometry p) thread
    (memory p) O loadBInstruction d valid matrix half
  obtain ⟨sizeRead,input⟩:=bytes matrix half
  let access:=d.accesses (ldMatrixComponentIndex .two matrix half)
  let i : Fin access.footprint.size:=byte.cast sizeCodec.symm
  have codeCast : i.cast sizeCodec=byte:=Fin.ext rfl
  have inputCast : i.cast sizeRead=byte:=Fin.ext rfl
  have encoded:=encoding i
  rw [codeCast] at encoded
  have decoded:=b_component_initial_bytes_as_tile p initial a b pre thread active slice before
    ⟨2*matrix.val+half.val,by omega⟩ (i.cast sizeRead)
  rw [inputCast] at decoded
  exact encoded.symm.trans ((input i).trans decoded)

#print axioms a_component_values_from_input_bytes
#print axioms b_component_values_from_input_bytes
end AmpereTiledMatmul.Verification
