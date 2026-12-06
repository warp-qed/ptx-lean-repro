import Kernels.HopperMatmulParam.GlobalBufferLayoutProof
import Kernels.HopperMatmulParam.OutputLayoutProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every byte of an actual source output store resolves to C under the
original launch's bounds and disjointness. The access and payload are the
ones constructed by the interpreter. -/
theorem actual_output_store_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (element : Fin 4) (value : ℝ)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access)
    (i : Fin access.footprint.size) :
    ∃ offset,offset<2048 ∧ (memory p initial).layout (access.footprint.byteAt i)=some ⟨2,offset⟩ := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,matching,allocated⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ 4 access made
  have byteAddress:=matching i
  simp only [memory,AddressModel.resolve,AddressWidths.forSpace,AddressModel.truncate64_eq,
    AddressModel.directTarget,geometry,LaunchGeometry.threadId] at byteAddress
  have index : i.val<4:=by simpa only [sizeEq] using i.isLt
  let cell:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element
  let offset:=4*(cell.row.val*8+cell.column.val)+i.val
  have bound : offset<2048:=by
    have row:=cell.row.isLt
    have column : cell.column.val<8:=cell.column.isLt
    dsimp [offset]
    omega
  have offsetSmall : offset<2^64:=by omega
  have byteSmall : i.val<2^64:=by omega
  have coordinateSmall : 4*(cell.row.val*8+cell.column.val)<2^64:=by omega
  have sumBits : BitVec.ofNat 64 (4*(cell.row.val*8+cell.column.val))+BitVec.ofNat 64 i.val=
      BitVec.ofNat 64 offset:=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.add_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt coordinateSmall,Nat.mod_eq_of_lt byteSmall]
    rfl
  have sourceAddress : (p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element)=
      p.c+BitVec.ofNat 64 (4*(cell.row.val*8+cell.column.val)):=by
    rw [BitVec.add_assoc,actual_output_cell_address]
  have actual : access.footprint.byteAt i=
      ⟨.global p.launch.device,p.c+BitVec.ofNat 64 offset⟩:=by
    have equal:=Option.some.inj byteAddress
    rw [sourceAddress,BitVec.add_assoc,sumBits] at equal
    exact equal.symm
  refine ⟨offset,bound,?_⟩
  rw [actual]
  exact pre_buffer_byte_layout p initial a b pre .c offset bound

#print axioms actual_output_store_byte_layout
end HopperMatmulParam
