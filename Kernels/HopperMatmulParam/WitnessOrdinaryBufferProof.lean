import Kernels.HopperMatmulParam.InputByteLayoutProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Ordinary matrix/output buffers are disjoint from the immutable launch
object under the actual ABI's existing Pre. -/
theorem buffer_input_is_ordinary
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (ordinary : buffer≠.arguments)
    (offset : Nat) (inside : offset < p.byteLength buffer) :
    (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset))=.ok none := by
  have noWrap:=pre.noWrap buffer
  have bound : (p.pointer buffer).toNat+offset < 2^64 := by omega
  have rawNat : (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)).toNat=
      (p.pointer buffer).toNat+offset:=Nat.mod_eq_of_lt bound
  have disjoint:=pre.disjoint buffer .arguments ordinary
  have outside : ¬p.parameterWindow.contains
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) := by
    intro hit
    change p.parameterWindow.base.toNat ≤
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)).toNat ∧
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)).toNat <
        p.parameterWindow.base.toNat+p.parameterWindow.size at hit
    rw [rawNat] at hit
    change (p.pointer buffer).toNat+p.byteLength buffer≤p.parameterWindow.base.toNat ∨
      p.parameterWindow.base.toNat+p.parameterWindow.size≤(p.pointer buffer).toNat at disjoint
    omega
  simp [AddressModel.entryParameterAddress,AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows,memory,AddressWidths.forSpace,AddressModel.truncate64_eq,outside,
      pure,Except.pure]

theorem buffer_input_span
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (ordinary : buffer≠.arguments)
    (offset size : Nat) (positive : 0 < size) (inside : offset+size ≤ p.byteLength buffer) :
    (memory p initial).addressing.parameterSpanCompatible ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) size=true := by
  have first:=buffer_input_is_ordinary p initial a b pre thread buffer ordinary offset (by omega)
  change (match (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) with
    | .error _=>false
    | .ok first=>(List.range size).all fun index=>
      let expected:=first.map fun address=>ByteAddress.mk address.space (address.offset+BitVec.ofNat 64 index)
      match (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)+BitVec.ofNat 64 index) with
      | .ok actual=>actual==expected
      | .error _=>false)=true
  rw [first]
  apply List.all_eq_true.mpr
  intro index member
  have before:=List.mem_range.mp member
  have shift : BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)+BitVec.ofNat 64 index=
      BitVec.ofNat 64 ((p.pointer buffer).toNat+(offset+index)) := by
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
  rw [shift,buffer_input_is_ordinary p initial a b pre thread buffer ordinary (offset+index) (by omega)]
  rfl
#print axioms buffer_input_is_ordinary
#print axioms buffer_input_span
end HopperMatmulParam.Witness
