import Kernels.HopperMatmulParam.InputByteLayoutProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every byte inside a disjoint A/B/C buffer is ordinary data. This is
proved from actual launch metadata, never assumed as a new Pre condition. -/
theorem pre_buffer_byte_ordinary (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (different : buffer≠.arguments)
    (offset : Nat) (inside : offset<p.byteLength buffer) :
    (memory p initial).addressing.entryParameterAddress ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset))=.ok none:=by
  have noWrap:=pre.noWrap buffer
  have rawSmall : (p.pointer buffer).toNat+offset<2^64:=by omega
  have outside : ¬p.parameterWindow.contains
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)):=by
    intro hit
    change p.parameterWindow.base.toNat≤_ ∧ _<p.parameterWindow.base.toNat+p.parameterWindow.size at hit
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt rawSmall] at hit
    have disjoint:=pre.disjoint .arguments buffer (Ne.symm different)
    change p.parameterWindow.base.toNat+p.parameterWindow.size≤(p.pointer buffer).toNat ∨
      (p.pointer buffer).toNat+p.byteLength buffer≤p.parameterWindow.base.toNat at disjoint
    rcases disjoint with before | after <;> omega
  simp [memory,AddressModel.entryParameterAddress,AddressWidths.forSpace,AddressModel.truncate64_eq,
    AddressModel.parameterAliasOfGlobal,AddressModel.parameterAliasWindows,outside,pure,Except.pure]

#print axioms pre_buffer_byte_ordinary
end HopperMatmulParam
