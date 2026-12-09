import Common.Proof.Values.SwizzleRangeRules
import Kernels.HopperMatmulParam.SourceCopyElementWitnessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem tile_buffer_ranges (stage role : Fin 2) :
    tileOffset stage role%32=0 ∧ roleTransferBytes role%32=0 ∧
      tileOffset stage role+roleTransferBytes role ≤ 4608 := by
  fin_cases stage <;> fin_cases role <;> decide

/-- Actual swizzled element addresses stay in their selected A/B stage
buffer, including both bytes of each f16 access. -/
theorem source_copy_raw_address_range
    (p : Params) (stage role : Fin 2) (element : Nat)
    (inside : 2*(element+1) ≤ roleTransferBytes role) :
    let raw:=(inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element
    tileOffset stage role ≤ raw.toNat ∧
      raw.toNat+2 ≤ tileOffset stage role+roleTransferBytes role ∧ raw.toNat%2=0 := by
  let base:=tileOffset stage role
  let before : BitVec 64:=BitVec.ofNat 64 base+BitVec.ofNat 64 (element*2)
  have ranges:=tile_buffer_ranges stage role
  have baseSmall : base < 2^64 := by dsimp only [base];omega
  have offsetSmall : element*2 < 2^64 := by omega
  have sumSmall : base+element*2 < 2^64 := by dsimp only [base];omega
  have number : before.toNat=base+element*2 := by
    change (base%(2^64)+(element*2)%(2^64))%(2^64)=_
    rw [Nat.mod_eq_of_lt baseSmall,Nat.mod_eq_of_lt offsetSmall,Nat.mod_eq_of_lt sumSmall]
  have raw : (inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element=
      swizzle16 .b32 before := by
    fin_cases role <;> rfl
  rw [raw]
  have interval:=swizzle32_aligned_interval before base (roleTransferBytes role)
    ranges.1 ranges.2.1 (by omega) (by omega)
  have even:=swizzle32_even before (by rw [number];dsimp only [base];omega)
  exact ⟨interval.1,by dsimp only [base] at *;omega,even⟩

theorem shared_small_address_resolves
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (small : raw.toNat < 2^32) :
    (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId thread).cta,raw⟩ := by
  have truncated : AddressWidth.truncate .b32 raw=raw := by
    apply BitVec.eq_of_toNat_eq
    simp only [AddressWidth.truncate,AddressWidth.bits,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt raw.isLt]
  simpa only [memory,AddressModel.resolve,AddressWidths.forSpace,truncated,
    AddressModel.directTarget]

/-- Physical byte locations of the real constructor are in exactly this
copy's physical stage/role interval. This retains the actual access/payload. -/
theorem source_copy_access_physical_range
    (p : Params) (initial : InitialMemory) (stage role : Fin 2)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes role)
    (payload : EncodedScalar) (two : payload.size=2) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
      .sharedCTA ((inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element)
        payload payload.size=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    byte.allocation=6 ∧ tileOffset stage role ≤ byte.offset ∧
      byte.offset < tileOffset stage role+roleTransferBytes role ∧
      let raw:=(inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element
      raw.toNat ≤ byte.offset ∧ byte.offset < raw.toNat+2 := by
  let raw:=(inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset stage role)) element
  have range:=source_copy_raw_address_range p stage role element inside
  change tileOffset stage role ≤ raw.toNat ∧
    raw.toNat+2 ≤ tileOffset stage role+roleTransferBytes role ∧ raw.toNat%2=0 at range
  have bufferRange:=tile_buffer_ranges stage role
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p initial) ((geometry p).threadId (coord p 0)) .sharedCTA raw payload payload.size access made
  rw [shared_small_address_resolves p initial (coord p 0) raw (by omega)] at resolved
  have addressEq:=Option.some.inj resolved
  subst address
  obtain ⟨virtual,readValue,layout⟩:=physical
  have contains : access.footprint.contains virtual := by
    by_contra missing
    simp [MemoryAccess.atAddress,missing] at readValue
  have space : virtual.space=.shared ((geometry p).threadId (coord p 0)).cta :=
    contains.1.trans spaceEq
  have within : raw.toNat ≤ virtual.offset.toNat ∧ virtual.offset.toNat < raw.toNat+2 := by
    have bounds:=contains.2
    rw [baseEq,sizeEq,two] at bounds
    exact bounds
  have lower : tileOffset stage role ≤ virtual.offset.toNat := by omega
  have upper : virtual.offset.toNat < tileOffset stage role+roleTransferBytes role := by omega
  have small : virtual.offset.toNat < 4624 := by omega
  have actualLayout : (memory p initial).layout virtual=some ⟨6,virtual.offset.toNat⟩ := by
    simp [memory,space,thread_cta,small]
  have equal:=Option.some.inj (layout.symm.trans actualLayout)
  rw [equal]
  exact ⟨rfl,lower,upper,within⟩

#print axioms source_copy_raw_address_range
#print axioms shared_small_address_resolves
#print axioms source_copy_access_physical_range
end HopperMatmulParam
