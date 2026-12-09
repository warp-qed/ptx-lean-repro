
import Common.PTX.Semantics.Memory
namespace PTX.Model.MachineState
/-- All transferred byte payloads and allocation/translation checks come
from the actual successful common memory-access constructor. -/
theorem makeMemoryAccess_sound
    (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (h : makeMemoryAccess environment thread space raw payload alignment = .ok access) :
    ∃ address, environment.addressing.resolve thread space raw = some address ∧
      access.footprint.space = address.space ∧ access.footprint.base = address.offset ∧
      access.footprint.size = payload.size ∧ HEq access.payload payload.bytes ∧
      0 < alignment ∧ raw.toNat % alignment = 0 ∧ address.offset.toNat % alignment = 0 ∧
      environment.addressing.footprintMatches thread space raw access.footprint ∧
      ∀ i : Fin access.footprint.size,
        (environment.layout (access.footprint.byteAt i)).isSome = true := by
  classical
  cases hr : environment.addressing.resolve thread space raw with
  | none => simp [makeMemoryAccess,hr,bind,Except.bind,pure,Except.pure,throw,throwThe] at h
  | some address =>
    simp only [makeMemoryAccess,hr,bind,Except.bind,pure,Except.pure,throw,throwThe] at h
    split at h
    · cases h
    · rename_i halign
      split at h
      · split at h
        · split at h
          · split at h
            · cases h
              refine ⟨address,rfl,rfl,rfl,rfl,HEq.rfl,?_,?_,?_,?_,?_⟩
              all_goals first | assumption | omega
            · cases h
          · cases h
        · cases h
      · cases h
theorem readOracleBytes_sound (oracle : Oracle) (query size : Nat)
    (positive : 0 < size) (payload : EncodedScalar)
    (h : readOracleBytes oracle query size positive = .ok payload) :
    payload.size = size ∧ oracle query = .bytes payload.size payload.bytes := by
  unfold readOracleBytes at h
  split at h
  · rename_i actual bytes horacle
    split at h
    · rename_i heq
      subst actual
      cases h
      exact ⟨rfl,horacle⟩
    · cases h
  · cases h

/-- The span guard is an actual evaluator condition, not a specification
assumption or a later consistency filter. -/
theorem makeMemoryAccess_input_span
    (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (success : makeMemoryAccess environment thread space raw payload alignment=.ok access) :
    environment.addressing.parameterSpanCompatible thread space raw payload.size=true:=by
  classical
  cases resolved : environment.addressing.resolve thread space raw with
  | none=>simp [makeMemoryAccess,resolved,bind,Except.bind,throw,throwThe] at success
  | some address=>
    simp only [makeMemoryAccess,resolved,bind,Except.bind,pure,Except.pure,throw,throwThe] at success
    split at success
    · cases success
    · split at success
      · split at success
        · split at success
          · split at success
            · assumption
            · cases success
          · cases success
        · cases success
      · cases success

#print axioms makeMemoryAccess_input_span

theorem makeMemoryAccess_of_valid
    (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (address : ByteAddress)
    (hresolve : environment.addressing.resolve thread space raw = some address)
    (hpositive : 0 < alignment) (hraw : raw.toNat % alignment = 0)
    (halign : address.offset.toNat % alignment = 0)
    (hbound : address.offset.toNat + payload.size ≤ 2^64)
    (hmatch : environment.addressing.footprintMatches thread space raw
      ⟨address.space,address.offset,payload.size,payload.positive,hbound⟩)
    (hallocated : ∀ i : Fin payload.size,
      (environment.layout
        ((⟨address.space,address.offset,payload.size,payload.positive,hbound⟩ : Footprint).byteAt i)).isSome)
    (hinput : environment.addressing.parameterSpanCompatible thread space raw payload.size=true) :
    makeMemoryAccess environment thread space raw payload alignment =
      .ok ⟨⟨address.space,address.offset,payload.size,payload.positive,hbound⟩,payload.bytes⟩ := by
  classical
  simp [makeMemoryAccess,hresolve,Nat.ne_of_gt hpositive,hraw,halign,hbound,hmatch,
    hallocated,hinput,bind,pure,Except.bind,Except.pure]

end PTX.Model.MachineState

namespace PTX.Model.MemoryAccess
universe u
variable {Byte : Type u}

theorem payload_apply_of_heq (access : MemoryAccess Byte) {n : Nat}
    (bytes : Fin n → Byte) (hsize : access.footprint.size=n) (hp : HEq access.payload bytes)
    (i : Fin access.footprint.size) :
    access.payload i=bytes (i.cast hsize) := by
  cases hsize
  exact congrFun (eq_of_heq hp) i

end PTX.Model.MemoryAccess

namespace PTX.Model.MemoryAccess
universe u
variable {Byte : Type u}

theorem atPhysical_iff_index (access : MemoryAccess Byte) (layout : Layout)
    (byte : PhysicalByte) (value : Byte) :
    access.atPhysical layout byte value ↔
      ∃ i : Fin access.footprint.size,
        layout (access.footprint.byteAt i)=some byte ∧ access.payload i=value := by
  constructor
  · rintro ⟨address,hvalue,hlayout⟩
    have hc : access.footprint.contains address := by
      by_contra hn
      simp [atAddress,hn] at hvalue
    let i : Fin access.footprint.size :=
      ⟨address.offset.toNat-access.footprint.base.toNat,by have h:=hc.2; omega⟩
    have hs : (access.footprint.byteAt i).space=address.space := hc.1.symm
    have hoff : (access.footprint.byteAt i).offset=address.offset := by
      apply BitVec.eq_of_toNat_eq
      rw [access.footprint.at_toNat]
      dsimp [i]
      have h:=hc.2
      omega
    have ha : access.footprint.byteAt i=address := by
      cases address
      dsimp only at hs hoff
      rw [←hs,←hoff]
    refine ⟨i,by simpa only [ha] using hlayout,?_⟩
    have hb := access.atAddress_byteAt i
    rw [ha] at hb
    exact Option.some.inj (hb.symm.trans hvalue)
  · rintro ⟨i,hlayout,rfl⟩
    exact ⟨access.footprint.byteAt i,access.atAddress_byteAt i,hlayout⟩
end PTX.Model.MemoryAccess
