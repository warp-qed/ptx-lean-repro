import Tests.Execution.TensorMapHistory.ParameterProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState

/-- All three descriptor operations use the same actual global128B object:
whole-object update, ranged proxy acquire, and asynchronous TMA read. -/
def descriptorPayloadAccess (payload : Fin 128 → SymbolicByte) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,256,128,by decide,by decide⟩,payload⟩
def descriptorAccess (map : TensorMap2D) : MemoryAccess SymbolicByte :=
  descriptorPayloadAccess (SymbolicByte.tensorMapFragment map)

theorem descriptor_payload_access (grid : Nat) (generic : Bool) (alignment : Nat)
    (positive : 0<alignment) (aligned : 256%alignment=0) (payload : Fin 128 → SymbolicByte) :
    makeMemoryAccess (memory grid) (thread grid) (if generic then .generic else .global) 256
      ⟨128,by decide,payload⟩ alignment=.ok (descriptorPayloadAccess payload) := by
  apply makeMemoryAccess_of_valid (hinput:=by cases generic <;> rfl) _ _ _ _ _ alignment ⟨.global 0,256⟩
  · cases generic <;> rfl
  · exact positive
  · exact aligned
  · exact aligned
  · intro i
    have hi : i.val<128:=i.isLt
    have small : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    cases generic <;>
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq,AddressModel.matchingWindows,Footprint.byteAt,BitVec.add_def,small,thread,geometry,coord,LaunchGeometry.threadId]
  · intro i
    have hi : i.val<128:=i.isLt
    have hm : (256+i.val)%2^64=256+i.val := Nat.mod_eq_of_lt (by omega)
    change ((memory grid).layout ⟨.global 0,BitVec.ofNat 64 (256+i.val)⟩).isSome=true
    have offset : (BitVec.ofNat 64 (256+i.val)).toNat=256+i.val := hm
    simp only [memory,offset]
    rw [if_pos ⟨by omega,by omega⟩]
    rfl

theorem descriptor_access (grid : Nat) (generic : Bool) (alignment : Nat)
    (positive : 0<alignment) (aligned : 256%alignment=0) (map : TensorMap2D) :
    makeMemoryAccess (memory grid) (thread grid) (if generic then .generic else .global) 256
      (tensorMapObjectBytes map) alignment=.ok (descriptorAccess map) :=
  descriptor_payload_access grid generic alignment positive aligned (SymbolicByte.tensorMapFragment map)

def barrierAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared (thread 1).cta,128,8,by decide,by decide⟩,fun _=>.bits 0⟩

theorem barrier_access :
    makeMemoryAccess (memory 1) (thread 1) .sharedCTA 128
      ⟨8,by decide,fun _=>.bits 0⟩ 8=.ok barrierAccess := by
  apply makeMemoryAccess_of_valid (hinput:=by rfl) _ _ _ _ _ 8 ⟨.shared (thread 1).cta,128⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

def sharedAccess (offset : Fin 2) (word : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared (thread 1).cta,BitVec.ofNat 64 (8*offset.val),8,by decide,
    by have h:=offset.isLt;change (8*offset.val)%2^64+8≤2^64;omega⟩,integerBytes 8 word⟩

theorem shared_access (offset : Fin 2) (word : BitVec 64) :
    makeMemoryAccess (memory 1) (thread 1) .sharedCTA (BitVec.ofNat 64 (8*offset.val))
      ⟨8,by decide,integerBytes 8 word⟩ 8=.ok (sharedAccess offset word) := by
  apply makeMemoryAccess_of_valid (hinput:=by rfl) _ _ _ _ _ 8
    ⟨.shared (thread 1).cta,BitVec.ofNat 64 (8*offset.val)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      AddressModel.truncate64_eq]
  · decide
  · fin_cases offset <;> decide
  · fin_cases offset <;> decide
  · intro i
    fin_cases offset <;> fin_cases i <;>
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq,AddressModel.matchingWindows,Footprint.byteAt,BitVec.add_def,thread,geometry,coord,LaunchGeometry.threadId]
  · intro i
    fin_cases offset <;> fin_cases i <;> simp [memory,Footprint.byteAt]

#print axioms descriptor_access
#print axioms barrier_access
#print axioms shared_access
end PTX.Model.Tests.TensorMapHistory
