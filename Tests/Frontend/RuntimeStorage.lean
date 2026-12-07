import Frontend.Launch
import Tests.Frontend.Storage

namespace PTX.Model.Tests.RuntimeStorage
open Source

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩

def memory (available : Nat) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[]⟩,
    fun address=>match address.space with
      | .shared _ | .local _=>
          if address.offset.toNat<available then some ⟨0,address.offset.toNat⟩ else none
      | _=>none,fun _=>none⟩

/-- The complete source adapter checks the fixed declaration, not merely
the bytes touched by its one load. No expected memory result is supplied. -/
theorem whole_launch_accepts_allocated_shared_and_local :
    (decodeSourceLaunch (Storage.storageModule ".shared" "ld.shared.u32") Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 4) (fun _=>.bits 0)).toOption.isSome=true ∧
    (decodeSourceLaunch (Storage.storageModule ".local" "ld.local.u32") Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 4) (fun _=>.bits 0)).toOption.isSome=true := by
  constructor <;> rfl

theorem whole_launch_rejects_missing_or_short_fixed_object :
    (decodeSourceLaunch (Storage.storageModule ".shared" "ld.shared.u32") Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 0) (fun _=>.bits 0)).toOption.isNone=true ∧
    (decodeSourceLaunch (Storage.storageModule ".local" "ld.local.u32") Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 3) (fun _=>.bits 0)).toOption.isNone=true := by
  constructor <;> rfl

def twoThreads : LaunchGeometry :=
  ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩

def firstThreadOnly : MemoryEnvironment :=
  { memory 4 with layout:=fun address=>match address.space with
      | .local owner=>if owner.lane.val=0 ∧ address.offset.toNat<4 then
          some ⟨0,address.offset.toNat⟩ else none
      | _=>none }

/-- Local storage for one representative thread cannot discharge the
allocation check for a two-thread launch. -/
theorem all_actual_local_owners_are_checked :
    (decodeSourceLaunch (Storage.storageModule ".local" "ld.local.u32") Storage.symbols {}
      twoThreads { signedDivisionRounding:=.towardZero } firstThreadOnly (fun _=>.bits 0)).toOption.isNone=true := rfl

theorem fixed_object_cannot_wrap_runtime_shared_width :
    validateSourceStorageObject geometry (memory 4)
      ⟨"tile",4,.sharedCTA,some 8,none⟩ ⟨"tile",64,BitVec.ofNat 64 (2^32-4)⟩ 8=
      .error "fixed source storage exceeds its runtime state-space address width" := rfl

#print axioms whole_launch_accepts_allocated_shared_and_local
#print axioms whole_launch_rejects_missing_or_short_fixed_object
#print axioms all_actual_local_owners_are_checked
#print axioms fixed_object_cannot_wrap_runtime_shared_width

theorem whole_vector_object_extent_is_checked :
    (decodeSourceLaunch Storage.vectorStorageModule Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 16) (fun _=>.bits 0)).toOption.isSome=true ∧
    (decodeSourceLaunch Storage.vectorStorageModule Storage.symbols {}
      geometry { signedDivisionRounding:=.towardZero } (memory 15) (fun _=>.bits 0)).toOption.isNone=true := by
  constructor <;> rfl

#print axioms whole_vector_object_extent_is_checked

end PTX.Model.Tests.RuntimeStorage
