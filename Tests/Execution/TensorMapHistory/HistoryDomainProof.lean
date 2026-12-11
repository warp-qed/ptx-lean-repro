import Tests.Execution.TensorMapHistory.CandidateProof
import Common.PTX.Composition.SequentialMemoryAdmission
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 4096

def descriptorSite (i : Fin 128) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (256+i.val)⟩,⟨0,i.val⟩⟩
def oldTensorSite (i : Fin 16) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (512+i.val)⟩,⟨1,i.val⟩⟩
def newTensorSite (i : Fin 16) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (1024+i.val)⟩,⟨2,i.val⟩⟩
def globalSites : List GlobalObservationSite :=
  List.ofFn descriptorSite ++ List.ofFn oldTensorSite ++ List.ofFn newTensorSite

theorem descriptor_site_resolved (grid : Nat) (i : Fin 128) :
    (memory grid).layout (descriptorSite i).address=some (descriptorSite i).physical := by
  have hi:=i.isLt
  have offset : (BitVec.ofNat 64 (256+i.val)).toNat=256+i.val := Nat.mod_eq_of_lt (by omega)
  simp only [descriptorSite,memory,offset]
  rw [ite_eq_left ⟨by omega,by omega⟩]
  simp

theorem old_site_resolved (grid : Nat) (i : Fin 16) :
    (memory grid).layout (oldTensorSite i).address=some (oldTensorSite i).physical := by
  have hi:=i.isLt
  have offset : (BitVec.ofNat 64 (512+i.val)).toNat=512+i.val := Nat.mod_eq_of_lt (by omega)
  simp only [oldTensorSite,memory,offset]
  rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,by omega⟩]
  simp

theorem new_site_resolved (grid : Nat) (i : Fin 16) :
    (memory grid).layout (newTensorSite i).address=some (newTensorSite i).physical := by
  have hi:=i.isLt
  have offset : (BitVec.ofNat 64 (1024+i.val)).toNat=1024+i.val := Nat.mod_eq_of_lt (by omega)
  simp only [newTensorSite,memory,offset]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left ⟨by omega,by omega⟩]
  simp

def domain (grid : Nat) : GlobalObservationDomain (memory grid).layout where
  sites:=globalSites
  global:=by
    intro site member
    simp only [globalSites,List.mem_append,List.mem_ofFn] at member
    rcases member with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩ <;> exact ⟨0,rfl⟩
  resolved:=by
    intro site member
    simp only [globalSites,List.mem_append,List.mem_ofFn] at member
    rcases member with (⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact descriptor_site_resolved grid i
    · exact old_site_resolved grid i
    · exact new_site_resolved grid i
  unique:=by decide
  covers:=by
    intro device offset physical found
    cases device with
    | succ device=>simp [memory] at found
    | zero=>
      simp only [memory] at found
      split at found
      · rename_i inside
        cases Option.some.inj found
        simp only [globalSites,List.map_append,List.map_ofFn,List.mem_append,List.mem_ofFn]
        exact Or.inl (Or.inl ⟨⟨offset.toNat-256,by omega⟩,rfl⟩)
      · split at found
        · rename_i inside
          cases Option.some.inj found
          simp only [globalSites,List.map_append,List.map_ofFn,List.mem_append,List.mem_ofFn]
          exact Or.inl (Or.inr ⟨⟨offset.toNat-512,by omega⟩,rfl⟩)
        · split at found
          · rename_i inside
            cases Option.some.inj found
            simp only [globalSites,List.map_append,List.map_ofFn,List.mem_append,List.mem_ofFn]
            exact Or.inr ⟨⟨offset.toNat-1024,by omega⟩,rfl⟩
          · cases found

#print axioms descriptor_site_resolved
#print axioms old_site_resolved
#print axioms new_site_resolved
end PTX.Model.Tests.TensorMapHistory
