import Kernels.AmpereTiledMatmul.BootstrapLdClassification
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable def ldMatching (profile : MachineProfile) : LdMatrixMatching :=
  ⟨fun id=>if ((graph profile).programPoint id).map ProgramPoint.instruction=some 84 then 1 else 0⟩

theorem ld_a_generation (profile : MachineProfile) (lane : Fin 32) :
    (ldMatching profile).generation (activeEventId lane 17)=0 := by
  have h:=(ld_info profile _ _ _ (matrix_a_event profile lane)).1
  simp [ldMatching,h,activePoint]
theorem ld_b_generation (profile : MachineProfile) (lane : Fin 32) :
    (ldMatching profile).generation (activeEventId lane 26)=1 := by
  have h:=(ld_info profile _ _ _ (matrix_b_event profile lane)).1
  simp [ldMatching,h,activePoint]

noncomputable def actualLdGroupA : LdMatrixGroup :=
  ⟨fun lane=>activeEventId lane 17,fun lane=>activePoint lane 83 0 0,recordA⟩
noncomputable def actualLdGroupB : LdMatrixGroup :=
  ⟨fun lane=>activeEventId lane 26,fun lane=>activePoint lane 84 0 0,recordB⟩

theorem actual_ld_a_group_valid (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).validLdMatrixGroup (ldMatching profile) (activeEventId lane 17)
      (activePoint lane 83 0 0) (recordA lane) actualLdGroupA := by
  intro peer
  refine ⟨matrix_a_event profile peer,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · exact (active_thread_metadata peer).1.trans (active_thread_metadata lane).1.symm
  · exact (active_thread_metadata peer).2.1.trans (active_thread_metadata lane).2.1.symm
  · exact (active_thread_metadata peer).2.2
  · exact (ld_a_generation profile peer).trans (ld_a_generation profile lane).symm

theorem actual_ld_b_group_valid (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).validLdMatrixGroup (ldMatching profile) (activeEventId lane 26)
      (activePoint lane 84 0 0) (recordB lane) actualLdGroupB := by
  intro peer
  refine ⟨matrix_b_event profile peer,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · exact (active_thread_metadata peer).1.trans (active_thread_metadata lane).1.symm
  · exact (active_thread_metadata peer).2.1.trans (active_thread_metadata lane).2.1.symm
  · exact (active_thread_metadata peer).2.2
  · exact (ld_b_generation profile peer).trans (ld_b_generation profile lane).symm

theorem valid_ld_a_records (profile : MachineProfile) (lane : Fin 32) (group : LdMatrixGroup)
    (valid : (graph profile).validLdMatrixGroup (ldMatching profile) (activeEventId lane 17)
      (activePoint lane 83 0 0) (recordA lane) group) :
    ∀ peer,group.record peer=recordA peer := by
  intro peer
  have member:=valid peer
  obtain ⟨supplier,first | second⟩:=ld_classification profile _ _ _ member.1
  · rcases first with ⟨idEq,pointEq,recordEq⟩
    have laneEq : supplier=peer := by
      have h:=member.2.2.2.1
      rw [pointEq] at h
      exact (active_thread_metadata supplier).2.2.symm.trans h
    simpa only [laneEq] using recordEq
  · rcases second with ⟨_,_,recordEq⟩
    have bad:=member.2.2.2.2.2.1
    rw [recordEq] at bad
    change 83=82 at bad
    contradiction

theorem valid_ld_b_records (profile : MachineProfile) (lane : Fin 32) (group : LdMatrixGroup)
    (valid : (graph profile).validLdMatrixGroup (ldMatching profile) (activeEventId lane 26)
      (activePoint lane 84 0 0) (recordB lane) group) :
    ∀ peer,group.record peer=recordB peer := by
  intro peer
  have member:=valid peer
  obtain ⟨supplier,first | second⟩:=ld_classification profile _ _ _ member.1
  · rcases first with ⟨_,_,recordEq⟩
    have bad:=member.2.2.2.2.2.1
    rw [recordEq] at bad
    change 82=83 at bad
    contradiction
  · rcases second with ⟨idEq,pointEq,recordEq⟩
    have laneEq : supplier=peer := by
      have h:=member.2.2.2.1
      rw [pointEq] at h
      exact (active_thread_metadata supplier).2.2.symm.trans h
    simpa only [laneEq] using recordEq

#print axioms ld_a_generation
#print axioms ld_b_generation
#print axioms actual_ld_a_group_valid
#print axioms actual_ld_b_group_valid
#print axioms valid_ld_a_records
#print axioms valid_ld_b_records
end AmpereTiledMatmul.ParameterDependencyForward
