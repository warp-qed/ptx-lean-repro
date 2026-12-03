import Kernels.AmpereTiledMatmul.BootstrapMmaClassification
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem active_thread_metadata (lane : Fin 32) :
    ((geometry params).threadId (thread 1 lane)).cta=
      ((geometry params).threadId (thread 1 0)).cta ∧
    ((geometry params).threadId (thread 1 lane)).warp=0 ∧
    ((geometry params).threadId (thread 1 lane)).lane=lane := by
  refine ⟨rfl,?_,(concrete_rows lane).2.2⟩
  change lane.val/32=0
  exact Nat.div_eq_of_lt lane.isLt

def mmaMatching : Mma16816Matching := ⟨fun _=>0⟩
noncomputable def actualMmaGroup : Mma16816Group :=
  ⟨fun lane=>activeEventId lane 31,fun lane=>activePoint lane 85 0 0,fun _=>recordMma⟩

theorem actual_mma_group_valid (profile : MachineProfile) (lane : Fin 32) :
    (graph profile).validMma16816Group mmaMatching (activeEventId lane 31)
      (activePoint lane 85 0 0) recordMma actualMmaGroup := by
  intro peer
  refine ⟨mma_event profile peer,?_,?_,?_,rfl,rfl,rfl⟩
  · exact (active_thread_metadata peer).1.trans (active_thread_metadata lane).1.symm
  · exact (active_thread_metadata peer).2.1.trans (active_thread_metadata lane).2.1.symm
  · exact (active_thread_metadata peer).2.2

theorem actual_mma_protocol (profile : MachineProfile) :
    (graph profile).Mma16816Protocol (geometry params) mmaMatching where
  form:=by
    intro id point record h
    obtain ⟨lane,rfl,rfl,rfl⟩:=mma_classification profile id point record h
    rfl
  complete:=by
    intro id point record h
    obtain ⟨lane,rfl,rfl,rfl⟩:=mma_classification profile id point record h
    refine ⟨actualMmaGroup,actual_mma_group_valid profile lane,?_⟩
    intro peer
    exact (geometry params).threadId_mem (thread 1 peer)
  unique:=by
    intro a b p q ra rb ha hb threadEq _
    obtain ⟨lane,rfl,rfl,rfl⟩:=mma_classification profile a p ra ha
    obtain ⟨peer,rfl,rfl,rfl⟩:=mma_classification profile b q rb hb
    have laneEq : lane=peer := by
      have h:=congrArg ThreadId.lane threadEq
      exact ((active_thread_metadata lane).2.2.symm.trans h).trans
        (active_thread_metadata peer).2.2
    subst peer
    rfl
  generationOrder:=by
    intro a b p q ra rb ha hb hpo
    have hp:=(mma_info profile a p ra ha).1
    have hq:=(mma_info profile b q rb hb).1
    obtain ⟨lane,rfl,rfl,rfl⟩:=mma_classification profile a p ra ha
    obtain ⟨peer,rfl,rfl,rfl⟩:=mma_classification profile b q rb hb
    obtain ⟨pp,qq,hpp,hqq,before⟩:=hpo
    have peq:=Option.some.inj (hp.symm.trans hpp)
    have qeq:=Option.some.inj (hq.symm.trans hqq)
    subst pp
    subst qq
    simp [ProgramPoint.before,activePoint] at before
  result:=by
    intro id point record group h valid element
    obtain ⟨lane,rfl,rfl,rfl⟩:=mma_classification profile id point record h
    have records : group.record=(fun _=>recordMma) := by
      funext peer
      exact (mma_classification profile _ _ _ (valid peer).1).choose_spec.2.2
    rw [records]
    simp [recordMma,MachineState.MmaData.record,mmaData,mma16816Expected,
      mma16816AValue,mma16816BValue,realFinSum]

#print axioms active_thread_metadata
#print axioms actual_mma_group_valid
#print axioms actual_mma_protocol
end AmpereTiledMatmul.ParameterDependencyForward
