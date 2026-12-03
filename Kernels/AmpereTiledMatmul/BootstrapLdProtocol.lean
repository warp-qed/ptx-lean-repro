import Kernels.AmpereTiledMatmul.BootstrapLdSources
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem actual_ld_protocol (profile : MachineProfile) :
    (graph profile).LdMatrixProtocol (geometry params) (ldMatching profile) where
  form:=by
    intro id point record h
    obtain ⟨lane,first | second⟩:=ld_classification profile id point record h
    · rcases first with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,fun _=>⟨_,rfl,rfl⟩⟩
    · rcases second with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,fun _=>⟨_,rfl,rfl⟩⟩
  rowAlignment:=by
    intro id point record h supplier address haddr
    obtain ⟨lane,first | second⟩:=ld_classification profile id point record h
    · rcases first with ⟨rfl,rfl,rfl⟩
      change some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowA lane⟩=some address at haddr
      cases haddr
      exact row_a_header lane
    · rcases second with ⟨rfl,rfl,rfl⟩
      change some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowB lane⟩=some address at haddr
      cases haddr
      change ((geometry params).threadId (thread 1 lane)).lane.val<16 at supplier
      rw [(active_thread_metadata lane).2.2] at supplier
      exact row_b_header lane supplier
  complete:=by
    intro id point record h
    obtain ⟨lane,first | second⟩:=ld_classification profile id point record h
    · rcases first with ⟨rfl,rfl,rfl⟩
      refine ⟨actualLdGroupA,actual_ld_a_group_valid profile lane,?_⟩
      intro peer
      exact (geometry params).threadId_mem (thread 1 peer)
    · rcases second with ⟨rfl,rfl,rfl⟩
      refine ⟨actualLdGroupB,actual_ld_b_group_valid profile lane,?_⟩
      intro peer
      exact (geometry params).threadId_mem (thread 1 peer)
  unique:=by
    intro a b p q ra rb ha hb threadEq generation
    obtain ⟨lane,first | first⟩:=ld_classification profile a p ra ha <;>
      obtain ⟨peer,second | second⟩:=ld_classification profile b q rb hb <;>
      rcases first with ⟨rfl,rfl,rfl⟩ <;>
      rcases second with ⟨rfl,rfl,rfl⟩
    all_goals simp only [ld_a_generation,ld_b_generation] at generation
    all_goals try contradiction
    all_goals
      have laneEq : lane=peer := by
        simpa only [activePoint,(active_thread_metadata lane).2.2,
          (active_thread_metadata peer).2.2] using congrArg ThreadId.lane threadEq
      subst peer
      rfl
  generationOrder:=by
    intro a b p q ra rb ha hb hpo
    have hp:=(ld_info profile a p ra ha).1
    have hq:=(ld_info profile b q rb hb).1
    obtain ⟨pp,qq,hpp,hqq,before⟩:=hpo
    have peq:=Option.some.inj (hp.symm.trans hpp)
    have qeq:=Option.some.inj (hq.symm.trans hqq)
    subst pp
    subst qq
    obtain ⟨lane,first | first⟩:=ld_classification profile a p ra ha <;>
      obtain ⟨peer,second | second⟩:=ld_classification profile b q rb hb <;>
      rcases first with ⟨rfl,rfl,rfl⟩ <;>
      rcases second with ⟨rfl,rfl,rfl⟩
    all_goals simp_all [ProgramPoint.before,activePoint,ld_a_generation,ld_b_generation]
  sources:=by
    intro id point record group h valid matrix half
    obtain ⟨lane,first | second⟩:=ld_classification profile id point record h
    · rcases first with ⟨rfl,rfl,rfl⟩
      have records : group.record=recordA := funext (valid_ld_a_records profile lane group valid)
      rw [records]
      exact actual_ld_a_source lane matrix half
    · rcases second with ⟨rfl,rfl,rfl⟩
      have records : group.record=recordB := funext (valid_ld_b_records profile lane group valid)
      rw [records]
      exact actual_ld_b_source lane matrix half

#print axioms actual_ld_protocol
end AmpereTiledMatmul.ParameterDependencyForward
