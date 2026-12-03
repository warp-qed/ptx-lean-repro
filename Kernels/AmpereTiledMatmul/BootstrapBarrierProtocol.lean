import Kernels.AmpereTiledMatmul.BootstrapBarrierClassification
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable def barrierMatching (profile : MachineProfile) : BarrierMatching :=
  ⟨fun id=>if ((graph profile).programPoint id).map ProgramPoint.instruction=some 86 then 1 else 0⟩

theorem barrier_a_arrival_generation (profile : MachineProfile) (lane : Fin 32) :
    (barrierMatching profile).generation (activeEventId lane 15)=0 := by
  have h:=arrival_point profile _ _ _ (first_barrier_arrival profile lane)
  simp [barrierMatching,h,activePoint]
theorem barrier_a_return_generation (profile : MachineProfile) (lane : Fin 32) :
    (barrierMatching profile).generation (activeEventId lane 16)=0 := by
  have h:=return_point profile _ _ _ (first_barrier_return profile lane)
  simp [barrierMatching,h,activePoint]
theorem barrier_b_arrival_generation (profile : MachineProfile) (lane : Fin 32) :
    (barrierMatching profile).generation (activeEventId lane 32)=1 := by
  have h:=arrival_point profile _ _ _ (second_barrier_arrival profile lane)
  simp [barrierMatching,h,activePoint]
theorem barrier_b_return_generation (profile : MachineProfile) (lane : Fin 32) :
    (barrierMatching profile).generation (activeEventId lane 33)=1 := by
  have h:=return_point profile _ _ _ (second_barrier_return profile lane)
  simp [barrierMatching,h,activePoint]

theorem active_cta_member (tid : ThreadId) (target : Fin 32)
    (member : tid∈(geometry params).threads)
    (same : tid.cta=((geometry params).threadId (thread 1 target)).cta) :
    ∃ lane : Fin 32,tid=(geometry params).threadId (thread 1 lane) := by
  change tid∈(geometry params).threadCoords.map (geometry params).threadId at member
  rw [thread_coordinates] at member
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp member
  obtain ⟨cta,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨lane,_,eq⟩:=List.mem_map.mp ht
  subst t
  have blocks:=congrArg CTAId.block same
  change cta.val=1 at blocks
  have ctaEq : cta=(1 : Fin 2) := Fin.ext blocks
  subst cta
  exact ⟨lane,rfl⟩

theorem actual_barrier_protocol (profile : MachineProfile) :
    (graph profile).FullCTABarrierRules (geometry params) (barrierMatching profile) where
  resourceBounds:=by
    intro id point use h
    rw [(arrival_classification profile id point use h).1]
    decide
  ownArrival:=by
    intro id point use h
    obtain ⟨rfl,lane,first | second⟩:=return_classification profile id point use h
    · rcases first with ⟨rfl,rfl⟩
      refine ⟨activeEventId lane 15,?_,?_⟩
      · exact ⟨activePoint lane 82 0 0,barrierUse,first_barrier_arrival profile lane,
          rfl,rfl,(barrier_a_arrival_generation profile lane).trans (barrier_a_return_generation profile lane).symm⟩
      · exact ⟨_,_,arrival_point profile _ _ _ (first_barrier_arrival profile lane),
          return_point profile _ _ _ (first_barrier_return profile lane),rfl,Or.inr ⟨rfl,by change 0<1;decide⟩⟩
    · rcases second with ⟨rfl,rfl⟩
      refine ⟨activeEventId lane 32,?_,?_⟩
      · exact ⟨activePoint lane 86 0 0,barrierUse,second_barrier_arrival profile lane,
          rfl,rfl,(barrier_b_arrival_generation profile lane).trans (barrier_b_return_generation profile lane).symm⟩
      · exact ⟨_,_,arrival_point profile _ _ _ (second_barrier_arrival profile lane),
          return_point profile _ _ _ (second_barrier_return profile lane),rfl,Or.inr ⟨rfl,by change 0<1;decide⟩⟩
  uniqueArrival:=by
    intro a b p q ua ub ha hb threadEq _ generation
    obtain ⟨rfl,lane,first | first⟩:=arrival_classification profile a p ua ha <;>
      obtain ⟨rfl,peer,second | second⟩:=arrival_classification profile b q ub hb <;>
      rcases first with ⟨rfl,rfl⟩ <;> rcases second with ⟨rfl,rfl⟩
    all_goals simp only [barrier_a_arrival_generation,barrier_b_arrival_generation] at generation
    all_goals try contradiction
    all_goals
      have laneEq : lane=peer := by
        simpa only [activePoint,(active_thread_metadata lane).2.2,
          (active_thread_metadata peer).2.2] using congrArg ThreadId.lane threadEq
      subst peer
      rfl
  generationOrder:=by
    intro a b p q ua ub ha hb _ _ hpo
    have hp:=arrival_point profile a p ua ha
    have hq:=arrival_point profile b q ub hb
    obtain ⟨pp,qq,hpp,hqq,before⟩:=hpo
    have peq:=Option.some.inj (hp.symm.trans hpp)
    have qeq:=Option.some.inj (hq.symm.trans hqq)
    subst pp
    subst qq
    obtain ⟨rfl,lane,first | first⟩:=arrival_classification profile a p ua ha <;>
      obtain ⟨rfl,peer,second | second⟩:=arrival_classification profile b q ub hb <;>
      rcases first with ⟨rfl,rfl⟩ <;> rcases second with ⟨rfl,rfl⟩
    all_goals simp_all [ProgramPoint.before,activePoint,barrier_a_arrival_generation,barrier_b_arrival_generation]
  ready:=by
    intro id point use h _ tid member same
    obtain ⟨rfl,lane,first | second⟩:=return_classification profile id point use h
    · rcases first with ⟨rfl,rfl⟩
      obtain ⟨peer,rfl⟩:=active_cta_member tid lane member same
      left
      exact ⟨activeEventId peer 15,activePoint peer 82 0 0,barrierUse,
        first_barrier_arrival profile peer,rfl,rfl,
        (barrier_a_arrival_generation profile peer).trans (barrier_a_return_generation profile lane).symm⟩
    · rcases second with ⟨rfl,rfl⟩
      obtain ⟨peer,rfl⟩:=active_cta_member tid lane member same
      left
      exact ⟨activeEventId peer 32,activePoint peer 86 0 0,barrierUse,
        second_barrier_arrival profile peer,rfl,rfl,
        (barrier_b_arrival_generation profile peer).trans (barrier_b_return_generation profile lane).symm⟩
  pairedReturn:=by
    intro id point use h
    obtain ⟨rfl,lane,first | second⟩:=return_classification profile id point use h
    · rcases first with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,activeEventId lane 15,first_barrier_arrival profile lane,
        (barrier_a_arrival_generation profile lane).trans (barrier_a_return_generation profile lane).symm⟩
    · rcases second with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,activeEventId lane 32,second_barrier_arrival profile lane,
        (barrier_b_arrival_generation profile lane).trans (barrier_b_return_generation profile lane).symm⟩

#print axioms barrier_a_arrival_generation
#print axioms barrier_a_return_generation
#print axioms barrier_b_arrival_generation
#print axioms barrier_b_return_generation
#print axioms active_cta_member
#print axioms actual_barrier_protocol
end AmpereTiledMatmul.ParameterDependencyForward
