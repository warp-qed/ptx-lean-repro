import Kernels.MoERouting.WitnessExecutionProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def observationSite (p : Params) (pair : Buffer × Fin (4*p.n.toNat)) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨allocation pair.1,pair.2.val⟩⟩
def observationPairs (p : Params) : List (Buffer × Fin (4*p.n.toNat)) :=
  ([.score0,.score1,.route] : List Buffer).product (List.finRange (4*p.n.toNat))
def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (4*p.n.toNat)) :
    (buffer,i) ∈ observationPairs p := by cases buffer <;> simp [observationPairs]
theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : Buffer × Fin (4*p.n.toNat)=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hi : xi=yi:=Fin.ext ho
  subst yi
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,allocation]
  subst yb;rfl
theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  have hb : ([Buffer.score0,.score1,.route] : List Buffer).Nodup:=by decide
  have hp:=hb.product (List.nodup_finRange (4*p.n.toNat))
  simp only [observationSites,List.map_map]
  exact hp.map (observation_physical_injective p)

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical ∈ (observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      have hi : offset.toNat-p.score0.toNat<4*p.n.toNat:=by omega
      let i : Fin (4*p.n.toNat):=⟨offset.toNat-p.score0.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p (.score0,i),
        List.mem_map.mpr ⟨(.score0,i),observation_pair_mem p .score0 i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        have hi : offset.toNat-p.score1.toNat<4*p.n.toNat:=by omega
        let i : Fin (4*p.n.toNat):=⟨offset.toNat-p.score1.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p (.score1,i),
          List.mem_map.mpr ⟨(.score1,i),observation_pair_mem p .score1 i,rfl⟩,rfl⟩
      · split at h
        · rename_i hmem
          have hi : offset.toNat-p.route.toNat<4*p.n.toNat:=by omega
          let i : Fin (4*p.n.toNat):=⟨offset.toNat-p.route.toNat,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p (.route,i),
            List.mem_map.mpr ⟨(.route,i),observation_pair_mem p .route i,rfl⟩,rfl⟩
        · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) : GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial score0 score1 pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover p

noncomputable def resultMemory (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ) : InitialMemory := fun byte=>
  if byte.allocation=2 then
    if hi : byte.offset<4*p.n.toNat then
      integerBytes 4 (routeWord (score0 ⟨byte.offset/4,by omega⟩) (score1 ⟨byte.offset/4,by omega⟩))
        ⟨byte.offset%4,by change byte.offset%4<4;omega⟩
    else initial byte
  else initial byte

noncomputable def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    ObservedExecution (kernel p profile initial) :=
  ⟨witnessExecution p profile initial score0 score1,observationDomain p initial score0 score1 pre,
    resultMemory p initial score0 score1⟩

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial score0 score1).threadEvents thread=
      (witnessData p initial score0 score1 pre thread).events p thread := by
  change (runState p profile thread (witnessOracle p score0 score1 thread) 20).events=_
  rw [run_thread_data p profile thread _ (witnessData p initial score0 score1 pre thread)
    (witness_data_valid p initial score0 score1 pre thread)
    (witness_data_answers p initial score0 score1 pre thread)]
  exact final_events p thread _ (witness_data_valid p initial score0 score1 pre thread)
#print axioms observation_sites_unique
#print axioms observation_sites_cover
#print axioms witness_thread_events


end MoERouting
