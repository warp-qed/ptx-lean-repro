import Kernels.MoERouting.WitnessExecutionProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def observationSites (p : Params) : List GlobalObservationSite := p.arena.sites

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := p.arena.sites_unique

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical ∈ (observationSites p).map GlobalObservationSite.physical := by
  apply p.arena.sites_cover device offset physical
  simpa only [memory] using h

def observationDomain (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=p.arena.sites_global
  resolved:=by
    intro site hs
    obtain ⟨device,space⟩:=p.arena.sites_global site hs
    have h:=p.arena.sites_resolved pre.arenaValid site hs
    simpa only [memory,space] using h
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
