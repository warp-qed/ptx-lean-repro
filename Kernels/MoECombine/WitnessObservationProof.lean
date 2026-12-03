import Kernels.MoECombine.WitnessExecutionProof
import Kernels.MoECombine.PreSatisfiabilityProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def observationSites (p : Params) : List GlobalObservationSite:=p.arena.sites
def observationDomain (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second) :
    GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=p.arena.sites_global
  resolved:=by
    intro site member
    obtain ⟨device,space⟩:=p.arena.sites_global site member
    have resolved:=p.arena.sites_resolved pre.arenaValid site member
    simpa only [memory,space] using resolved
  unique:=p.arena.sites_unique
  covers:=by
    intro device offset physical resolved
    exact p.arena.sites_cover device offset physical resolved

noncomputable def resultMemory (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) : InitialMemory:=fun byte=>
  if byte.allocation=9 then
    if byte.offset<4*elements p then
      initialFor p (fun i j=>first i j+second i j) (fun _ _=>0) initial ⟨7,byte.offset⟩
    else initial byte
  else initial byte

theorem resultMemory_output (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    resultMemory p initial first second ⟨9,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=
      realBytes .f32 (first i j+second i j) byte := by
  have hi : i.val*p.arena.h.toNat+j.val<elements p:=matrix_cell_lt i.isLt j.isLt
  have bound : 4*(i.val*p.arena.h.toNat+j.val)+byte.val<4*elements p:=by have hb:=byte.isLt;omega
  simp only [resultMemory,bound,reduceIte]
  exact (initialFor_inputs p (fun i j=>first i j+second i j) (fun _ _=>0) initial i j byte).1

noncomputable def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second) :
    ObservedExecution (kernel p profile initial):=
  ⟨witnessExecution p profile initial first second,observationDomain p initial first second pre,
    resultMemory p initial first second⟩

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial first second).threadEvents thread=
      (witnessData p initial first second pre thread).events p thread := by
  change (runState p profile thread (witnessOracle p first second thread) 29).events=_
  rw [run_thread_data p profile thread _ (witnessData p initial first second pre thread)
    (witness_data_valid p initial first second pre thread) (witness_data_answers p initial first second pre thread)]
  exact final_events p thread _ (witness_data_valid p initial first second pre thread)

#print axioms observationDomain
#print axioms resultMemory_output
#print axioms witness_thread_events
end MoECombine
