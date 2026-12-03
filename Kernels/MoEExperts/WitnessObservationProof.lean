import Kernels.MoEExperts.WitnessExecutionProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def observationSites (p : Params) : List GlobalObservationSite:=p.arena.sites
def observationDomain (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) : GlobalObservationDomain (memory p).layout where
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
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ) : InitialMemory:=fun byte=>
  if byte.allocation=7 then
    matrixImage p.arena.n.toNat p.arena.h.toNat
      (fun i j=>MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat (routes i) 0 (inputs i) weights j)
      byte.offset (initial byte)
  else if byte.allocation=8 then
    matrixImage p.arena.n.toNat p.arena.h.toNat
      (fun i j=>MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat (routes i) 1 (inputs i) weights j)
      byte.offset (initial byte)
  else initial byte

theorem resultMemory_output (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    resultMemory p initial routes inputs weights ⟨7+expert.val,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=
      realBytes .f32 (MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat (routes i) expert (inputs i) weights j) byte:=by
  fin_cases expert <;> simp only [resultMemory,Nat.reduceAdd,Nat.reduceEqDiff,reduceIte]
  all_goals exact matrix_image_cell p.arena.n.toNat p.arena.h.toNat _ i j byte _

theorem resultMemory_unchanged (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (byte : PhysicalByte) (notE0 : byte.allocation≠7) (notE1 : byte.allocation≠8) :
    resultMemory p initial routes inputs weights byte=initial byte:=by
  simp [resultMemory,notE0,notE1]

noncomputable def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) : ObservedExecution (kernel p profile initial):=
  ⟨witnessExecution p profile initial routes inputs weights pre,observationDomain p initial routes inputs weights pre,
    resultMemory p initial routes inputs weights⟩

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial routes inputs weights pre).threadEvents thread=
      (witnessData p initial routes inputs weights pre thread).events p thread:=by
  change (runState p profile thread (witnessOracle p routes inputs weights pre.expertGrids thread)
    (47+9*p.arena.d.toNat)).events=_
  rw [run_thread_data p profile thread _ (witnessData p initial routes inputs weights pre thread)
    (witness_data_valid p initial routes inputs weights pre thread)
    (witness_data_answers p initial routes inputs weights pre thread)]
  exact final_events p thread _ _ (witness_data_valid p initial routes inputs weights pre thread)

theorem witness_data_value (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    (witnessData p initial routes inputs weights pre thread).outputValue=
      expectedOutput p routes inputs weights thread pre.expertGrids hr hc:=by
  by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids
  · simp only [witnessData,hr,hc,ite_eq_left selected,reduceDIte,reduceIte,ThreadData.outputValue]
    rw [witness_history_product,partial_dot_final]
    simp only [expectedOutput,MoEPipeline.expertValue,ite_eq_left selected.symm]
  · simp [witnessData,hr,hc,selected,ThreadData.outputValue,expectedOutput,MoEPipeline.expertValue,Ne.symm selected]

theorem witness_data_clock (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    (witnessData p initial routes inputs weights pre thread).outputClock=
      canonicalOutputClock p routes thread pre.expertGrids hr:=by
  by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids
  · simp only [witnessData,hr,hc,ite_eq_left selected,reduceDIte,reduceIte,ThreadData.outputClock]
    rw [witness_history_length]
    simp [canonicalOutputClock,selected]
  · simp [witnessData,hr,hc,selected,ThreadData.outputClock,canonicalOutputClock]

#print axioms observationDomain
#print axioms resultMemory_output
#print axioms resultMemory_unchanged
#print axioms witness_thread_events
#print axioms witness_data_value
#print axioms witness_data_clock
end MoEExperts
