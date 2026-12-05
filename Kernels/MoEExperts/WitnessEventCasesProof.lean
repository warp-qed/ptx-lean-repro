import Kernels.MoEExperts.WitnessStructureProof
import Kernels.MoEExperts.WitnessReadInitialProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

inductive WitnessEventCase (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p)) :
    Event SymbolicByte → Prop where
  | start : WitnessEventCase p initial routes inputs weights pre thread
      ⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩
  | parameter (slot : ParameterSlot) : WitnessEventCase p initial routes inputs weights pre thread
      (parameterEvent p thread slot (parameterArguments p slot).encoded (parameterArguments p slot).size)
  | route (hr : row p thread<p.arena.n.toNat) : WitnessEventCase p initial routes inputs weights pre thread
      (routeEvent p thread 28 (witnessRoute p initial routes inputs weights pre thread hr))
  | x (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat) :
      WitnessEventCase p initial routes inputs weights pre thread
        (inputEvent p thread (39+9*k.val+2) (witnessIteration p initial routes inputs weights pre thread hr hc k).readA)
  | weight (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat) :
      WitnessEventCase p initial routes inputs weights pre thread
        (inputEvent p thread (39+9*k.val+3) (witnessIteration p initial routes inputs weights pre thread hr hc k).readB)
  | output (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
      WitnessEventCase p initial routes inputs weights pre thread
        (outputEvent p thread (canonicalOutputClock p routes thread pre.expertGrids hr)
          (outputAccess p initial routes inputs weights pre thread hr hc))
  | exited (clock : Nat) : WitnessEventCase p initial routes inputs weights pre thread (exitEvent p thread clock)

theorem witness_data_event_cases (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte)
    (member : event∈(witnessData p initial routes inputs weights pre thread).events p thread) :
    WitnessEventCase p initial routes inputs weights pre thread event:=by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl|hparameter)|hbody)|rfl
  · exact .start
  · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hparameter
    exact .parameter slot
  · by_cases hr : row p thread<p.arena.n.toNat
    · by_cases hc : col p thread<p.arena.h.toNat
      · by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids
        · simp only [witnessData,hr,hc,ite_eq_left selected,reduceDIte,reduceIte,
            List.mem_append,List.mem_singleton] at hbody
          rcases hbody with (rfl|hhistory)|rfl
          · exact .route hr
          · obtain ⟨k,bound,kinds⟩:=witness_history_event_cases p initial routes inputs weights pre thread hr hc
              p.arena.d.toNat (by omega) event hhistory
            rcases kinds with rfl|rfl
            · exact .x hr hc k
            · exact .weight hr hc k
          · have payload : historyAccumulator
                (witnessHistory p initial routes inputs weights pre thread hr hc p.arena.d.toNat (by omega))=
                expectedOutput p routes inputs weights thread pre.expertGrids hr hc:=by
              rw [witness_history_product,partial_dot_final]
              simp only [expectedOutput,MoEPipeline.expertValue,ite_eq_left selected.symm]
            have output:=@WitnessEventCase.output p initial routes inputs weights pre thread hr hc
            simpa only [canonicalOutputClock,ite_eq_left selected,outputAccess,witnessWrite,witness_history_length,payload] using output
        · simp only [witnessData,hr,hc,ite_eq_right selected,reduceDIte,reduceIte,
            List.mem_cons,List.not_mem_nil,or_false] at hbody
          rcases hbody with rfl|rfl
          · exact .route hr
          · have output:=@WitnessEventCase.output p initial routes inputs weights pre thread hr hc
            simpa only [canonicalOutputClock,ite_eq_right selected,outputAccess,witnessWrite,expectedOutput,
              MoEPipeline.expertValue,ite_eq_right (Ne.symm selected)] using output
      · simp [witnessData,hr,hc] at hbody
    · simp [witnessData,hr] at hbody
  · exact .exited _

#print axioms witness_data_event_cases
end MoEExperts
