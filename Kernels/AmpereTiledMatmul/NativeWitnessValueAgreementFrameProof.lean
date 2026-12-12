import Kernels.AmpereTiledMatmul.NativeWitnessProgramValueFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessObserverValueFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The original ValueAgreement field on the SAME actual enlarged
candidate/witness. Every real prefix read and every additional completion
Observer is covered, including global aliases of written shared bytes. -/
theorem ranked_value_agreement (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    let e:=observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)
    (rankedGraph p e).toByteGraph.ValueAgreement (rankedGraph p e).po ((rankedWitness p e).cause e) := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)
  intro read byte source value reading _ selected
  by_cases bound : read<(coreEvents p profile initial a b pre larger).length
  · exact ranked_program_read_value p profile initial a b pre larger extension domain
      (finalByte p profile initial a b pre larger) read bound byte value source reading selected
  · obtain ⟨operation,found,access,accessRead,physical⟩:=reading
    change (e.events[read]?).bind Event.memory?=some operation at found
    cases here : e.events[read]? with
    | none=>simp [here] at found
    | some event=>
      have memory : event.memory?=some operation:=by simpa only [here,Option.bind_some] using found
      have tailLookup : e.observerEvents[read-(coreEvents p profile initial a b pre larger).length]?=some event := by
        have all:=here
        change (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)).events[read]?=some event at all
        rw [observed_events_eq,List.getElem?_append_right (by omega)] at all
        exact all
      have member : event∈e.observerEvents:=List.mem_of_getElem? tailLookup
      obtain ⟨site,inside,same⟩:=List.mem_map.mp member
      subst event
      simp only [observerEvent,Event.memory?,Option.some.injEq] at memory
      subst operation
      cases accessRead
      exact ranked_observer_read_value p profile initial a b pre larger extension domain read site inside here
        byte value source physical selected

#print axioms ranked_value_agreement
end AmpereTiledMatmul.NativeWitness
