import Kernels.MoEExperts.ActiveAccessProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem unmodified_global_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (resolved : (memory p).layout ⟨.global device,offset⟩=some byte)
    (notE0 : byte.allocation≠7) (notE1 : byte.allocation≠8) : e.observe byte=initial byte := by
  obtain ⟨w,hw⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  obtain ⟨site,hs,physical⟩:=List.mem_map.mp (e.domain.covers device offset byte resolved)
  have member : observerEvent (geometry p).launch site (e.observed site.physical)∈e.events :=
    List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp member
  obtain ⟨op,access,operationMemory,read,atPhysical⟩:=e.observer_reads_site site hs
  have bytes : (w.graph e).toByteGraph.reads id byte (e.observed byte) := by
    refine ⟨op,?_,access,read,?_⟩
    · change e.events[id]?.bind Event.memory?=some op
      rw [event]
      exact operationMemory
    · change access.atPhysical (memory p).layout byte (e.observed byte)
      change access.atPhysical (memory p).layout site.physical (e.observed site.physical) at atPhysical
      simpa only [physical] using atPhysical
  have untainted:=consistent_input_untainted p profile initial routes inputs weights pre e consistent complete
    w.rf w.co w.sc (w.cause e) byte.allocation byte.offset id notE0 notE1
  have observed:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id byte (e.observed byte) bytes untainted
    (fun write written proof=>consistent_input_unwritten p profile initial routes inputs weights pre e consistent complete
      w.rf w.co w.sc byte.allocation byte.offset write notE0 notE1 written proof)
  exact (e.observe_allocated device offset byte resolved).trans observed

#print axioms unmodified_global_bytes
end MoEExperts
