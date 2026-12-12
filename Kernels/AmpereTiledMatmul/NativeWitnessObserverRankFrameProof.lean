import Kernels.AmpereTiledMatmul.NativeWitnessObserverSourceFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)

include extension in
/-- Actual program IDs agree with the positively constructed original
execution, independently of both observation domains and their payloads. -/
theorem original_core_event_lookup (id : Nat)
    (bound : id<(coreEvents p profile initial a b pre larger).length) :
    (Witness.observed p profile initial a b pre).events[id]?=(coreEvents p profile initial a b pre larger)[id]? := by
  change (([⟨.boundary p.launch,.boundary .kernelStart⟩]++
    (Witness.execution p profile initial a b pre).events++[⟨.boundary p.launch,.boundary .kernelEnd⟩])++
      (Witness.observed p profile initial a b pre).observerEvents)[id]?=_
  rw [←program_events_eq p profile initial a b pre larger extension]
  exact List.getElem?_append_left bound

include extension in
/-- Every REAL write precedes every completion Observer in the constructive
key order. This is derived from the actual copy/store source positions; no
key-order premise is added to Pre or to the public consistency predicate. -/
theorem write_key_before_observer (byte : PhysicalByte) (write read : Nat)
    (member : write∈writtenIds p profile initial a b pre larger byte)
    (site : GlobalObservationSite)
    (reader : (witnessBaseGraph (observed p profile initial a b pre larger domain bytes)).event? read=
      some (observerEvent p.launch site (bytes site.physical))) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) write<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) read := by
  let e:=observed p profile initial a b pre larger domain bytes
  obtain ⟨bound,value,operation,found,access,writing,physical⟩:=
    (written_ids_spec p profile initial a b pre larger byte write).mp member
  change ((coreEvents p profile initial a b pre larger)[write]?).bind Event.memory?=some operation at found
  have originalMemory : ((Witness.observed p profile initial a b pre).toGraph
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)).memory? write=some operation := by
    change ((Witness.observed p profile initial a b pre).events[write]?).bind Event.memory?=some operation
    rw [original_core_event_lookup p profile initial a b pre larger extension write bound]
    exact found
  obtain ⟨thread,active,event,oldHere,classified⟩:=graph_positive_write p profile initial a b pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write operation access originalMemory writing
  have coreHere : (coreEvents p profile initial a b pre larger)[write]?=some event:=by
    rw [←original_core_event_lookup p profile initial a b pre larger extension write bound]
    exact oldHere
  have actualHere : e.events[write]?=some event:=
    (core_event_lookup p profile initial a b pre larger domain bytes write bound).trans coreHere
  have rankBound : witnessEventRank p event<16*(99+15*(p.k.toNat/16)):=by
    rcases classified with ⟨slice,isB,copy⟩ | ⟨i,same,_⟩
    · have before:=slice.isLt
      simp only [witnessEventRank,copy.1]
      cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · rw [same]
      change 16*(92+15*(p.k.toNat/16)+i.val+1)<16*(99+15*(p.k.toNat/16))
      have before:=i.isLt
      omega
  have fullBound : write<e.events.length:=by
    have size : (coreEvents p profile initial a b pre larger).length≤e.events.length:=
      core_length_le_observed p profile initial a b pre larger domain bytes
    omega
  have readerKey:=witness_key_observer p e (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)
    read (observerEvent p.launch site (bytes site.physical)) p.launch site.address reader rfl
  change witnessEventKey p e write<witnessEventKey p e read
  rw [readerKey]
  unfold witnessEventKey
  rw [actualHere]
  exact key_block_strict e.events.length write read _ _ fullBound rankBound

end

/-- The previously conditional Observer source/value bridge now has its
ordering premise discharged for every actual Observer, including shared
physical aliases introduced by compatible global allocation views. -/
theorem actual_ranked_observer_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (read : Nat) (site : GlobalObservationSite)
    (reader : (witnessBaseGraph (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).event? read=
      some (observerEvent p.launch site (finalByte p profile initial a b pre larger site.physical)))
    (byte : PhysicalByte) (source : WriteSource)
    (selected : (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).toByteGraph.sourceValue
      byte source (finalByte p profile initial a b pre larger byte) := by
  apply ranked_observer_source_value p profile initial a b pre larger domain byte read source _ selected
  intro write member
  exact write_key_before_observer p profile initial a b pre larger extension domain
    (finalByte p profile initial a b pre larger) byte write read member site reader

#print axioms original_core_event_lookup
#print axioms write_key_before_observer
#print axioms actual_ranked_observer_source_value
end AmpereTiledMatmul.NativeWitness
