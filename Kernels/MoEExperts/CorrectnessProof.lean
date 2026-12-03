import Kernels.MoEExperts.OutputUniqueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem output_byte_layout (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64
      ((bufferPointer p (outputBuffer p thread pre.expertGrids)).toNat+
        (4*(row p thread*p.arena.h.toNat+col p thread)+j.val))⟩=
      some (outputByte p thread pre.expertGrids j):=by
  have hi:=(outputCell p thread pre.expertGrids hr hc).isLt
  change row p thread*p.arena.h.toNat+col p thread<elements p (outputBuffer p thread pre.expertGrids) at hi
  have layout:=pre_buffer_layout p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids)
    (4*(row p thread*p.arena.h.toNat+col p thread)+j.val) (by have hj:=j.isLt;omega)
  simpa only [output_buffer_allocation,outputByte] using layout

theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) :
    ∃ site∈e.domain.sites,site.physical=outputByte p thread pre.expertGrids j ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id (outputByte p thread pre.expertGrids j)
        (e.observed (outputByte p thread pre.expertGrids j)):=by
  have layout:=output_byte_layout p initial routes inputs weights pre thread hr hc j
  obtain ⟨site,member,physical⟩:=List.mem_map.mp (e.domain.covers p.launch.device
    (BitVec.ofNat 64 ((bufferPointer p (outputBuffer p thread pre.expertGrids)).toNat+
      (4*(row p thread*p.arena.h.toNat+col p thread)+j.val))) (outputByte p thread pre.expertGrids j) layout)
  have obsMember : observerEvent (geometry p).launch site (e.observed site.physical)∈e.observerEvents:=
    List.mem_map.mpr ⟨site,member,rfl⟩
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (List.mem_append_right _ obsMember : _∈e.events)
  change e.events[id]?=some (observerEvent (geometry p).launch site (e.observed site.physical)) at event
  refine ⟨site,member,physical,id,event,?_⟩
  obtain ⟨op,access,memory,read,reads⟩:=e.observer_reads_site site member
  refine ⟨op,?_,access,read,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [event];exact memory
  · change access.atPhysical (MoEExperts.memory p).layout (outputByte p thread pre.expertGrids j)
      (e.observed (outputByte p thread pre.expertGrids j))
    change access.atPhysical (MoEExperts.memory p).layout site.physical (e.observed site.physical) at reads
    simpa only [physical] using reads

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) :
    e.observe (outputByte p thread pre.expertGrids j)=
      realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j:=by
  obtain ⟨w,constraints⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=constraints.enabled_memory_laws noMixed
  let byte:=outputByte p thread pre.expertGrids j
  let value:=realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j
  obtain ⟨write,writeEvent,writes⟩:=consistent_output_event p profile initial routes inputs weights pre e consistent complete
    w.rf w.co w.sc thread hr hc
  have written : (w.graph e).toByteGraph.writes write byte value:=writes j
  have unique:=consistent_output_unique p profile initial routes inputs weights pre e consistent complete
    w constraints thread hr hc j write writeEvent
  obtain ⟨site,member,physical,read,readEvent,reads⟩:=output_observer_read p profile initial routes inputs weights pre e
    w.rf w.co w.sc thread hr hc j
  have raceFree:=ScalarMemoryRegime.observer_operation_no_race (kernel p profile initial)
    (graphContext p profile initial) e complete w.rf w.co w.sc w.barriers w.mbarriers read site member readEvent
  have untainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte:=by
    rintro (⟨other,written,_,race,_⟩|⟨other,last,written,lastValue,ho,hl,race,_⟩)
    · exact (raceFree other).1 race
    · have same : other=last:=(unique other written ho).1.trans (unique last lastValue hl).1.symm
      obtain ⟨_,conflict,_,_,_⟩:=race
      exact conflict.1 same
  have visible : (w.cause e) byte write read:=by
    have physicalWrite : (w.graph e).toByteGraph.writes write site.physical value:=by
      simpa only [physical] using written
    have cause:=ScalarMemoryRegime.write_cause_to_observer (kernel p profile initial)
      (graphContext p profile initial) e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site member readEvent value physicalWrite
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      (outputByte p thread pre.expertGrids j) write read
    simpa only [physical] using cause
  have latest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write):=by
    intro source existsSource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 byte write value written)
    | event other=>
      obtain ⟨otherValue,otherWritten⟩:=existsSource
      exact Or.inl (congrArg WriteSource.event (unique other otherValue otherWritten).1)
  have observed:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value
    reads untainted written (fun v h=>(unique write v h).2) visible latest
  have layout:=output_byte_layout p initial routes inputs weights pre thread hr hc j
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 ((bufferPointer p (outputBuffer p thread pre.expertGrids)).toNat+
      (4*(row p thread*p.arena.h.toNat+col p thread)+j.val))) byte layout).trans observed

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete) :
    Post p routes inputs weights e.observe:=by
  intro expert i j byte
  let thread:=outputThread p initial routes inputs weights pre expert i j
  have rowEq : row p thread=i.val:=output_thread_row p initial routes inputs weights pre expert i j
  have colEq : col p thread=j.val:=output_thread_col p initial routes inputs weights pre expert i j
  have expertEq : expertIndex p thread pre.expertGrids=expert:=output_thread_expert p initial routes inputs weights pre expert i j
  have hr : row p thread<p.arena.n.toNat:=by rw [rowEq];exact i.isLt
  have hc : col p thread<p.arena.h.toNat:=by rw [colEq];exact j.isLt
  have result:=consistent_output_bytes p profile initial routes inputs weights pre e consistent complete thread hr hc byte
  have ri : (⟨row p thread,hr⟩ : Fin p.arena.n.toNat)=i:=Fin.ext rowEq
  have cj : (⟨col p thread,hc⟩ : Fin p.arena.h.toNat)=j:=Fin.ext colEq
  dsimp only [outputByte,expectedOutput] at result
  rw [ri,cj,expertEq] at result
  simpa only [rowEq,colEq] using result

#print axioms output_byte_layout
#print axioms output_observer_read
#print axioms consistent_output_bytes
#print axioms universal_correctness
end MoEExperts
