import Kernels.MoECombine.NativeOutputWriteFrameProof
namespace MoECombine.NativeFrame
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) :
    ∃ site∈e.domain.sites,site.physical=⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
        (e.observed ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩) := by
  have hi : row p thread*p.arena.h.toNat+col p thread<elements p:=matrix_cell_lt hr hc
  have layout:=extended_pre_buffer_layout p initial first second pre larger extension 2
    (4*(row p thread*p.arena.h.toNat+col p thread)+j.val) (by have hj:=j.isLt;omega)
  obtain ⟨site,member,physical⟩:=List.mem_map.mp (e.domain.covers p.launch.device
    (BitVec.ofNat 64 ((bufferPointer p 2).toNat+(4*(row p thread*p.arena.h.toNat+col p thread)+j.val)))
    ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ layout)
  have obsMember : observerEvent (geometry p).launch site (e.observed site.physical)∈e.observerEvents:=
    List.mem_map.mpr ⟨site,member,rfl⟩
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (List.mem_append_right _ obsMember : _∈e.events)
  change e.events[id]?=some (observerEvent (geometry p).launch site (e.observed site.physical)) at event
  refine ⟨site,member,physical,id,event,?_⟩
  obtain ⟨op,access,memory,read,reads⟩:=e.observer_reads_site site member
  refine ⟨op,?_,access,read,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [event];exact memory
  · change access.atPhysical larger.layout
      ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
      (e.observed ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at reads
    simpa only [physical] using reads

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) :
    e.observe ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩=
      realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j := by
  obtain ⟨w,constraints⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial first second pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=constraints.enabled_memory_laws noMixed
  let byte : PhysicalByte:=⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
  let value:=realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
    second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j
  obtain ⟨write,writeEvent,writes⟩:=consistent_output_event p profile initial first second pre larger extension e consistent complete
    w.rf w.co w.sc thread hr hc
  have written : (w.graph e).toByteGraph.writes write byte value:=writes j
  have unique:=consistent_output_unique p profile initial first second pre larger extension e consistent complete
    w constraints thread hr hc j write writeEvent
  obtain ⟨site,member,physical,read,readEvent,reads⟩:=output_observer_read p profile initial first second pre larger extension e
    w.rf w.co w.sc thread hr hc j
  have raceFree:=observer_operation_no_race p profile initial first second pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers read site member readEvent
  have untainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte:=by
    rintro (⟨other,written,_,race,_⟩ | ⟨other,last,written,lastValue,ho,hl,race,_⟩)
    · exact (raceFree other).1 race
    · have same : other=last:=(unique other written ho).1.trans (unique last lastValue hl).1.symm
      obtain ⟨_,conflict,_,_,_⟩:=race
      exact conflict.1 same
  have visible : (w.cause e) byte write read:=by
    have physicalWrite : (w.graph e).toByteGraph.writes write site.physical value:=by
      simpa only [physical] using written
    have cause:=write_cause_to_observer p profile initial first second pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site member readEvent value physicalWrite
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ write read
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
  have hi : row p thread*p.arena.h.toNat+col p thread<elements p:=matrix_cell_lt hr hc
  have layout:=extended_pre_buffer_layout p initial first second pre larger extension 2
    (4*(row p thread*p.arena.h.toNat+col p thread)+j.val) (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 ((bufferPointer p 2).toNat+(4*(row p thread*p.arena.h.toNat+col p thread)+j.val)))
    byte layout).trans observed

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete) :
    Post p first second e.observe := by
  intro i j byte
  let thread:=outputThread p initial first second pre i j
  have rowEq : row p thread=i.val:=output_thread_row p initial first second pre i j
  have colEq : col p thread=j.val:=output_thread_col p initial first second pre i j
  have hr : row p thread<p.arena.n.toNat:=by rw [rowEq];exact i.isLt
  have hc : col p thread<p.arena.h.toNat:=by rw [colEq];exact j.isLt
  have result:=consistent_output_bytes p profile initial first second pre larger extension e consistent complete thread hr hc byte
  have ri : (⟨row p thread,hr⟩ : Fin p.arena.n.toNat)=i:=Fin.ext rowEq
  have cj : (⟨col p thread,hc⟩ : Fin p.arena.h.toNat)=j:=Fin.ext colEq
  rw [ri,cj] at result
  simpa only [rowEq,colEq] using result

#print axioms output_observer_read
#print axioms consistent_output_bytes
#print axioms universal_correctness
end MoECombine.NativeFrame
