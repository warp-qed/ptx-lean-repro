import Kernels.ScalarMatmul.NativeOutputInventoryFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨2,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩
        (e.observed ⟨2,4*(outputCell p thread hr hc).val+j.val⟩) := by
  have hcell : (outputCell p thread hr hc).val<p.elements .c := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  have extendedLayout := extension.layout _ _ hlayout
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.c.toNat+(4*(outputCell p thread hr hc).val+j.val))) ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ extendedLayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hreadSlot,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hreadSlot,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid];exact hm
  · change access.atPhysical larger.layout ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ (e.observed ⟨2,4*(outputCell p thread hr hc).val+j.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin 4) :
    e.observe ⟨2,4*(outputCell p thread hr hc).val+j.val⟩=
      realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨2,4*(outputCell p thread hr hc).val+j.val⟩
  let value:=realBytes .f32 (outputProduct p a b thread hr hc) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial a b pre larger extension e consistent complete w.rf w.co w.sc thread hr hc
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial a b pre larger extension e consistent complete
    w hw thread hr hc j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial a b pre larger extension e w.rf w.co w.sc thread hr hc j
  have hfree:=observer_operation_no_race p profile initial a b pre larger extension e complete w.rf w.co w.sc
    w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq : other=last :=
        (hunique other written ho).1.trans (hunique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) byte write read := by
    have hws : (w.graph e).toByteGraph.writes write site.physical value := by
      simpa only [hphysical] using hwrite
    have hv:=write_cause_to_observer p profile initial a b pre larger extension e complete w.rf w.co w.sc
      w.barriers w.mbarriers read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write) := by
    intro source hsource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 byte write value hwrite)
    | event other=>
      obtain ⟨written,hwritten⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (hunique other written hwritten).1)
  have hv:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value
    hread huntainted hwrite (fun written h=>(hunique write written h).2) hvis hlatest
  have hcell : (outputCell p thread hr hc).val<p.elements .c := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.c.toNat+(4*(outputCell p thread hr hc).val+j.val))) byte (extension.layout _ _ hlayout)).trans hv


#print axioms output_observer_read
#print axioms consistent_output_bytes


end
end ScalarMatmul.NativeFrame
