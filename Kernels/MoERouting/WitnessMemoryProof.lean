import Kernels.MoERouting.WitnessStructureProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4),
      ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id=some
        (outputEvent p thread (bufferAccess p .route ⟨index p thread,hi⟩
          (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))) ∧
      byte=⟨2,4*index p thread+j.val⟩ ∧
      value=integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  cases he : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have memory : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial score0 score1 pre rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases memory
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((start | parameter) | active) | exited
      · subst event;cases memory
      · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp parameter
        cases memory;cases hw
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at active
          rcases active with rfl | rfl | rfl
          · cases memory;cases hw
          · cases memory;cases hw
          · cases memory
            have same : access=bufferAccess p .route ⟨index p thread,hi⟩
                (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route) :=
              (Option.some.inj hw).symm
            subst access
            obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial score0 score1 pre .route
              ⟨index p thread,hi⟩ (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) byte value hphysical
            exact ⟨thread,hi,j,rfl,hbyte,hvalue⟩
        · simp [witnessData,hi] at active
      · subst event;cases memory
    · cases memory
    · cases memory;cases hw

theorem witness_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot),
      op=parameterOperation p thread slot (parameterArguments p slot)) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=inputOperation p thread
        (bufferAccess p .score0 ⟨index p thread,hi⟩ (realBytes .f32 (score0 ⟨index p thread,hi⟩)) (pre.noWrap .score0))) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=inputOperation p thread
        (bufferAccess p .score1 ⟨index p thread,hi⟩ (realBytes .f32 (score1 ⟨index p thread,hi⟩)) (pre.noWrap .score1))) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=outputOperation p thread
        (bufferAccess p .route ⟨index p thread,hi⟩
          (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))) ∨
    (∃ site ∈ observationSites p,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory p initial score0 score1 site.physical⟩,none⟩) := by
  cases he : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial score0 score1 pre rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hm
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam)|hactive)|hexit
      · subst event;cases hm
      · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hparam
        exact Or.inl ⟨thread,slot,(Option.some.inj hm).symm⟩
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩)))
        · simp [witnessData,hi] at hactive
      · subst event;cases hm
    · cases hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm⟩)))

theorem witness_parameter_payload (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (slot : ParameterSlot) (i : Fin (parameterArguments p slot).encoded.size) :
    (parameterArguments p slot).encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  fin_cases slot
  · simpa [slotOffset,parameterArguments] using (pre_parameter_score0 p initial score0 score1 pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_score1 p initial score0 score1 pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_route p initial score0 score1 pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_n p initial score0 score1 pre i).symm

theorem witness_parameter_read_initial (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess p slot (parameterArguments p slot).encoded
      (parameterArguments p slot).size).atPhysical (memory p).layout byte value) :
    byte.allocation=3 ∧ value=initial byte := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hres:=parameter_byte_resolves p slot (parameterArguments p slot).encoded
    (parameterArguments p slot).size i
  have hb:=Option.some.inj (hl.symm.trans hres)
  constructor
  · exact congrArg PhysicalByte.allocation hb
  · rw [hb]
    exact hv.symm.trans (witness_parameter_payload p initial score0 score1 pre slot i)
theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,hix,jx,hex,hbx,hvx⟩:=witness_write_cases p profile initial score0 score1 pre rf co sc x byte vx hx
  obtain ⟨ty,hiy,jy,hey,hby,hvy⟩:=witness_write_cases p profile initial score0 score1 pre rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbx.symm.trans hby)
  have ht : tx=ty := by
    apply index_injective p
    have hjx:=jx.isLt
    have hjy:=jy.isLt
    change 4*index p tx+jx.val=4*index p ty+jy.val at hoff
    omega
  subst ty
  have hj : jx=jy := Fin.ext (by
    change 4*index p tx+jx.val=4*index p tx+jy.val at hoff;omega)
  subst jy
  constructor
  · apply witness_program_points_unique p profile initial score0 score1 pre rf co sc x y
      ⟨(geometry p).threadId tx,19,0,0⟩
    · simp [ExecutionGraph.programPoint,hex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact hvx.trans hvy.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial score0 score1 byte := by
  obtain ⟨thread,hi,j,he,hbyte,hvalue⟩:=witness_write_cases p profile initial score0 score1 pre rf co sc id byte value h
  have hj:=j.isLt
  have hb : 4*index p thread+j.val<4*p.n.toNat:=by omega
  have hq : (4*index p thread+j.val)/4=index p thread:=by omega
  have hm : (4*index p thread+j.val)%4=j.val:=by omega
  rw [hvalue,hbyte]
  simp [resultMemory,hb,hq,hm]
#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result


theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id=some
      (outputEvent p thread (bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes
        id ⟨2,4*index p thread+j.val⟩ (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j) := by
  let access:=bufferAccess p .route ⟨index p thread,hi⟩
    (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route)
  have ht : outputEvent p thread access ∈ (witnessExecution p profile initial score0 score1).threadEvents thread := by
    rw [witness_thread_events p profile initial score0 score1 pre thread]
    simp [ThreadData.events,witnessData,hi,access]
  have he:=raw_event_in_observed p profile initial (witnessObserved p profile initial score0 score1 pre) _
    (((witnessExecution p profile initial score0 score1).event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial score0 score1 pre .route ⟨index p thread,hi⟩
      (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) j⟩
  change (witnessObserved p profile initial score0 score1 pre).events[id]?.bind Event.memory?=_
  rw [hid];rfl
#print axioms witness_store_event


theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (i : Fin p.n.toNat) (j : Fin 4) :
    ∃ id,((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes
      id ⟨2,4*i.val+j.val⟩ (integerBytes 4 (routeWord (score0 i) (score1 i)) j) := by
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val:=output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  obtain ⟨id,he,hbytes⟩:=witness_store_event p profile initial score0 score1 pre rf co sc thread hi
  have hw:=hbytes j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hw
  exact ⟨id,by simpa only [hindex] using hw⟩


#print axioms witness_memory_cases
#print axioms witness_parameter_read_initial
#print axioms witness_output_byte_written
end MoERouting
