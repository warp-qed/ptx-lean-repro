import Kernels.Elementwise.NativeWitnessInventoryFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout) (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial xs alpha beta larger).threadEvents thread=
      (witnessData p initial xs alpha beta pre thread).events p thread := by
  change ((witnessExecution p profile initial xs alpha beta larger).finalState thread).events=_
  rw [← finalState_eq p profile initial xs alpha beta pre larger extension]
  exact Elementwise.witness_thread_events p profile initial xs alpha beta pre thread

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial xs alpha beta pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ domain.sites,event=
      observerEvent (geometry p).launch site (resultMemory p initial xs alpha beta site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial xs alpha beta pre larger domain).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial xs alpha beta pre larger domain).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial xs alpha beta larger).threadEvents thread at ht
    rw [witness_thread_events p profile initial xs alpha beta pre larger extension domain thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial xs alpha beta pre larger extension domain rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4),
      ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id=some
        (outputEvent p thread (bufferAccess p .y ⟨index p thread,hi⟩
          (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      byte=⟨1,4*index p thread+j.val⟩ ∧
      value=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨thread,d,x,read,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial xs alpha beta pre larger extension (witnessObserved p profile initial xs alpha beta pre larger domain)
      (witness_execution_complete p profile initial xs alpha beta pre larger extension) rf co sc id byte value h
  obtain ⟨hi,hread,hwrite⟩:=witness_any_active_accesses p initial xs alpha beta pre thread d hd ha x read write ho
  obtain ⟨hi2,hinput⟩:=witness_any_input_value p initial xs alpha beta pre thread d hd ha x read write ho
  have hcanonical : write=bufferAccess p .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y) := by
    simpa only [hinput] using hwrite
  rw [hcanonical] at hevent hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_physical p initial xs alpha beta pre larger extension .y
    ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) byte value hphysical
  exact ⟨thread,hi,j,hevent,hbyte,hvalue⟩

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,hix,jx,hex,hbx,hvx⟩:=witness_write_cases p profile initial xs alpha beta pre larger extension domain rf co sc x byte vx hx
  obtain ⟨ty,hiy,jy,hey,hby,hvy⟩:=witness_write_cases p profile initial xs alpha beta pre larger extension domain rf co sc y byte vy hy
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
  · apply witness_program_points_unique p profile initial xs alpha beta pre larger extension domain rf co sc x y
      ⟨(geometry p).threadId tx,17,0,0⟩
    · simp [ExecutionGraph.programPoint,hex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact hvx.trans hvy.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial xs alpha beta byte := by
  obtain ⟨thread,hi,j,he,hbyte,hvalue⟩:=witness_write_cases p profile initial xs alpha beta pre larger extension domain rf co sc id byte value h
  have hj:=j.isLt
  have hb : 4*index p thread+j.val<4*p.n.toNat:=by omega
  have hq : (4*index p thread+j.val)/4=index p thread:=by omega
  have hm : (4*index p thread+j.val)%4=j.val:=by omega
  rw [hvalue,hbyte]
  simp [resultMemory,hb,hq,hm]
  rfl
#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result


theorem witness_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot),
      op=parameterOperation p thread slot (parameterArguments p alpha beta slot)) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=inputOperation p thread
        (bufferAccess p .x ⟨index p thread,hi⟩ (xs ⟨index p thread,hi⟩) (pre.noWrap .x))) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=outputOperation p thread
        (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∨
    (∃ site ∈ domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory p initial xs alpha beta site.physical⟩,none⟩) := by
  cases he : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial xs alpha beta pre larger extension domain rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hm
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam)|hactive)|hexit
      · subst event;cases hm
      · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hparam
        exact Or.inl ⟨thread,slot,(Option.some.inj hm).symm⟩
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with rfl | rfl
          · exact Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩))
        · simp [witnessData,hi] at hactive
      · subst event;cases hm
    · cases hm
    · exact Or.inr (Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm⟩))

#print axioms witness_writes_unique
#print axioms witness_memory_cases
end
end Elementwise.NativeFrame
