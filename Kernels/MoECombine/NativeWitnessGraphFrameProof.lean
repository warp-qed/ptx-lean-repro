import Kernels.MoECombine.NativeWitnessInventoryFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial score0 score1 larger).threadEvents thread=
      (witnessData p initial score0 score1 pre thread).events p thread := by
  change ((witnessExecution p profile initial score0 score1 larger).finalState thread).events=_
  rw [← finalState_eq p profile initial score0 score1 pre larger extension]
  exact MoECombine.witness_thread_events p profile initial score0 score1 pre thread

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial score0 score1 pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ domain.sites,event=
      observerEvent (geometry p).launch site (resultMemory p initial score0 score1 site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial score0 score1 pre larger domain).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial score0 score1 pre larger domain).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial score0 score1 larger).threadEvents thread at ht
    rw [witness_thread_events p profile initial score0 score1 pre larger extension domain thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial score0 score1 pre larger extension domain rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic

theorem witness_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot),
      op=parameterOperation p thread slot (parameterArguments p slot)) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat)
      (hc : col p thread<p.arena.h.toNat) (buffer : Buffer),
      op=canonicalOperation p thread buffer (canonicalAccess p initial first second pre thread hr hc buffer) ∧
      ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id=
        some (canonicalEvent p thread buffer (canonicalAccess p initial first second pre thread hr hc buffer))) ∨
    (∃ site∈domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory p initial first second site.physical⟩,none⟩ ∧
      ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial first second site.physical))) := by
  cases eventEq : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,eventEq] at h
  | some event=>
    have hm : event.memory?=some op:=by simpa [ExecutionGraph.memory?,eventEq] using h
    rcases witness_event_partition p profile initial first second pre larger extension domain rf co sc id event eventEq with
      rfl | ⟨thread,member⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hm
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at member
      rcases member with ((start | parameter) | active) | exited
      · subst event;cases hm
      · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp parameter
        exact Or.inl ⟨thread,slot,(Option.some.inj hm).symm⟩
      · by_cases hr : row p thread<p.arena.n.toNat
        · by_cases hc : col p thread<p.arena.h.toNat
          · simp only [witnessData,hr,hc,reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at active
            rcases active with rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨thread,hr,hc,0,(Option.some.inj hm).symm,rfl⟩)
            · exact Or.inr (Or.inl ⟨thread,hr,hc,1,(Option.some.inj hm).symm,rfl⟩)
            · exact Or.inr (Or.inl ⟨thread,hr,hc,2,(Option.some.inj hm).symm,rfl⟩)
          · simp [witnessData,hr,hc] at active
        · simp [witnessData,hr] at active
      · subst event;cases hm
    · cases hm
    · exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat)
      (hc : col p thread<p.arena.h.toNat) (j : Fin 4),
      ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id=
        some (outputEvent p thread (canonicalAccess p initial first second pre thread hr hc 2)) ∧
      byte=⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ ∧
      value=realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j := by
  obtain ⟨op,hm,access,hw,physical⟩:=written
  rcases witness_memory_cases p profile initial first second pre larger extension domain rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,hr,hc,buffer,rfl,event⟩ | ⟨site,hs,rfl,event⟩
  · cases hw
  · fin_cases buffer
    · cases hw
    · cases hw
    · have equal : access=canonicalAccess p initial first second pre thread hr hc 2:=
        (Option.some.inj hw).symm
      subst access
      obtain ⟨j,byteEq,valueEq⟩:=buffer_physical p initial first second pre larger extension 2
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) byte value physical
      exact ⟨thread,hr,hc,j,event,byteEq,valueEq⟩
  · cases hw

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,rx,cx,jx,ex,bx,vex⟩:=witness_write_cases p profile initial first second pre larger extension domain rf co sc x byte vx hx
  obtain ⟨ty,ry,cy,jy,ey,byEq,vey⟩:=witness_write_cases p profile initial first second pre larger extension domain rf co sc y byte vy hy
  have offset:=congrArg PhysicalByte.offset (bx.symm.trans byEq)
  have same : tx=ty:=by
    apply cell_unique p pre.gridZ pre.blockZ tx ty cx cy
    have hjx:=jx.isLt
    have hjy:=jy.isLt
    change 4*(row p tx*p.arena.h.toNat+col p tx)+jx.val=
      4*(row p ty*p.arena.h.toNat+col p ty)+jy.val at offset
    omega
  subst ty
  have bytes : jx=jy:=by
    apply Fin.ext
    change 4*(row p tx*p.arena.h.toNat+col p tx)+jx.val=
      4*(row p tx*p.arena.h.toNat+col p tx)+jy.val at offset
    omega
  subst jy
  constructor
  · apply witness_program_points_unique p profile initial first second pre larger extension domain rf co sc x y
      ⟨(geometry p).threadId tx,28,0,0⟩
    · simp [ExecutionGraph.programPoint,ex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,ey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact vex.trans vey.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial first second byte := by
  obtain ⟨thread,hr,hc,j,event,byteEq,valueEq⟩:=witness_write_cases p profile initial first second pre larger extension domain rf co sc id byte value h
  rw [valueEq,byteEq]
  exact (resultMemory_output p initial first second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j).symm


#print axioms witness_memory_cases
#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result
end
end MoECombine.NativeFrame
