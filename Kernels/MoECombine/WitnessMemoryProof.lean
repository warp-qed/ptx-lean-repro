import Kernels.MoECombine.WitnessStructureProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def matrixValue (p : Params) (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (buffer : Buffer) : ℝ :=
  match buffer.val with | 0=>first i j | 1=>second i j | _=>first i j+second i j
noncomputable def canonicalAccess (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (buffer : Buffer) : MemoryAccess SymbolicByte :=
  bufferAccess p buffer ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
    (realBytes .f32 (matrixValue p first second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ buffer))
    (buffer_no_wrap p initial first second pre buffer)
def canonicalOperation (p : Params) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (access : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte :=
  if buffer.val<2 then inputOperation p thread access else outputOperation p thread access
def canonicalEvent (p : Params) (thread : ThreadCoord (geometry p)) (buffer : Buffer)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  if buffer.val=0 then inputEvent p thread 25 access
  else if buffer.val=1 then inputEvent p thread 26 access else outputEvent p thread access

theorem witness_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre).toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot),
      op=parameterOperation p thread slot (parameterArguments p slot)) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat)
      (hc : col p thread<p.arena.h.toNat) (buffer : Buffer),
      op=canonicalOperation p thread buffer (canonicalAccess p initial first second pre thread hr hc buffer) ∧
      ((witnessObserved p profile initial first second pre).toGraph rf co sc).event? id=
        some (canonicalEvent p thread buffer (canonicalAccess p initial first second pre thread hr hc buffer))) ∨
    (∃ site∈observationSites p,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory p initial first second site.physical⟩,none⟩ ∧
      ((witnessObserved p profile initial first second pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial first second site.physical))) := by
  cases eventEq : ((witnessObserved p profile initial first second pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,eventEq] at h
  | some event=>
    have hm : event.memory?=some op:=by simpa [ExecutionGraph.memory?,eventEq] using h
    rcases witness_event_partition p profile initial first second pre rf co sc id event eventEq with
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
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat)
      (hc : col p thread<p.arena.h.toNat) (j : Fin 4),
      ((witnessObserved p profile initial first second pre).toGraph rf co sc).event? id=
        some (outputEvent p thread (canonicalAccess p initial first second pre thread hr hc 2)) ∧
      byte=⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ ∧
      value=realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j := by
  obtain ⟨op,hm,access,hw,physical⟩:=written
  rcases witness_memory_cases p profile initial first second pre rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,hr,hc,buffer,rfl,event⟩ | ⟨site,hs,rfl,event⟩
  · cases hw
  · fin_cases buffer
    · cases hw
    · cases hw
    · have equal : access=canonicalAccess p initial first second pre thread hr hc 2:=
        (Option.some.inj hw).symm
      subst access
      obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial first second pre 2
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) byte value physical
      exact ⟨thread,hr,hc,j,event,byteEq,valueEq⟩
  · cases hw

theorem witness_parameter_payload (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (slot : ParameterSlot) (i : Fin (parameterArguments p slot).encoded.size) :
    (parameterArguments p slot).encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ :=
  (pre_parameter_bytes p initial first second pre slot i).symm
theorem witness_parameter_read_initial (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess p slot (parameterArguments p slot).encoded (parameterArguments p slot).size).atPhysical
      (memory p).layout byte value) : byte.allocation=3 ∧ value=initial byte := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have resolved:=parameter_byte_resolves p slot (parameterArguments p slot).encoded (parameterArguments p slot).size i
  have equal:=Option.some.inj (hl.symm.trans resolved)
  refine ⟨congrArg PhysicalByte.allocation equal,?_⟩
  rw [equal]
  exact hv.symm.trans (witness_parameter_payload p initial first second pre slot i)

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,rx,cx,jx,ex,bx,vex⟩:=witness_write_cases p profile initial first second pre rf co sc x byte vx hx
  obtain ⟨ty,ry,cy,jy,ey,byEq,vey⟩:=witness_write_cases p profile initial first second pre rf co sc y byte vy hy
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
  · apply witness_program_points_unique p profile initial first second pre rf co sc x y
      ⟨(geometry p).threadId tx,28,0,0⟩
    · simp [ExecutionGraph.programPoint,ex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,ey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact vex.trans vey.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial first second byte := by
  obtain ⟨thread,hr,hc,j,event,byteEq,valueEq⟩:=witness_write_cases p profile initial first second pre rf co sc id byte value h
  rw [valueEq,byteEq]
  exact (resultMemory_output p initial first second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j).symm

#print axioms witness_memory_cases
#print axioms witness_write_cases
#print axioms witness_parameter_payload
#print axioms witness_parameter_read_initial
#print axioms witness_writes_unique
#print axioms witness_write_result
end MoECombine
