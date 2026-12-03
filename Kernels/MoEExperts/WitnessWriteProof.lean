import Kernels.MoEExperts.WitnessEventCasesProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat)
      (hc : col p thread<p.arena.h.toNat) (j : Fin 4),
      ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id=
        some (outputEvent p thread (canonicalOutputClock p routes thread pre.expertGrids hr)
          (outputAccess p initial routes inputs weights pre thread hr hc)) ∧
      byte=outputByte p thread pre.expertGrids j ∧
      value=realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j:=by
  obtain ⟨op,hm,access,hw,physical⟩:=written
  change ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at physical
  cases he : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have operation : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial routes inputs weights pre rf co sc id event he with
      rfl|⟨thread,member⟩|rfl|⟨site,hs,rfl⟩
    · cases operation
    · cases witness_data_event_cases p initial routes inputs weights pre thread event member with
      | start=>cases operation
      | parameter slot=>cases operation;cases hw
      | route hr=>cases operation;cases hw
      | x hr hc k=>cases operation;cases hw
      | weight hr hc k=>cases operation;cases hw
      | output hr hc=>
        cases operation
        cases hw
        obtain ⟨j,equal,payload⟩:=buffer_access_physical p initial routes inputs weights pre
          (outputBuffer p thread pre.expertGrids) (outputCell p thread pre.expertGrids hr hc)
          (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc)) byte value physical
        rw [output_buffer_allocation] at equal
        exact ⟨thread,hr,hc,j,rfl,equal,payload⟩
      | exited clock=>cases operation
    · cases operation
    · cases operation;cases hw

theorem witness_writes_only_output (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    byte.allocation=7 ∨ byte.allocation=8:=by
  obtain ⟨thread,hr,hc,j,event,physical,payload⟩:=witness_write_cases p profile initial routes inputs weights pre rf co sc id byte value written
  have alloc:=congrArg PhysicalByte.allocation physical
  change byte.allocation=7+(expertIndex p thread pre.expertGrids).val at alloc
  have bound:=(expertIndex p thread pre.expertGrids).isLt
  omega

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial routes inputs weights byte:=by
  obtain ⟨thread,hr,hc,j,event,physical,payload⟩:=witness_write_cases p profile initial routes inputs weights pre rf co sc id byte value written
  rw [physical]
  exact payload.trans (resultMemory_output p initial routes inputs weights
    (expertIndex p thread pre.expertGrids) ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j).symm

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy:=by
  obtain ⟨first,hr0,hc0,j0,event0,physical0,payload0⟩:=witness_write_cases p profile initial routes inputs weights pre rf co sc x byte vx hx
  obtain ⟨last,hr1,hc1,j1,event1,physical1,payload1⟩:=witness_write_cases p profile initial routes inputs weights pre rf co sc y byte vy hy
  have physicalSame:=physical0.symm.trans physical1
  have alloc:=congrArg PhysicalByte.allocation physicalSame
  have offset:=congrArg PhysicalByte.offset physicalSame
  have expert : first.block.z=last.block.z:=by
    apply Fin.ext
    change 7+first.block.z.val=7+last.block.z.val at alloc
    omega
  have sameThread : first=last:=by
    apply cell_expert_unique p pre.expertBlock first last expert hc0 hc1
    have b0:=j0.isLt
    have b1:=j1.isLt
    change 4*(row p first*p.arena.h.toNat+col p first)+j0.val=
      4*(row p last*p.arena.h.toNat+col p last)+j1.val at offset
    omega
  subst last
  have sameByte : j0=j1:=by
    apply Fin.ext
    change 4*(row p first*p.arena.h.toNat+col p first)+j0.val=
      4*(row p first*p.arena.h.toNat+col p first)+j1.val at offset
    omega
  subst j1
  constructor
  · apply witness_program_points_unique p profile initial routes inputs weights pre rf co sc x y
      ⟨(geometry p).threadId first,canonicalOutputClock p routes first pre.expertGrids hr0,0,0⟩
    · simp [ExecutionGraph.programPoint,event0,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,event1,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact payload0.trans payload1.symm

#print axioms witness_write_cases
#print axioms witness_writes_only_output
#print axioms witness_write_result
#print axioms witness_writes_unique
end MoEExperts
