import Kernels.MoEExperts.WitnessPositionsProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_read_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (read : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (byte.allocation≠7 ∧ byte.allocation≠8 ∧ value=initial byte) ∨
    ∃ site∈observationSites p,
      ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial routes inputs weights site.physical)) ∧
      byte=site.physical ∧ value=resultMemory p initial routes inputs weights byte:=by
  obtain ⟨op,hm,access,hr,physical⟩:=read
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
      | parameter slot=>
        cases operation;cases hr
        have payload:=witness_parameter_read_initial p initial routes inputs weights pre slot byte value physical
        exact Or.inl ⟨by rw [payload.1];decide,by rw [payload.1];decide,payload.2⟩
      | route rowBound=>
        cases operation;cases hr
        have payload:=witness_route_read_initial p initial routes inputs weights pre thread rowBound byte value physical
        exact Or.inl ⟨by rw [payload.1];decide,by rw [payload.1];decide,payload.2⟩
      | x rowBound colBound k=>
        cases operation;cases hr
        have payload:=witness_x_read_initial p initial routes inputs weights pre thread rowBound colBound k byte value physical
        exact Or.inl ⟨by rw [payload.1];decide,by rw [payload.1];decide,payload.2⟩
      | weight rowBound colBound k=>
        cases operation;cases hr
        have payload:=witness_weight_read_initial p initial routes inputs weights pre thread rowBound colBound k byte value physical
        have bound:=(expertIndex p thread pre.expertGrids).isLt
        exact Or.inl ⟨by omega,by omega,payload.2⟩
      | output rowBound colBound=>cases operation;cases hr
      | exited clock=>cases operation
    · cases operation
    · cases operation;cases hr
      have resolved : (memory p).layout site.address=some site.physical:=
        (observationDomain p initial routes inputs weights pre).resolved site hs
      have unique:=observer_access_physical_unique (memory p).layout site
        (resultMemory p initial routes inputs weights site.physical) byte value resolved physical
      exact Or.inr ⟨site,hs,rfl,unique.1,by rw [unique.1];exact unique.2⟩

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (read : ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (output : byte.allocation=7 ∨ byte.allocation=8) :
    ∃ site∈observationSites p,
      ((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial routes inputs weights site.physical)):=by
  rcases witness_read_cases p profile initial routes inputs weights pre rf co sc id byte value read with
    ⟨notE0,notE1,payload⟩|⟨site,member,event,physical,payload⟩
  · rcases output with h|h
    · exact False.elim (notE0 h)
    · exact False.elim (notE1 h)
  · exact ⟨site,member,event⟩

#print axioms witness_read_cases
#print axioms witness_read_is_observer
end MoEExperts
