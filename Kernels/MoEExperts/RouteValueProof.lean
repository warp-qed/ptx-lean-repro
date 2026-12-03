import Kernels.MoEExperts.InputReadProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def HasRoute (d : ThreadData) (value : BitVec 32) (route : MemoryAccess SymbolicByte) : Prop :=
  (∃ write,d.outcome=.unselected value route write) ∨
  (∃ history write,d.outcome=.selected value route history write)

theorem route_data_access (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) (O : Oracle)
    (valid : d.valid p thread O) (value : BitVec 32) (route : MemoryAccess SymbolicByte)
    (kind : HasRoute d value route) :
    rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 value) 4=.ok route:=by
  have facts:=valid.2
  rcases kind with ⟨write,kind⟩|⟨history,write,kind⟩
  · rw [kind] at facts;exact ⟨facts.1,facts.2.1,facts.2.2.2.1⟩
  · rw [kind] at facts;exact ⟨facts.1,facts.2.1,facts.2.2.2.1⟩

theorem route_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread))
    (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (kind : HasRoute d value route) :
    ∃ id,(e.toGraph rf co sc).event? id=some (routeEvent p thread 28 route):=by
  have member : routeEvent p thread 28 route∈e.execution.threadEvents thread:=by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d (e.execution.oracle thread) valid]
    rcases kind with ⟨write,kind⟩|⟨history,write,kind⟩ <;>
      simp [ThreadData.events,kind]
  exact List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) e _ ((e.execution.event_mem _).mpr ⟨thread,member⟩))

theorem route_address_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) :
    p.arena.pointer 2+routeOffset p thread=elementAddress p 0 (row p thread):=by
  have hr : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread rowBound
  change p.arena.pointer 2+BitVec.ofNat 64 ((rowWord p thread).toNat*4)=
    p.arena.pointer 2+BitVec.ofNat 64 (4*row p thread)
  rw [hr]
  congr 1
  congr 1
  omega

theorem consistent_route_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread))
    (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (kind : HasRoute d value route) :
    ∃ hr : row p thread<p.arena.n.toNat,value=BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val:=by
  obtain ⟨activeRow,activeCol,actual⟩:=route_data_access p thread d (e.execution.oracle thread) valid value route kind
  have hr:=active_row_lt p thread pre.rowNoWrap activeRow
  let i : Fin (elements p 0):=⟨row p thread,hr⟩
  have access:=buffer_access_valid p initial routes inputs weights pre thread 0 i (integerBytes 4 value)
  dsimp only [i] at access
  rw [←route_address_closed p thread pre.rowNoWrap] at access
  have same : route=bufferAccess p 0 i (integerBytes 4 value)
      (buffer_no_wrap p initial routes inputs weights pre 0):=
    Except.ok.inj (actual.symm.trans access)
  refine ⟨hr,?_⟩
  apply consistent_integer_read p profile initial routes inputs weights pre e consistent complete thread 0
    (by decide) (by decide) i value (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val) 28
  · exact pre.routes ⟨row p thread,hr⟩
  · intro rf co sc
    obtain ⟨id,event⟩:=route_event_for_data p profile initial e rf co sc thread d valid final value route kind
    exact ⟨id,by simpa only [same,routeEvent,inputEvent] using event⟩

#print axioms route_data_access
#print axioms route_event_for_data
#print axioms route_address_closed
#print axioms consistent_route_value
end MoEExperts
