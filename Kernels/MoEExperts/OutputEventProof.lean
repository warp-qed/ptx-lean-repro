import Kernels.MoEExperts.OutputDataProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def outputCell (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2)
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    Fin (elements p (outputBuffer p thread grids)) :=
  ⟨row p thread*p.arena.h.toNat+col p thread,by rw [output_buffer_elements];exact matrix_cell_lt hr hc⟩
noncomputable def expectedOutput (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2)
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) : ℝ :=
  MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat
    (routes ⟨row p thread,hr⟩) (expertIndex p thread grids) (inputs ⟨row p thread,hr⟩) weights ⟨col p thread,hc⟩
noncomputable def outputAccess (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    MemoryAccess SymbolicByte :=
  bufferAccess p (outputBuffer p thread pre.expertGrids) (outputCell p thread pre.expertGrids hr hc)
    (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc))
    (buffer_no_wrap p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids))
def outputByte (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) (j : Fin 4) : PhysicalByte :=
  ⟨7+(expertIndex p thread grids).val,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
def outputOperation (p : Params) (thread : ThreadCoord (geometry p)) (access : MemoryAccess SymbolicByte) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ id,(e.toGraph rf co sc).event? id=some
      (outputEvent p thread (canonicalOutputClock p routes thread pre.expertGrids hr)
        (outputAccess p initial routes inputs weights pre thread hr hc)) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id (outputByte p thread pre.expertGrids j)
        (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j):=by
  obtain ⟨d,valid,active,final⟩:=consistent_active_data p profile initial routes inputs weights pre e consistent complete thread hr hc
  obtain ⟨hr',hc',value⟩:=data_output_value p profile initial routes inputs weights pre e consistent complete thread d valid final active
  have clock:=data_output_clock p profile initial routes inputs weights pre e consistent complete thread d valid final active hr
  obtain ⟨access,actual,member⟩:=data_output_access p thread d (e.execution.oracle thread) valid active
  have facts:=valid.2
  have guards : rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false:=by
    cases kind : d.outcome with
    | rowInactive=>simp [ThreadData.hasOutput,kind] at active
    | colInactive=>simp [ThreadData.hasOutput,kind] at active
    | unselected v r w=>rw [kind] at facts;exact ⟨facts.1,facts.2.1⟩
    | selected v r h w=>rw [kind] at facts;exact ⟨facts.1,facts.2.1⟩
  obtain ⟨hi,same⟩:=valid_output_access p initial routes inputs weights pre thread d.outputValue access guards.1 guards.2 actual
  rw [value] at same
  have canonical : access=outputAccess p initial routes inputs weights pre thread hr hc:=same
  have rawMember : outputEvent p thread d.outputClock access∈e.execution.threadEvents thread:=by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d (e.execution.oracle thread) valid]
    exact member
  rw [canonical,clock] at rawMember
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) e _ ((e.execution.event_mem _).mpr ⟨thread,rawMember⟩))
  refine ⟨id,event,?_⟩
  intro j
  let a:=outputAccess p initial routes inputs weights pre thread hr hc
  have layout : (memory p).layout (a.footprint.byteAt j)=some (outputByte p thread pre.expertGrids j):=by
    have resolved:=buffer_byte_resolves p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids)
      (outputCell p thread pre.expertGrids hr hc)
      (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc)) j
    simpa only [a,outputAccess,output_buffer_allocation,outputCell,outputByte] using resolved
  refine ⟨outputOperation p thread a,?_,a,rfl,a.footprint.byteAt j,MemoryAccess.atAddress_byteAt a j,layout⟩
  change e.events[id]?.bind Event.memory?=_
  rw [event];rfl

#print axioms consistent_output_event
end MoEExperts
