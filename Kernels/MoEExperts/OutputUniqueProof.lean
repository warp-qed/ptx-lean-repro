import Kernels.MoEExperts.OutputEventProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem consistent_output_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) (id : Nat)
    (event : (w.graph e).event? id=some
      (outputEvent p thread (canonicalOutputClock p routes thread pre.expertGrids hr)
        (outputAccess p initial routes inputs weights pre thread hr hc)))
    (other : Nat) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes other (outputByte p thread pre.expertGrids j) value) :
    other=id ∧ value=realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j:=by
  obtain ⟨actual,d,clock,access,valid,active,clockEq,final,activeRow,activeCol,actualEvent,actualAccess,physical⟩:=
    consistent_output_write_data p profile initial routes inputs weights pre e consistent complete w.rf w.co w.sc
      other (outputByte p thread pre.expertGrids j) value written
  obtain ⟨hi,sameAccess⟩:=valid_output_access p initial routes inputs weights pre actual d.outputValue access
    activeRow activeCol actualAccess
  have hac:=active_col_lt p actual pre.columnNoWrap activeCol
  rw [sameAccess] at physical
  obtain ⟨k,equal,valued⟩:=buffer_access_physical p initial routes inputs weights pre
    (outputBuffer p actual pre.expertGrids) ⟨row p actual*p.arena.h.toNat+col p actual,hi⟩
    (realBytes .f32 d.outputValue) (outputByte p thread pre.expertGrids j) value physical
  have alloc:=congrArg PhysicalByte.allocation equal
  rw [output_buffer_allocation] at alloc
  have expertSame : actual.block.z=thread.block.z:=by
    apply Fin.ext
    change 7+thread.block.z.val=7+actual.block.z.val at alloc
    omega
  have offset:=congrArg PhysicalByte.offset equal
  have sameThread : actual=thread:=by
    apply cell_expert_unique p pre.expertBlock actual thread expertSame hac hc
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p actual*p.arena.h.toNat+col p actual)+k.val at offset
    omega
  subst actual
  have sameByte : k=j:=by
    apply Fin.ext
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p thread*p.arena.h.toNat+col p thread)+k.val at offset
    omega
  subst k
  obtain ⟨hr',hc',payload⟩:=data_output_value p profile initial routes inputs weights pre e consistent complete
    thread d valid final active
  have pointClock : clock=canonicalOutputClock p routes thread pre.expertGrids hr:=
    clockEq.trans (data_output_clock p profile initial routes inputs weights pre e consistent complete thread d valid final active hr)
  rw [pointClock] at actualEvent
  constructor
  · apply constraints.programPoints other id
      ⟨(geometry p).threadId thread,canonicalOutputClock p routes thread pre.expertGrids hr,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,actualEvent,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,event,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · rw [payload] at valued
    exact valued

#print axioms consistent_output_unique
end MoEExperts
