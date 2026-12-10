import Kernels.MoECombine.RawWriteProof
import Kernels.MoECombine.OutputThreadProof
namespace MoECombine.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The original geometry and static arena facts identify the sole store
event for an output byte,independently of the input values. -/
theorem address_store_event_unique (p : Params) (facts : AddressFacts p)
    (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (points : (e.toGraph rf co sc).uniqueProgramPoints)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (e.toGraph rf co sc).toByteGraph.writes first byte leftValue)
    (rightWrite : (e.toGraph rf co sc).toByteGraph.writes last byte rightValue) : first=last := by
  obtain ⟨thread,d,left,right,readA,readB,write,hd,ha,ho,final,event,access,physical⟩:=
    completed_write_global_access p profile initial e complete rf co sc first byte leftValue leftWrite
  obtain ⟨actual,d',left',right',readA',readB',write',hd',ha',ho',final',event',access',physical'⟩:=
    completed_write_global_access p profile initial e complete rf co sc last byte rightValue rightWrite
  obtain ⟨hr,hc,hi,_,_,hw⟩:=address_valid_active_accesses p facts thread d hd
    left right readA readB write ho
  obtain ⟨hr',hc',hi',_,_,hw'⟩:=address_valid_active_accesses p facts actual d' hd'
    left' right' readA' readB' write' ho'
  rw [hw] at physical
  rw [hw'] at physical'
  obtain ⟨j,byteEq,_⟩:=address_buffer_access_physical p facts 2
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right)) byte leftValue physical
  obtain ⟨k,byteEq',_⟩:=address_buffer_access_physical p facts 2
    ⟨row p actual*p.arena.h.toNat+col p actual,hi'⟩ (realBytes .f32 (left'+right')) byte rightValue physical'
  have offset:=congrArg PhysicalByte.offset (byteEq.symm.trans byteEq')
  have same : thread=actual := by
    apply cell_unique p gridZ blockZ thread actual hc hc'
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p actual*p.arena.h.toNat+col p actual)+k.val at offset
    omega
  subst actual
  apply points first last ⟨(geometry p).threadId thread,28,0,0⟩
  · simp [ExecutionGraph.programPoint,event,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,event',outputEvent,Event.programPoint,EventOrigin.programPoint]

#print axioms address_store_event_unique
end MoECombine.HistoryTrace
