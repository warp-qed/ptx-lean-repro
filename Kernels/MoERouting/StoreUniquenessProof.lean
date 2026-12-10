import Kernels.MoERouting.RawWriteProof
import Kernels.MoERouting.DispatchProof
namespace MoERouting.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Event identity follows from static addresses and actual completed control;
no input values,local Consistent predicate or expected output is assumed. -/
theorem address_store_event_unique (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (points : (e.toGraph rf co sc).uniqueProgramPoints)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (e.toGraph rf co sc).toByteGraph.writes first byte leftValue)
    (rightWrite : (e.toGraph rf co sc).toByteGraph.writes last byte rightValue) : first=last := by
  obtain ⟨thread,d,left,right,read0,read1,write,hd,ha,ho,final,event,access,physical⟩:=
    complete_write_global_access p profile initial e complete rf co sc first byte leftValue leftWrite
  obtain ⟨actual,d',left',right',read0',read1',write',hd',ha',ho',final',event',access',physical'⟩:=
    complete_write_global_access p profile initial e complete rf co sc last byte rightValue rightWrite
  obtain ⟨hi,_,_,hw⟩:=address_active_accesses p facts profile initial e complete
    thread d hd ha left right read0 read1 write ho
  obtain ⟨hi',_,_,hw'⟩:=address_active_accesses p facts profile initial e complete
    actual d' hd' ha' left' right' read0' read1' write' ho'
  rw [hw] at physical
  rw [hw'] at physical'
  obtain ⟨j,byteEq,_⟩:=address_buffer_access_physical p facts .route
    ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) byte leftValue physical
  obtain ⟨k,byteEq',_⟩:=address_buffer_access_physical p facts .route
    ⟨index p actual,hi'⟩ (integerBytes 4 (routeWord left' right')) byte rightValue physical'
  have offset:=congrArg PhysicalByte.offset (byteEq.symm.trans byteEq')
  have same : thread=actual := by
    apply index_injective p
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*index p thread+j.val=4*index p actual+k.val at offset
    omega
  subst actual
  apply points first last ⟨(geometry p).threadId thread,19,0,0⟩
  · simp [ExecutionGraph.programPoint,event,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,event',outputEvent,Event.programPoint,EventOrigin.programPoint]

#print axioms address_store_event_unique
end MoERouting.HistoryTrace
