import Kernels.MoEExperts.OutputEventProof
import Kernels.MoEExperts.RawWriteProof
import Kernels.MoEExperts.OutputWriteDataProof
import Kernels.MoEExperts.OutputThreadProof
import Kernels.MoEExperts.MemoryGraphProof
import Common.Proof.Execution.Memory.ScalarMemoryThreadRules
namespace MoEExperts.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- The clock of an actual store is recovered from one actual completed
thread trace;no mathematical route value is required. -/
theorem completed_store_clock (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread))
    (final : runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=d.final p thread)
    (id clock : Nat) (access : MemoryAccess SymbolicByte)
    (event : (e.toGraph rf co sc).event? id=some (outputEvent p thread clock access)) :
    clock=d.outputClock := by
  have member:=ScalarMemoryRegime.store_event_thread_member (kernel p profile initial)
    (graphContext p profile initial) e rf co sc thread id (outputEvent p thread clock access)
    ⟨(geometry p).threadId thread,clock,0,0⟩ (outputOperation p thread access) access event rfl rfl rfl rfl
  change outputEvent p thread clock access∈
    (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  rw [final,final_events p thread d (e.execution.oracle thread) valid] at member
  obtain ⟨acc,actualClock,_,_,clockEq,_,_,_,same⟩:=thread_event_valued_write_cases
    p thread d (e.execution.oracle thread) valid (outputEvent p thread clock access) access member rfl
  have origin:=congrArg Event.origin same
  have point:=EventOrigin.program.inj origin
  have actual:=congrArg ProgramPoint.instruction point
  exact actual.trans clockEq

/-- Static addresses identify a thread;its one actual completed trace fixes
the store clock even when its route and accumulated value are unknown. -/
theorem address_store_event_unique (p : Params) (facts : AddressFacts p)
    (blockZ : p.block.z=1)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (points : (e.toGraph rf co sc).uniqueProgramPoints)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (e.toGraph rf co sc).toByteGraph.writes first byte leftValue)
    (rightWrite : (e.toGraph rf co sc).toByteGraph.writes last byte rightValue) : first=last := by
  obtain ⟨thread,acc,clock,access,hr,hc,event,actualAccess,physical⟩:=
    completed_write_global_access p profile initial e complete rf co sc first byte leftValue leftWrite
  obtain ⟨actual,acc',clock',access',hr',hc',event',actualAccess',physical'⟩:=
    completed_write_global_access p profile initial e complete rf co sc last byte rightValue rightWrite
  obtain ⟨hi,hw⟩:=address_valid_output_access p facts thread acc access hr hc actualAccess
  obtain ⟨hi',hw'⟩:=address_valid_output_access p facts actual acc' access' hr' hc' actualAccess'
  rw [hw] at physical
  rw [hw'] at physical'
  obtain ⟨j,byteEq,_⟩:=address_buffer_access_physical p facts
    (outputBuffer p thread facts.expertGrids) ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
    (realBytes .f32 acc) byte leftValue physical
  obtain ⟨k,byteEq',_⟩:=address_buffer_access_physical p facts
    (outputBuffer p actual facts.expertGrids) ⟨row p actual*p.arena.h.toNat+col p actual,hi'⟩
    (realBytes .f32 acc') byte rightValue physical'
  have allocationEq:=congrArg PhysicalByte.allocation (byteEq.symm.trans byteEq')
  simp only [output_buffer_allocation] at allocationEq
  have expertSame : thread.block.z=actual.block.z := by
    apply Fin.ext
    change 7+thread.block.z.val=7+actual.block.z.val at allocationEq
    omega
  have offset:=congrArg PhysicalByte.offset (byteEq.symm.trans byteEq')
  have same : thread=actual := by
    apply cell_expert_unique p blockZ thread actual expertSame
      (active_col_lt p thread facts.columnNoWrap hc) (active_col_lt p actual facts.columnNoWrap hc')
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p actual*p.arena.h.toNat+col p actual)+k.val at offset
    omega
  subst actual
  obtain ⟨d,valid,_,final⟩:=completed_thread_data p profile initial e complete thread
  have leftClock:=completed_store_clock p profile initial e complete rf co sc thread d valid final first clock access event
  have rightClock:=completed_store_clock p profile initial e complete rf co sc thread d valid final last clock' access' event'
  rw [leftClock] at event
  rw [rightClock] at event'
  apply points first last ⟨(geometry p).threadId thread,d.outputClock,0,0⟩
  · simp [ExecutionGraph.programPoint,event,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,event',outputEvent,Event.programPoint,EventOrigin.programPoint]

#print axioms completed_store_clock
#print axioms address_store_event_unique
end MoEExperts.HistoryTrace
