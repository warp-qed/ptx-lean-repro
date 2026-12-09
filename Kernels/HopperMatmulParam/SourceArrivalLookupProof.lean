import Kernels.HopperMatmulParam.SourceArrivalProjectionOrderProof
import Kernels.HopperMatmulParam.SourceHistoryOrderProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_arrival_some_data (event : Event SymbolicByte) (point : ProgramPoint)
    (record : MBarrierRecord) (projected : sourceArrival? event=some (point,record)) :
    event=⟨.program point,.mbarrier record⟩ ∧
      ∃ count drop tx noComplete token,
        record.operation=.update (.arrive count drop tx noComplete) token := by
  cases event with
  | mk origin kind=>
    cases origin with
    | program actualPoint=>
      cases kind <;> try cases projected
      rename_i actualRecord
      cases operation : actualRecord.operation <;> try simp [sourceArrival?,operation] at projected
      rename_i update token
      cases update <;> try simp [sourceArrival?,operation] at projected
      rename_i count drop tx noComplete
      have equal : (actualPoint,actualRecord)=(point,record) := by
        simpa [sourceArrival?,operation] using projected
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj equal
      exact ⟨rfl,count,drop,tx,noComplete,token,operation⟩
    | asynchronous thread instruction agent slot=>cases projected
    | observer launch address=>cases projected
    | boundary launch=>cases projected

/-- Every projected arrival has the exact actual producer point and the
kernel's original count/transaction update. The projection does not invent
a program point for an async complete-tx event. -/
theorem graph_source_arrival_data
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat) (event : Event SymbolicByte)
    (point : ProgramPoint) (record : MBarrierRecord)
    (found : (w.graph e).event? id=some event)
    (projected : sourceArrival? event=some (point,record)) :
    point=⟨(geometry p).threadId (coord p 0),point.instruction,0,0⟩ ∧
      record.operation=.update (.arrive 1 false 2304 false) none ∧
      (w.graph e).mbarrier? id=some record := by
  obtain ⟨eventEq,count,drop,tx,noComplete,token,operation⟩:=
    source_arrival_some_data event point record projected
  have here : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩ := by
    rw [←eventEq]
    exact found
  have barrierHere : (w.graph e).mbarrier? id=some record := by
    simp [ExecutionGraph.mbarrier?,here]
  obtain ⟨thread,stage,instruction,producer,actual⟩:=
    graph_mbarrier_arrival_source p profile initial matrixA matrixB pre e w complete id record count tx drop noComplete
      token barrierHere operation
  have sameEvent:=Option.some.inj (here.symm.trans actual)
  have points:=EventOrigin.program.inj (congrArg Event.origin sameEvent)
  have records:=EventKind.mbarrier.inj (congrArg Event.kind sameEvent)
  refine ⟨?_,?_,barrierHere⟩
  · have clocks:=congrArg ProgramPoint.instruction points
    rw [producer_thread_id p thread producer] at points
    simpa only [clocks] using points
  · rw [records]

#print axioms source_arrival_some_data
#print axioms graph_source_arrival_data
end HopperMatmulParam
