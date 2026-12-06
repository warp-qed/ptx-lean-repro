import Kernels.HopperMatmulParam.SourceArrivalLookupProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def historySourceArrival (graph : ExecutionGraph SymbolicByte) (id : Nat) :
    Option (ProgramPoint×MBarrierRecord) :=
  (graph.event? id).bind sourceArrival?

def historySourceArrivals (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) :
    List (ProgramPoint×MBarrierRecord) :=
  (matching.history object).filterMap (historySourceArrival graph)

def sourceObjectArrivals (graph : ExecutionGraph SymbolicByte) (object : PhysicalByte)
    (events : List (Event SymbolicByte)) : List (ProgramPoint×MBarrierRecord) :=
  (sourceArrivals events).filter (fun arrival=>decide (graph.layout arrival.2.address=some object))

theorem history_source_arrival_some (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (arrival : ProgramPoint×MBarrierRecord)
    (found : historySourceArrival graph id=some arrival) :
    ∃ event,graph.event? id=some event ∧ sourceArrival? event=some arrival := by
  cases here : graph.event? id with
  | none=>simp [historySourceArrival,here] at found
  | some event=>
    exact ⟨event,rfl,by simpa [historySourceArrival,here] using found⟩

/-- The projection retains the actual instruction order, even though waits
and asynchronous completions may be interspersed in the opaque history. -/
theorem graph_history_source_arrivals_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete) (object : PhysicalByte) :
    (historySourceArrivals (w.graph e) w.mbarriers object).Pairwise SourceArrivalBefore := by
  let graph:=w.graph e
  let project:=historySourceArrival graph
  have ordered : (w.mbarriers.history object).Pairwise
      (fun a b=>∀ first,project a=some first →
        ∀ second,project b=some second → SourceArrivalBefore first second) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before first firstHere second secondHere
    let a:=(w.mbarriers.history object)[i]'hi
    let b:=(w.mbarriers.history object)[j]'hj
    have pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a :=
      List.getElem?_eq_getElem hi
    have pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b :=
      List.getElem?_eq_getElem hj
    obtain ⟨eventA,hereA,projectA⟩:=history_source_arrival_some graph a first firstHere
    obtain ⟨eventB,hereB,projectB⟩:=history_source_arrival_some graph b second secondHere
    obtain ⟨pointA,opA,barrierA⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete a eventA first.1 first.2 hereA projectA
    obtain ⟨pointB,opB,barrierB⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete b eventB second.1 second.2 hereB projectB
    have eventEqA:=(source_arrival_some_data eventA first.1 first.2 projectA).1
    have eventEqB:=(source_arrival_some_data eventB second.1 second.2 projectB).1
    have programA : graph.programPoint a=some first.1 := by
      simp [ExecutionGraph.programPoint,hereA,eventEqA,Event.programPoint,EventOrigin.programPoint]
    have programB : graph.programPoint b=some second.1 := by
      simp [ExecutionGraph.programPoint,hereB,eventEqB,Event.programPoint,EventOrigin.programPoint]
    have source:=(graph_barrier_arrival_history_iff_source_order
      p profile initial matrixA matrixB pre e w constraints complete object i j a b first.2 second.2
      pa pb barrierA barrierB opA opB).mp before
    obtain ⟨actualA,actualB,foundA,foundB,orderedPoints⟩:=source
    have equalA:=Option.some.inj (foundA.symm.trans programA)
    have equalB:=Option.some.inj (foundB.symm.trans programB)
    subst actualA
    subst actualB
    have phaseA : first.1.phase=0 := congrArg ProgramPoint.phase pointA
    have phaseB : second.1.phase=0 := congrArg ProgramPoint.phase pointB
    have orderedClocks:=orderedPoints.2
    change first.1.instruction < second.1.instruction ∨
      first.1.instruction=second.1.instruction ∧ first.1.phase < second.1.phase at orderedClocks
    change first.1.instruction < second.1.instruction
    omega
  exact ordered.filterMap project (fun a b related first firstHere second secondHere=>
    related first firstHere second secondHere)

theorem source_object_arrivals_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (object : PhysicalByte) :
    (sourceObjectArrivals (w.graph e) object
      (e.execution.finalState (coord p 0)).events).Pairwise SourceArrivalBefore := by
  apply (complete_thread_source_arrivals_ordered p profile initial matrixA matrixB pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0)) admission).filter

#print axioms history_source_arrival_some
#print axioms graph_history_source_arrivals_ordered
#print axioms source_object_arrivals_ordered
end HopperMatmulParam
