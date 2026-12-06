import Kernels.HopperMatmulParam.BarrierArrivalOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- On actual arrive events, an object's serialized history has exactly the
producer's source order. Arbitrary placement of wait/complete-tx records in
that history cannot permute two source arrivals. -/
theorem graph_barrier_arrival_history_iff_source_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (i j a b : Nat) (ra rb : MBarrierRecord)
    (pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a)
    (pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b)
    (ha : (w.graph e).mbarrier? a=some ra)
    (hb : (w.graph e).mbarrier? b=some rb)
    (oa : ra.operation=.update (.arrive 1 false 2304 false) none)
    (ob : rb.operation=.update (.arrive 1 false 2304 false) none) :
    i<j ↔ (w.graph e).po a b := by
  constructor
  · intro ordered
    obtain ⟨first,pointA⟩:=graph_mbarrier_arrival_producer_point
      p profile initial matrixA matrixB pre e w complete a ra 1 2304 false false none ha oa
    obtain ⟨second,pointB⟩:=graph_mbarrier_arrival_producer_point
      p profile initial matrixA matrixB pre e w complete b rb 1 2304 false false none hb ob
    rcases lt_trichotomy first second with before | same | after
    · exact (w.graph e).po_of_instruction_lt a b _ _ pointA pointB rfl before
    · rw [same] at pointA
      have ids:=constraints.programPoints a b _ pointA pointB
      have positions : i=j := (constraints.mbarriers.uniqueHistory object).eq_of_getElem?_eq
        (List.getElem?_eq_some_iff.mp pa).1 (by rw [pa,pb,ids])
      omega
    · have reversed:=(w.graph e).po_of_instruction_lt b a _ _ pointB pointA rfl after
      have reverseOrder:=constraints.mbarriers.programOrder object j i b a pb pa reversed
      omega
  · exact constraints.mbarriers.programOrder object i j a b pa pb

/-- A real producer arrival is earlier in source order exactly when its
primary phase is earlier. Count equality identifies the same actual event;
selectedPhase on an arrive is not used as its primary phase. -/
theorem graph_barrier_arrival_primary_iff_source_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (i j a b : Nat) (ra rb : MBarrierRecord)
    (pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a)
    (pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b)
    (ha : (w.graph e).mbarrier? a=some ra)
    (hb : (w.graph e).mbarrier? b=some rb)
    (oa : ra.operation=.update (.arrive 1 false 2304 false) none)
    (ob : rb.operation=.update (.arrive 1 false 2304 false) none)
    (sa sb : MBarrierCounts)
    (activeA : (w.mbarriers.state object i).active=some sa)
    (activeB : (w.mbarriers.state object j).active=some sb) :
    sa.primary<sb.primary ↔ (w.graph e).po a b := by
  have order:=graph_barrier_arrival_history_iff_source_order
    p profile initial matrixA matrixB pre e w constraints complete object i j a b ra rb pa pb ha hb oa ob
  obtain ⟨sa',activeA',pendingA,rankA,epochA⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object i a ra pa ha oa
  obtain ⟨sb',activeB',pendingB,rankB,epochB⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object j b rb pb hb ob
  have equalA:=Option.some.inj (activeA'.symm.trans activeA)
  have equalB:=Option.some.inj (activeB'.symm.trans activeB)
  subst sa'
  subst sb'
  constructor
  · intro phases
    apply order.mp
    by_contra notBefore
    have opposite : j ≤ i := by omega
    have ranks:=barrier_history_arrivals_monotone (w.graph e) w.mbarriers object opposite
    omega
  · intro source
    rw [rankA,rankB]
    exact barrier_history_arrival_rank_strict (w.graph e) w.mbarriers object i j a ra pa ha oa (order.mpr source)

#print axioms graph_barrier_arrival_history_iff_source_order
#print axioms graph_barrier_arrival_primary_iff_source_order
end HopperMatmulParam
