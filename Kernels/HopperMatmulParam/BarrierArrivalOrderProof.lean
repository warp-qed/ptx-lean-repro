import Kernels.HopperMatmulParam.BarrierArrivalPhaseProof
import Kernels.HopperMatmulParam.BarrierProducerProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem barrier_history_arrivals_monotone (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) :
    Monotone (barrierHistoryArrivals graph matching object) := by
  apply monotone_nat_of_le_succ
  intro index
  change _≤barrierHistoryArrivals graph matching object index+_
  omega

theorem barrier_history_arrivals_after_arrive
    (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition matching object index id)
    (found : graph.mbarrier? id=some record)
    (arrival : record.operation=.update (.arrive 1 false 2304 false) none) :
    barrierHistoryArrivals graph matching object (index+1)=
      barrierHistoryArrivals graph matching object index+1 := by
  change barrierHistoryArrivals graph matching object index+
    (match (matching.history object)[index]? with
      | some entry=>barrierArrivalDelta graph entry
      | none=>0)=_
  rw [position]
  simp only [barrierArrivalDelta,found,arrival]

theorem barrier_history_arrival_rank_strict
    (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (object : PhysicalByte) (i j id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition matching object i id)
    (found : graph.mbarrier? id=some record)
    (arrival : record.operation=.update (.arrive 1 false 2304 false) none)
    (before : i<j) :
    barrierHistoryArrivals graph matching object i<
      barrierHistoryArrivals graph matching object j := by
  have step:=barrier_history_arrivals_after_arrive graph matching object i id record position found arrival
  have ordered:=barrier_history_arrivals_monotone graph matching object
    (show i+1≤j by omega)
  omega

/-- Ordering actual arrivals in one opaque-object history strictly orders
their primary phases. It uses original emitted arrive operations, not a
globally sequential schedule for data memory. -/
theorem graph_barrier_arrival_phases_strict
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
    (before : i<j) :
    ∃ sa sb : MBarrierCounts,
      (w.mbarriers.state object i).active=some sa ∧
      (w.mbarriers.state object j).active=some sb ∧
      sa.primary<sb.primary := by
  obtain ⟨sa,activeA,pendingA,rankA,epochA⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object i a ra pa ha oa
  obtain ⟨sb,activeB,pendingB,rankB,epochB⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object j b rb pb hb ob
  exact ⟨sa,sb,activeA,activeB,by
    rw [rankA,rankB]
    exact barrier_history_arrival_rank_strict (w.graph e) w.mbarriers object i j a ra pa ha oa before⟩

/-- There is at most one arrive event per primary phase of each actual
barrier object. This follows from the actual count history, independently of
the unconstrained selectedPhase field on an arrive event. -/
theorem graph_barrier_arrival_phase_unique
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
    (activeB : (w.mbarriers.state object j).active=some sb)
    (samePhase : sa.primary=sb.primary) : a=b := by
  obtain ⟨sa',activeA',pendingA,rankA,epochA⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object i a ra pa ha oa
  obtain ⟨sb',activeB',pendingB,rankB,epochB⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object j b rb pb hb ob
  have eqA:=Option.some.inj (activeA'.symm.trans activeA)
  have eqB:=Option.some.inj (activeB'.symm.trans activeB)
  subst sa'
  subst sb'
  have positions : i=j := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · have strict:=barrier_history_arrival_rank_strict
        (w.graph e) w.mbarriers object i j a ra pa ha oa before
      omega
    · have strict:=barrier_history_arrival_rank_strict
        (w.graph e) w.mbarriers object j i b rb pb hb ob after
      omega
  subst j
  exact Option.some.inj (pa.symm.trans pb)

/-- Real producer source order is retained by the same object's serialized
history. This establishes source order to phase order, without equating a
phase with a desired tile number. -/
theorem graph_barrier_source_order_phases
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (i j a b first second : Nat) (ra rb : MBarrierRecord)
    (pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a)
    (pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b)
    (ha : (w.graph e).mbarrier? a=some ra)
    (hb : (w.graph e).mbarrier? b=some rb)
    (oa : ra.operation=.update (.arrive 1 false 2304 false) none)
    (ob : rb.operation=.update (.arrive 1 false 2304 false) none)
    (pointA : (w.graph e).programPoint a=
      some ⟨(geometry p).threadId (coord p 0),first,0,0⟩)
    (pointB : (w.graph e).programPoint b=
      some ⟨(geometry p).threadId (coord p 0),second,0,0⟩)
    (sourceBefore : first<second) :
    ∃ sa sb : MBarrierCounts,
      (w.mbarriers.state object i).active=some sa ∧
      (w.mbarriers.state object j).active=some sb ∧ sa.primary<sb.primary := by
  have po:=(w.graph e).po_of_instruction_lt a b _ _ pointA pointB rfl sourceBefore
  have ordered:=constraints.mbarriers.programOrder object i j a b pa pb po
  exact graph_barrier_arrival_phases_strict p profile initial matrixA matrixB pre e w constraints complete
    object i j a b ra rb pa pb ha hb oa ob ordered

#print axioms barrier_history_arrivals_monotone
#print axioms barrier_history_arrivals_after_arrive
#print axioms barrier_history_arrival_rank_strict
#print axioms graph_barrier_arrival_phases_strict
#print axioms graph_barrier_arrival_phase_unique
#print axioms graph_barrier_source_order_phases
end HopperMatmulParam
