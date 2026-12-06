import Kernels.HopperMatmulParam.WaitRefillControlOrderProof
import Kernels.HopperMatmulParam.ProducerGenerationPhaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Changing proof annotations' instruction clocks does not change the
actual source counter tests. No runtime clock is changed by this operation. -/
theorem SourceIterationTrace.shift_instructions {tripCount counter : BitVec 32}
    {log : List SourceIteration} (trace : SourceIterationTrace tripCount counter log) (offset : Nat) :
    SourceIterationTrace tripCount counter (log.map (fun iteration=>(iteration.1,iteration.2+offset))) := by
  induction trace with
  | finish counter instruction exit=>exact .finish counter (instruction+offset) exit
  | advance counter instruction again rest ih=>exact .advance counter (instruction+offset) again ih

/-- The producer's joint CTA/refill source log gives the actual refill
arrive's primary phase. Loaded-word bounds stay explicit local obligations;
this theorem does not bind the word to the original host Pre. -/
theorem graph_joint_source_refill_arrival_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (positive : 2 ≤ tripCount.toNat) (range : tripCount.toNat ≤ 2^27)
    (arrivals : sourceArrivals (e.execution.finalState (coord p 0)).events=
      [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16]++
        log.flatMap (fun iteration=>refillArrivalLog p (coord p 0) tripCount true
          (iteration.1,iteration.2+6)))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (active : refillFlag counter tripCount=true)
    (id : Nat) (object : PhysicalByte) (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some
      ⟨.program (sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)).1,
        .mbarrier (sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)).2⟩) :
    object=stageObject (generationStage (counter.toNat+2)) ∧
      ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
        state.primary=(counter.toNat+2)/2 := by
  let shifted:=log.map (fun iteration : SourceIteration=>(iteration.1,iteration.2+6))
  let arrival:=sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)
  have shiftedTests : SourceIterationTrace tripCount 0 shifted:=tests.shift_instructions 6
  have shiftedMember : (counter,clock+6)∈shifted :=
    List.mem_map.mpr ⟨(counter,clock),member,rfl⟩
  have annotated : (counter.toNat+2,arrival)∈generationArrivalLog p (coord p 0) tripCount shifted := by
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨(counter,clock+6),shiftedMember,?_⟩
    simp only [active,ite_true]
    rfl
  have generations:=generation_arrival_log_exact p (coord p 0) tripCount shifted shiftedTests positive range
  have erasure : (generationArrivalLog p (coord p 0) tripCount shifted).map Prod.snd=
      sourceArrivals (e.execution.finalState (coord p 0)).events := by
    rw [generation_arrival_log_erasure,arrivals]
    simp only [shifted,List.flatMap_map]
  have tileBound : counter.toNat+2<tripCount.toNat := by
    have inRange : counter.toNat+2∈List.range' 0 tripCount.toNat := by
      rw [←generations]
      exact List.mem_map.mpr ⟨(counter.toNat+2,arrival),annotated,rfl⟩
    simpa using (List.mem_range'_1.mp inRange).2
  have layout : (w.graph e).layout arrival.2.address=
      some (stageObject (generationStage (counter.toNat+2))) :=
    (generation_arrival_layout_stage p profile initial e w (coord p 0) tripCount shifted
      (counter.toNat+2,arrival) annotated (generationStage (counter.toNat+2))).mpr rfl
  have operation:=generation_arrival_record_operation p (coord p 0) tripCount shifted
    (counter.toNat+2,arrival) annotated
  have recordHere : (w.graph e).mbarrier? id=some arrival.2 := by
    simp [ExecutionGraph.mbarrier?,found,arrival]
  obtain ⟨actualRecord,actualHere,actualLayout,qualifiers⟩:=constraints.mbarriers.entries object index id position
  have recordEq:=Option.some.inj (actualHere.symm.trans recordHere)
  rw [recordEq] at actualLayout
  have objectEq:=Option.some.inj (actualLayout.symm.trans layout)
  refine ⟨objectEq,?_⟩
  apply graph_source_rank_determines_arrival_phase p profile initial matrixA matrixB pre e w constraints complete admission
    object index id ((counter.toNat+2)/2) arrival.1 arrival.2 position found operation
  rw [objectEq,generation_stage_filter_erasure p profile initial e w (coord p 0)
    tripCount shifted _ erasure (generationStage (counter.toNat+2))]
  exact annotated_generation_stage_rank _ tripCount.toNat (counter.toNat+2) arrival
    (generationStage (counter.toNat+2)) generations annotated tileBound rfl

#print axioms SourceIterationTrace.shift_instructions
#print axioms graph_joint_source_refill_arrival_phase
end HopperMatmulParam
