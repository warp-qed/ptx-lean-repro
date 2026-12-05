import Kernels.HopperMatmul.DescriptorBootstrapInitializationProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem source_counts : ∀ producer : Bool,
    refillTotalSteps 0 params.slices producer=3 ∧ refillTotalSteps 1 params.slices producer=3 ∧
    Witness.iterationQueryCount params 0 producer=14 ∧ Witness.iterationQueryCount params 1 producer=14 ∧
    loopFlag 0 params.slices=true ∧ loopFlag 1 params.slices=false:=by decide

/-- Exact operational count for this T=2 launch instance of the unchanged
loop. Exposing both actual snapshots supports same-graph protocol diagnosis;
this does not replace the public arbitraryT proof or assert Consistent. -/
theorem alternative_loop_50
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (O : Oracle) (producer : Bool)
    (entry : MachineState) (index : Nat) (answers : Witness.LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle)
    (reached : runState params profile thread O index=entry) (pc : entry.pc=24) (running : entry.status=.running)
    (inputs : LoopInputs 0 params.slices producer entry)
    (maps : ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))))
    (accumulators : ∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 0))
    (atQuery : ∀ offset,O (entry.query+offset)=Witness.loopOracle params producer answers tail 2 0 offset) :
    ∃ (first : IterationSnapshot params profile thread O index 0 params.slices producer entry)
      (second : IterationSnapshot params profile thread O (index+25) 1 params.slices producer first.final),
      first.steps=25 ∧ second.steps=25 ∧
      runState params profile thread O (index+25)=first.final ∧
      runState params profile thread O (index+50)=second.final ∧
      LoopTrace params profile thread O params.slices producer index 0 entry 50 second.final ∧
      second.final.pc=54 ∧ second.final.status=.running ∧
      (∀ slot,second.final.registers (stableRegister slot)=entry.registers (stableRegister slot)) ∧
      second.final.query=entry.query+28 ∧
      (∀ offset,O (second.final.query+offset)=tail offset) ∧
      (∀ element : Fin 4,second.final.registers (30+element.val)=some (.real .f32 (answers.result 1 element))):=by
  obtain ⟨refill0,refill1,queries0,queries1,again,exit⟩:=source_counts producer
  have firstOracle : ∀ offset,O (entry.query+offset)=
      Witness.iterationOracle params 0 producer (answers.a 0) (answers.b 0) (answers.result 0)
        (answers.payload 0) (Witness.loopOracle params producer answers tail 1 1) offset:=atQuery
  obtain ⟨first,compute0,run0,pc0,running0,inputs0,stable0,query0,suffix0,a0,b0,c0,d0,values0⟩:=
    Witness.original_iteration_exists params profile initial a b pre thread O 0 producer entry index
      reached pc running inputs (by decide) maps (answers.a 0) (answers.b 0) (fun _=>0)
      (answers.result 0) accumulators (answers.payload 0) (two 0)
      (Witness.loopOracle params producer answers tail 1 1) firstOracle
  have steps0 : first.steps=25:=by
    change first.computed.steps+refillTotalSteps 0 params.slices producer+3=25
    rw [compute0,refill0]
  have firstRun : runState params profile thread O (index+25)=first.final:=by simpa only [steps0] using run0
  have firstPC : first.final.pc=24:=by simpa only [again,↓reduceIte] using pc0
  have firstMaps : ∀ role : Fin 2,first.final.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))):=
    fun role=>(first.map_register role).trans (maps role)
  have secondOracle : ∀ offset,O (first.final.query+offset)=
      Witness.iterationOracle params 1 producer (answers.a 1) (answers.b 1) (answers.result 1)
        (answers.payload 1) tail offset:=suffix0
  obtain ⟨second,compute1,run1,pc1,running1,inputs1,stable1,query1,suffix1,a1,b1,c1,d1,values1⟩:=
    Witness.original_iteration_exists params profile initial a b pre thread O 1 producer first.final (index+25)
      firstRun firstPC running0 inputs0 (by decide) firstMaps (answers.a 1) (answers.b 1) (answers.result 0)
      (answers.result 1) values0 (answers.payload 1) (two 1) tail secondOracle
  have steps1 : second.steps=25:=by
    change second.computed.steps+refillTotalSteps 1 params.slices producer+3=25
    rw [compute1,refill1]
  have traceTail : LoopTrace params profile thread O params.slices producer
      (index+first.steps) (nextCounter 0) first.final 25 second.final:=by
    rw [steps0,show nextCounter (0:BitVec 32)=1 from by decide]
    simpa only [steps1] using (LoopTrace.finish second exit)
  have trace : LoopTrace params profile thread O params.slices producer index 0 entry 50 second.final:=by
    simpa only [steps0] using (LoopTrace.advance first again traceTail)
  refine ⟨first,second,steps0,steps1,firstRun,?_,trace,?_,running1,?_,?_,suffix1,values1⟩
  · simpa only [steps1,Nat.add_assoc] using run1
  · simpa only [exit,Bool.false_eq_true,↓reduceIte] using pc1
  · intro slot
    exact (stable1 slot).trans (stable0 slot)
  · rw [query1,query0,queries0,queries1]

#print axioms alternative_loop_50
end HopperMatmul.DescriptorBootstrap
