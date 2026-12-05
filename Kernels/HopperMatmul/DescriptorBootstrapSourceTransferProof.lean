import Kernels.HopperMatmul.DescriptorBootstrapBaseCauseProof
import Kernels.HopperMatmul.TmaCompletionAddressProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Retain the actual A1 transfer snapshot and all its effects in the same
source prefix. Its map choice is an Oracle value,not an added Pre field. -/
theorem alternative_producer_A1_transfer_with_clock
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (producer : producerFlag params thread=true) (tail : Oracle) :
    ∃ state next,TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 1 0) state next ∧
      state.query=578 ∧ state.instruction=17 ∧ next.events⊆(runState params profile thread (alternativePrefillOracle tail) 18).events:=by
  let entry:=Witness.prefillStart params thread
  have frame:=Witness.prefill_dispatch_frame params thread
  have maps : ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))):=by
    intro role
    fin_cases role
    · exact frame.2.2.2.2.1
    · exact frame.2.2.2.2.2.1
  have q0 : (expectResult params thread 0 entry).query=alternativeMapQuery 0 0:=frame.2.2.1
  obtain ⟨a0,dataA0,qA0⟩:=alternative_prefill_transfer_exists initial a b pre thread
    (expectResult params thread 0 entry) tail 0 0 (maps 0) q0
  have a0Registers : a0.registers=entry.registers:=dataA0.registers
  have qB0 : a0.query=alternativeMapQuery 0 1:=by simpa [alternativeMapQuery,elementCount] using qA0
  obtain ⟨b0,dataB0,qB0Next⟩:=alternative_prefill_transfer_exists initial a b pre thread a0 tail 0 1
    ((congrFun a0Registers 21).trans (maps 1)) qB0
  have b0Registers : b0.registers=entry.registers:=dataB0.registers.trans a0Registers
  have qA1 : (expectResult params thread 1 b0).query=alternativeMapQuery 1 0:=by
    simpa only [expectResult,MachineState.advance] using
      (show b0.query=alternativeMapQuery 1 0 from by simpa [alternativeMapQuery,elementCount] using qB0Next)
  obtain ⟨a1,dataA1,qA1Next⟩:=alternative_prefill_transfer_exists initial a b pre thread
    (expectResult params thread 1 b0) tail 1 0 ((congrFun b0Registers 20).trans (maps 0)) qA1
  have a1Registers : a1.registers=entry.registers:=dataA1.registers.trans b0Registers
  have qB1 : a1.query=alternativeMapQuery 1 1:=by simpa [alternativeMapQuery,elementCount] using qA1Next
  obtain ⟨final,dataB1,lastQuery⟩:=alternative_prefill_transfer_exists initial a b pre thread a1 tail 1 1
    ((congrFun a1Registers 21).trans (maps 1)) qB1
  have actual:=Witness.producer_prefill_forward params profile thread (alternativePrefillOracle tail) producer
    a0 b0 a1 final dataA0 dataB0 dataA1 dataB1
  obtain ⟨extra,extension⟩:=MachineState.evalTma2D_events_extend a1 final (geometry params) thread
    (memory params) (alternativePrefillOracle tail) (initialTmaSpec 1 1) dataB1.evaluation
  have entryClock : entry.instruction=13:=by
    simpa only [firstBarrierSteps,producer,↓reduceIte] using frame.2.2.2.1
  have sourceClock : (expectResult params thread 1 b0).instruction=17:=by
    change b0.instruction+1=17
    rw [dataB0.instruction,dataA0.instruction]
    change entry.instruction+1+1+1+1=17
    rw [entryClock]
  refine ⟨expectResult params thread 1 b0,a1,dataA1,?_,sourceClock,?_⟩
  · simpa [alternativeMapQuery] using qA1
  · intro event member
    rw [actual.1,extension]
    exact List.mem_append_left extra member

theorem alternative_producer_A1_transfer_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (producer : producerFlag params thread=true) (tail : Oracle) :
    ∃ state next,TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec 1 0) state next ∧
      state.query=578 ∧ next.events⊆(runState params profile thread (alternativePrefillOracle tail) 18).events:=by
  obtain ⟨state,next,transfer,query,clock,retained⟩:=alternative_producer_A1_transfer_with_clock
    profile initial a b pre thread producer tail
  exact ⟨state,next,transfer,query,retained⟩

/-- Full execution linkage,including the evaluator snapshot needed for its
own issue/completion protocol. No matching is manufactured by this theorem. -/
theorem investigation_A1_transfer_with_clock
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle) :
    ∃ state next,TmaTransfer params (coord params 0)
        ((execution profile initial answers tail).oracle (coord params 0)) (initialTmaSpec 1 0) state next ∧
      MachineState.readTensorMap2D ((execution profile initial answers tail).oracle (coord params 0)) state.query=
        .ok (alternativeMap 0) ∧ state.instruction=17 ∧
      next.events⊆(execution profile initial answers tail).threadEvents (coord params 0):=by
  let thread:=coord params 0
  have producer : producerFlag params thread=true:=by decide
  let suffix:=Witness.loopOracle params (producerFlag params thread) (answers thread) (tail thread) 2 0
  obtain ⟨state,next,transfer,query,clock,retained⟩:=alternative_producer_A1_transfer_with_clock
    profile initial a b pre thread producer suffix
  have oracleEq : (execution profile initial answers tail).oracle thread=alternativePrefillOracle suffix:=by
    simp only [execution,investigationOracle,alternativeThreadOracle,producer,↓reduceIte,suffix]
  refine ⟨state,next,?_,?_,clock,?_⟩
  · rw [oracleEq]
    exact transfer
  · rw [oracleEq]
    have answer : alternativePrefillOracle suffix 578=.tensorMap2D (alternativeMap 0):=alternative_prefill_map suffix 1 0
    simp only [MachineState.readTensorMap2D,query,answer]
  · intro event member
    have prefixMember:=retained member
    change event∈(runState params profile thread
      ((execution profile initial answers tail).oracle thread) (exitSteps thread)).events
    rw [oracleEq]
    exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params)
      (alternativePrefillOracle suffix) source_admitted 18 (exitSteps thread)
      (by simp [exitSteps,producer]) event prefixMember

theorem investigation_A1_transfer_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle) :
    ∃ state next,TmaTransfer params (coord params 0)
        ((execution profile initial answers tail).oracle (coord params 0)) (initialTmaSpec 1 0) state next ∧
      MachineState.readTensorMap2D ((execution profile initial answers tail).oracle (coord params 0)) state.query=
        .ok (alternativeMap 0) ∧
      next.events⊆(execution profile initial answers tail).threadEvents (coord params 0):=by
  obtain ⟨state,next,transfer,mapRead,clock,retained⟩:=investigation_A1_transfer_with_clock
    profile initial a b pre answers tail
  exact ⟨state,next,transfer,mapRead,retained⟩

#print axioms alternative_producer_A1_transfer_with_clock
#print axioms investigation_A1_transfer_with_clock
#print axioms alternative_producer_A1_transfer_exists
#print axioms investigation_A1_transfer_exists
end HopperMatmul.DescriptorBootstrap
