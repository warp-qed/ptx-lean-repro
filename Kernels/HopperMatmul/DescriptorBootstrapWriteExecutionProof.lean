import Kernels.HopperMatmul.DescriptorBootstrapWriteProof
import Kernels.HopperMatmul.Proof
import Common.PTX.RunEventRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Actual stage1 A write retained by the producer source prefix. This
membership alone asserts neither a race nor full model consistency. -/
theorem alternative_producer_write_in_run
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (producer : producerFlag params thread=true) (tail : Oracle) :
    ∃ (access : MemoryAccess SymbolicByte) (instruction : Nat),
      access.footprint.space=.shared ((geometry params).threadId thread).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (⟨.asynchronous ((geometry params).threadId thread) instruction 0 1026,
        .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩⟩ :
        Event SymbolicByte)∈(runState params profile thread (alternativePrefillOracle tail) 18).events:=by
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
  obtain ⟨access,space,base,size,member⟩:=alternative_A1_write_member thread tail
    (expectResult params thread 1 b0) a1 dataA1 (by simpa [alternativeMapQuery] using qA1)
  obtain ⟨extra,extension⟩:=MachineState.evalTma2D_events_extend a1 final (geometry params) thread
    (memory params) (alternativePrefillOracle tail) (initialTmaSpec 1 1) dataB1.evaluation
  refine ⟨access,(expectResult params thread 1 b0).instruction,space,base,size,?_⟩
  rw [actual.1,extension]
  exact List.mem_append_left extra member

/-- The exact candidate already proved Complete contains this real copy
write. Its event list enumeration is not used as a causal order. -/
theorem investigation_execution_write
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle) :
    ∃ (access : MemoryAccess SymbolicByte) (instruction : Nat),
      access.footprint.space=.shared ((geometry params).threadId (coord params 0)).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (⟨.asynchronous ((geometry params).threadId (coord params 0)) instruction 0 1026,
        .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,⟨.weak,none,.async⟩,none,some access⟩⟩ :
        Event SymbolicByte)∈(execution profile initial answers tail).events:=by
  let thread:=coord params 0
  have producer : producerFlag params thread=true:=by decide
  let suffix:=Witness.loopOracle params (producerFlag params thread) (answers thread) (tail thread) 2 0
  obtain ⟨access,instruction,space,base,size,member⟩:=alternative_producer_write_in_run
    profile initial a b pre thread producer suffix
  have oracleEq : investigationOracle thread (answers thread) (tail thread)=alternativePrefillOracle suffix:=by
    simp only [investigationOracle,alternativeThreadOracle,producer,↓reduceIte,suffix]
  refine ⟨access,instruction,space,base,size,?_⟩
  apply (ExecutionCandidate.event_mem _ _).2
  refine ⟨thread,?_⟩
  change _ ∈ (runState params profile thread (investigationOracle thread (answers thread) (tail thread)) (exitSteps thread)).events
  rw [oracleEq]
  exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params)
    (alternativePrefillOracle suffix) source_admitted 18 (exitSteps thread)
    (by simp [exitSteps,producer]) _ member

#print axioms alternative_producer_write_in_run
#print axioms investigation_execution_write
end HopperMatmul.DescriptorBootstrap
