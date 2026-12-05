import Kernels.HopperMatmul.DescriptorBootstrapOracleProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem alternative_prefill_transfer_exists
    (initial : InitialMemory) (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8)
    (pre : Pre params initial a b) (thread : ThreadCoord (geometry params)) (state : MachineState)
    (tail : Oracle) (stage role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))))
    (query : state.query=alternativeMapQuery stage role) :
    ∃ next,TmaTransfer params thread (alternativePrefillOracle tail) (initialTmaSpec stage role) state next ∧
      next.query=alternativeMapQuery stage role+1+(if stage.val=0 then elementCount role else 0):=by
  obtain ⟨next,data,nextQuery⟩:=alternative_tma_exists initial a b pre thread state (alternativePrefillOracle tail)
    stage role register (by rw [query];exact alternative_prefill_map tail stage role) (by
      intro zero element
      have stageZero : stage=0:=Fin.ext zero
      subst stage
      rw [query]
      exact alternative_prefill_element tail role element)
  exact ⟨next,data,by simpa only [query] using nextQuery⟩

/-- All four transfers of the UNCHANGED producer source actually evaluate
with this descriptor stream under original Pre. Their transaction counts
remain2240+64 per stage. No Consistent,race or final Post is claimed. -/
theorem alternative_producer_prefill_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (producer : producerFlag params thread=true) (tail : Oracle) :
    ∃ final,runState params profile thread (alternativePrefillOracle tail) 18=final ∧
      PrefillData params thread (alternativePrefillOracle tail)
        (prefillEntry params thread (runState params profile thread (alternativePrefillOracle tail) 4)) final ∧
      final.pc=18 ∧ final.status=.running ∧ final.query=580 ∧
      final.registers=(Witness.prefillStart params thread).registers:=by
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
  exact ⟨final,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1,
    by simpa [alternativeMapQuery,elementCount] using lastQuery,actual.2.2.2.2⟩

def alternativeThreadOracle (thread : ThreadCoord (geometry params)) (tail : Oracle) : Oracle:=
  if producerFlag params thread then alternativePrefillOracle tail else tail

theorem alternative_thread_prefill_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (tail : Oracle) :
    ∃ final,runState params profile thread (alternativeThreadOracle thread tail) (prefillSteps params thread)=final ∧
      final.pc=18 ∧ final.status=.running ∧ final.query=(if producerFlag params thread then 580 else 0) ∧
      final.registers=(Witness.prefillStart params thread).registers:=by
  cases producer : producerFlag params thread
  · have actual:=Witness.consumer_prefill_forward params profile thread tail producer
    have candidate : ∃ final,runState params profile thread tail 9=final ∧ final.pc=18 ∧ final.status=.running ∧
        final.query=0 ∧ final.registers=(Witness.prefillStart params thread).registers:=
      ⟨Witness.prefillStart params thread,actual.1,actual.2.2.1,actual.2.2.2.1,actual.2.2.2.2,rfl⟩
    simpa only [alternativeThreadOracle,prefillSteps,producer,Bool.false_eq_true,↓reduceIte] using candidate
  · obtain ⟨final,executed,data,pc,running,query,registers⟩:=
      alternative_producer_prefill_exists profile initial a b pre thread producer tail
    have candidate : ∃ final,runState params profile thread (alternativePrefillOracle tail) 18=final ∧
        final.pc=18 ∧ final.status=.running ∧ final.query=580 ∧
        final.registers=(Witness.prefillStart params thread).registers:=⟨final,executed,pc,running,query,registers⟩
    simpa only [alternativeThreadOracle,prefillSteps,producer,↓reduceIte] using candidate

theorem alternative_thread_tail (thread : ThreadCoord (geometry params)) (tail : Oracle) (query : Nat) :
    alternativeThreadOracle thread tail ((if producerFlag params thread then 580 else 0)+query)=tail query:=by
  cases producer : producerFlag params thread
  · simp [alternativeThreadOracle,producer]
  · simpa only [alternativeThreadOracle,producer,↓reduceIte] using alternative_prefill_tail tail query

#print axioms alternative_prefill_transfer_exists
#print axioms alternative_producer_prefill_exists
#print axioms alternative_thread_prefill_exists
#print axioms alternative_thread_tail
end HopperMatmul.DescriptorBootstrap
