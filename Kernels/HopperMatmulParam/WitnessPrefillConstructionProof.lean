import Kernels.HopperMatmulParam.WitnessPrefillRunProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem initial_prefill_transfer_exists
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (payload : PrefillPayload) (two : ∀ stage role element,(payload stage role element).size=2)
    (tail : Oracle) (stage role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (query : state.query=prefillDataQuery stage role) :
    ∃ next,TmaTransfer p initial thread (prefillOracle payload tail) (initialTmaSpec stage role) state next ∧
      next.query=prefillDataQuery stage role+roleElementCount role:=by
  obtain ⟨next,data,nextQuery⟩:=initial_original_tma_exists p initial a b pre thread state
    (prefillOracle payload tail) stage role register
    (payload stage role) (two stage role) (by
      intro element
      rw [query]
      exact prefill_oracle_element payload tail stage role element)
  exact ⟨next,data,by simpa only [query] using nextQuery⟩

/-- Construct all four initial copies and their real source execution, without
assuming Complete, Consistent or any visibility/phase result. The arbitrary
suffix remains available for the actual loop. -/
theorem producer_prefill_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (producer : producerFlag p thread=true)
    (payload : PrefillPayload) (two : ∀ stage role element,(payload stage role element).size=2)
    (tail : Oracle) :
    ∃ final,runState p profile initial thread (prefillOracle payload tail) 18=final ∧
      PrefillData p initial thread (prefillOracle payload tail)
        (prefillEntry p thread (runState p profile initial thread (prefillOracle payload tail) 4)) final ∧
      final.pc=18 ∧ final.status=.running ∧ final.query=2304 ∧
      final.registers=(prefillStart p thread).registers:=by
  let entry:=prefillStart p thread
  have frame:=prefill_dispatch_frame p thread
  have maps : ∀ role : Fin 2,entry.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))):=by
    intro role
    fin_cases role
    · simpa [entry] using frame.2.2.2.2.1
    · simpa [entry] using frame.2.2.2.2.2.1
  have q0 : (expectResult p thread 0 entry).query=prefillDataQuery 0 0:=frame.2.2.1
  obtain ⟨a0,dataA0,qA0⟩:=initial_prefill_transfer_exists p initial a b pre thread
    (expectResult p thread 0 entry) payload two tail 0 0 (maps 0) q0
  have a0Registers : a0.registers=entry.registers:=dataA0.registers
  have qB0 : a0.query=prefillDataQuery 0 1:=by
    simpa [prefillDataQuery,roleElementCount] using qA0
  obtain ⟨b0,dataB0,qB0Next⟩:=initial_prefill_transfer_exists p initial a b pre thread a0
    payload two tail 0 1 ((congrFun a0Registers 21).trans (maps 1)) qB0
  have b0Registers : b0.registers=entry.registers:=dataB0.registers.trans a0Registers
  have qA1 : (expectResult p thread 1 b0).query=prefillDataQuery 1 0:=by
    simpa only [expectResult,MachineState.advance] using
      (show b0.query=prefillDataQuery 1 0 from by
        simpa [prefillDataQuery,roleElementCount] using qB0Next)
  obtain ⟨a1,dataA1,qA1Next⟩:=initial_prefill_transfer_exists p initial a b pre thread
    (expectResult p thread 1 b0) payload two tail 1 0
    ((congrFun b0Registers 20).trans (maps 0)) qA1
  have a1Registers : a1.registers=entry.registers:=dataA1.registers.trans b0Registers
  have qB1 : a1.query=prefillDataQuery 1 1:=by
    simpa [prefillDataQuery,roleElementCount] using qA1Next
  obtain ⟨final,dataB1,lastQuery⟩:=initial_prefill_transfer_exists p initial a b pre thread a1
    payload two tail 1 1 ((congrFun a1Registers 21).trans (maps 1)) qB1
  have actual:=producer_prefill_forward p profile initial a b pre thread (prefillOracle payload tail) producer
    a0 b0 a1 final dataA0 dataB0 dataA1 dataB1
  exact ⟨final,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1,
    by simpa [prefillDataQuery,roleElementCount] using lastQuery,actual.2.2.2.2⟩

/-- Only the producer issues the four prefill copies; consumers start their
loop Oracle at0. Fixed host parameters are read directly in both roles. -/
def prefillThreadOracle (p : Params) (thread : ThreadCoord (geometry p))
    (payload : PrefillPayload) (tail : Oracle) : Oracle:=
  if producerFlag p thread then prefillOracle payload tail else tail

theorem actual_prefill_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (payload : PrefillPayload) (two : ∀ stage role element,(payload stage role element).size=2)
    (tail : Oracle) :
    ∃ final,runState p profile initial thread (prefillThreadOracle p thread payload tail)
        (prefillSteps p thread)=final ∧
      PrefillData p initial thread (prefillThreadOracle p thread payload tail)
        (prefillEntry p thread (runState p profile initial thread (prefillThreadOracle p thread payload tail) 4)) final ∧
      final.pc=18 ∧ final.status=.running ∧
      final.query=(if producerFlag p thread then 2304 else 0) ∧
      final.registers=(prefillStart p thread).registers:=by
  cases producer : producerFlag p thread
  · have forward:=consumer_prefill_forward p profile initial a b pre thread tail producer
    have actual : ∃ final,runState p profile initial thread tail 9=final ∧
        PrefillData p initial thread tail (prefillEntry p thread (runState p profile initial thread tail 4)) final ∧
        final.pc=18 ∧ final.status=.running ∧ final.query=0 ∧
        final.registers=(prefillStart p thread).registers:=
      ⟨prefillStart p thread,forward.1,forward.2.1,forward.2.2.1,
        forward.2.2.2.1,forward.2.2.2.2,rfl⟩
    simpa only [prefillThreadOracle,prefillSteps,producer,Bool.false_eq_true,↓reduceIte] using actual
  · have actual:=producer_prefill_exists p profile initial a b pre thread producer payload two tail
    simpa only [prefillThreadOracle,prefillSteps,producer,↓reduceIte] using actual

#print axioms initial_prefill_transfer_exists
#print axioms producer_prefill_exists
#print axioms actual_prefill_exists
end HopperMatmulParam.Witness
