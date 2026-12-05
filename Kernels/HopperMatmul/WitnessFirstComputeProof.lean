import Kernels.HopperMatmul.WitnessComputeRunProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Construct the actual initialization followed by the first actual compute
block for every original Pre and every participating source thread. The
chosen ordinary WGMMA values are not asserted to satisfy the global matrix
protocol here. This is an execution prefix, not a Complete/Consistent witness. -/
theorem original_pre_first_compute_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) :
    let O:=prefillThreadOracle p thread (initialPrefillPayload p initial)
      (computeOracle aValues bValues result tail)
    ∃ (entry : MachineState) (snapshot : ComputeSnapshot p thread O 0 entry),
      runState p profile thread O (prefillSteps p thread+6)=entry ∧
      snapshot.polls=2 ∧ snapshot.steps=19 ∧
      runState p profile thread O (prefillSteps p thread+25)=snapshot.final ∧
      snapshot.final.pc=43 ∧ snapshot.final.status=.running ∧
      snapshot.final.query=(if producerFlag p thread then 2308 else 0)+14 ∧
      snapshot.data.a.values=aValues ∧ (fun i=>(snapshot.data.b i).2)=bValues ∧
      snapshot.data.accumulator=(fun _=>0) ∧ snapshot.data.result=result ∧ snapshot.data.accumulate=true:=by
  dsimp only
  let payload:=initialPrefillPayload p initial
  let suffix:=computeOracle aValues bValues result tail
  let O:=prefillThreadOracle p thread payload suffix
  obtain ⟨prefill,entry,prefillRun,entryRun,prefillData,pc,running,query,counter,accumulators,parameters⟩:=
    actual_initialization_to_loop p profile initial a b pre thread suffix
  have atQuery (offset : Nat) : O (entry.query+offset)=suffix offset:=by
    rw [query]
    exact prefill_thread_oracle_tail p thread payload suffix offset
  have waitAnswer : O entry.query=.scalar (.predicate true):=by
    simpa only [Nat.add_zero,suffix,compute_oracle_wait] using atQuery 0
  have aAnswers : ∀ i : Fin 8,O (entry.query+1+i.val)=.scalar (.real .f16 (aValues i)):=by
    intro i
    simpa only [←Nat.add_assoc,suffix,compute_oracle_a] using atQuery (1+i.val)
  have bAnswers : ∀ i : Fin 1,O (entry.query+9+i.val)=.scalar (.real .f16 (bValues i)):=by
    intro i
    have unique : i=0:=Subsingleton.elim _ _
    subst i
    simpa only [Fin.val_zero,Nat.add_zero,suffix,compute_oracle_b] using atQuery 9
  have dAnswers : ∀ i : Fin 4,O (entry.query+10+i.val)=.scalar (.real .f32 (result i)):=by
    intro i
    simpa only [←Nat.add_assoc,suffix,compute_oracle_result] using atQuery (10+i.val)
  obtain ⟨snapshot,polls,steps,executed,finalPC,finalRunning,finalQuery,aValue,bValue,cValue,dValue,accumulate⟩:=
    actual_compute_forward p profile thread O 0 entry (prefillSteps p thread+6)
      aValues bValues (fun _=>0) result entryRun pc running counter accumulators
      waitAnswer aAnswers bAnswers dAnswers
  refine ⟨entry,snapshot,entryRun,polls,steps,?_,finalPC,finalRunning,?_,aValue,bValue,cValue,dValue,accumulate⟩
  · simpa only [Nat.add_assoc] using executed
  · exact finalQuery.trans (congrArg (fun value=>value+14) query)

#print axioms original_pre_first_compute_exists
end HopperMatmul.Witness
