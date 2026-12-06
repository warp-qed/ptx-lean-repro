import Kernels.HopperMatmulParam.SourceArrivalOutputProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def refillGeneration? (tripCount : BitVec 32) (iteration : SourceIteration) : Option Nat :=
  if refillFlag iteration.1 tripCount then some (iteration.1.toNat+2) else none

/-- Exact refill generations of the actual source loop, conditional only on
bounds for the loaded word. These bounds are not added to the kernel Pre or
Consistent. Unsigned t+2 wrap is excluded explicitly, not silently ignored. -/
theorem SourceIterationTrace.refill_generations
    {tripCount counter : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount counter log)
    (range : tripCount.toNat≤2^27) (before : counter.toNat<tripCount.toNat) :
    log.filterMap (refillGeneration? tripCount)=
      List.range' (counter.toNat+2) (tripCount.toNat-(counter.toNat+2)) := by
  induction trace with
  | finish counter instruction exit=>
    have last:=loop_finishes_nat counter tripCount before exit
    have inactive : refillFlag counter tripCount=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have more:=(refill_continues_nat counter tripCount range before).mp yes
      omega
    have zero : tripCount.toNat-(counter.toNat+2)=0 := by omega
    simp [refillGeneration?,inactive,zero]
  | advance counter instruction again rest ih=>
    have nextBefore:=(loop_flag_nat counter tripCount).mp again
    have tail:=ih nextBefore
    have next:=next_counter_nat counter tripCount before
    cases active : refillFlag counter tripCount
    · have notMore : ¬counter.toNat+2<tripCount.toNat := by
        intro more
        have yes:=(refill_continues_nat counter tripCount range before).mpr more
        rw [active] at yes
        cases yes
      have zero : tripCount.toNat-(counter.toNat+2)=0 := by omega
      have tailZero : tripCount.toNat-((nextCounter counter).toNat+2)=0 := by omega
      simp [List.filterMap_cons,refillGeneration?,active,tail,zero,tailZero]
    · have more:=(refill_continues_nat counter tripCount range before).mp active
      have split : tripCount.toNat-(counter.toNat+2)=
          (tripCount.toNat-((nextCounter counter).toNat+2))+1 := by omega
      rw [split,List.range'_succ]
      simp only [List.filterMap_cons,refillGeneration?,active,ite_true]
      rw [tail,next]

/-- Proof annotation attaches the generated tile number to the original
point and record; erasing annotations returns the actual source arrivals. -/
def generationArrivalLog (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) :
    List (Nat×(ProgramPoint×MBarrierRecord)) :=
  [(0,sourceArrivalAt p thread 0 13),(1,sourceArrivalAt p thread 1 16)]++
    log.filterMap (fun iteration=>
      if refillFlag iteration.1 tripCount then
        some (iteration.1.toNat+2,sourceArrivalAt p thread (stageIndex iteration.1) iteration.2)
      else none)

theorem generation_arrival_log_erasure (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) :
    (generationArrivalLog p thread tripCount log).map Prod.snd=
      [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16]++
        log.flatMap (refillArrivalLog p thread tripCount true) := by
  unfold generationArrivalLog
  simp only [List.map_append,List.map_cons,List.map_nil,Prod.snd]
  congr 1
  induction log with
  | nil=>rfl
  | cons iteration rest ih=>
    cases flag : refillFlag iteration.1 tripCount <;>
      simp [List.filterMap_cons,refillArrivalLog,flag,ih]

theorem generation_arrival_log_generations (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) :
    (generationArrivalLog p thread tripCount log).map Prod.fst=
      [0,1]++log.filterMap (refillGeneration? tripCount) := by
  unfold generationArrivalLog
  simp only [List.map_append,List.map_cons,List.map_nil,Prod.fst]
  congr 1
  induction log with
  | nil=>rfl
  | cons iteration rest ih=>
    cases flag : refillFlag iteration.1 tripCount <;>
      simp [List.filterMap_cons,refillGeneration?,flag,ih]

/-- Prefill plus guarded refill generate precisely tiles 0,...,T-1 for a
bounded loaded T>=2. This is source control/data provenance; the relation of
these tiles to the serialized barrier phases is still proved separately. -/
theorem generation_arrival_log_exact (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration)
    (trace : SourceIterationTrace tripCount 0 log)
    (positive : 2≤tripCount.toNat) (range : tripCount.toNat≤2^27) :
    (generationArrivalLog p thread tripCount log).map Prod.fst=List.range' 0 tripCount.toNat := by
  rw [generation_arrival_log_generations,trace.refill_generations range (by change 0<tripCount.toNat;omega)]
  change [0,1]++List.range' 2 (tripCount.toNat-2)=List.range' 0 tripCount.toNat
  have split : tripCount.toNat=(tripCount.toNat-2)+1+1 := by omega
  conv_rhs=>rw [split,List.range'_succ,List.range'_succ]
  rfl


/-- The annotation is tied to the actual completed producer snapshot and
erases to its real emitted arrival sequence. Loaded-input bounds remain
explicit local obligations, rather than new global acceptance assumptions. -/
theorem RawExecutionSnapshot.source_generation_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (producer : producerFlag p thread=true)
    (positive : 2≤snapshot.entry.tripCount.toNat)
    (range : snapshot.entry.tripCount.toNat≤2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (generationArrivalLog p thread snapshot.entry.tripCount log).map Prod.fst=
        List.range' 0 snapshot.entry.tripCount.toNat ∧
      (generationArrivalLog p thread snapshot.entry.tripCount log).map Prod.snd=
        sourceArrivals snapshot.output.final.events := by
  obtain ⟨log,trace,arrivals⟩:=snapshot.source_arrival_log matrixA matrixB pre complete
  refine ⟨log,trace,generation_arrival_log_exact p thread _ log trace positive range,?_⟩
  rw [generation_arrival_log_erasure,arrivals,producer]
  rfl

#print axioms RawExecutionSnapshot.source_generation_log

#print axioms SourceIterationTrace.refill_generations
#print axioms generation_arrival_log_erasure
#print axioms generation_arrival_log_generations
#print axioms generation_arrival_log_exact
end HopperMatmulParam
