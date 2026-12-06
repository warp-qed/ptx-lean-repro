import Kernels.HopperMatmulParam.SourceArrivalEntryProof
import Kernels.HopperMatmulParam.LoopArithmeticProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Each item retains an actual loop counter and the dynamic instruction of
its refill dispatch. This log records all iterations, including those whose
source guard emits no arrive. -/
abbrev SourceIteration := BitVec 32×Nat

def refillArrivalLog (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (producer : Bool) (iteration : SourceIteration) :
    List (ProgramPoint×MBarrierRecord) :=
  if refillFlag iteration.1 tripCount && producer then
    [sourceArrivalAt p thread (stageIndex iteration.1) iteration.2]
  else []

/-- Evidence about the source's actual loop tests. This is a proof relation,
never part of execution admission or CandidateConstraints. -/
inductive SourceIterationTrace (tripCount : BitVec 32) :
    BitVec 32 → List SourceIteration → Prop where
  | finish (counter : BitVec 32) (instruction : Nat) (exit : loopFlag counter tripCount=false) :
      SourceIterationTrace tripCount counter [(counter,instruction)]
  | advance (counter : BitVec 32) (instruction : Nat) (again : loopFlag counter tripCount=true)
      {tail : List SourceIteration} (rest : SourceIterationTrace tripCount (nextCounter counter) tail) :
      SourceIterationTrace tripCount counter ((counter,instruction)::tail)

theorem source_arrivals_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    sourceArrivals (refillDispatch counter tripCount producer state).events=
      sourceArrivals state.events := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]

theorem RefillData.source_arrivals {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) :
    sourceArrivals final.events=sourceArrivals entry.events++
      refillArrivalLog p thread tripCount producer
        (counter,(refillDispatch counter tripCount producer entry).instruction) := by
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [source_arrivals_after_tma p initial thread O _ _ _ dataB.evaluation,
      source_arrivals_after_tma p initial thread O _ _ _ dataA.evaluation,
      firstEq,source_arrivals_expect,source_arrivals_refill_dispatch]
    simp [refillArrivalLog,active]
  · rw [finalEq,source_arrivals_refill_dispatch]
    simp [refillArrivalLog,inactive]

theorem IterationSnapshot.source_arrivals {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    sourceArrivals snapshot.final.events=sourceArrivals entry.events++
      refillArrivalLog p thread tripCount producer
        (counter,(refillDispatch counter tripCount producer snapshot.computed.final).instruction) := by
  have events : snapshot.final.events=snapshot.refilled.events := by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [events,snapshot.refillData.source_arrivals,snapshot.computed.source_arrivals]

/-- Exact ordered arrival log of every iteration of the actual finite
source trace. No fixed trip count, polling bound, expected Oracle or target
phase is used. -/
theorem LoopTrace.source_arrival_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    ∃ log : List SourceIteration,SourceIterationTrace tripCount counter log ∧
      sourceArrivals final.events=sourceArrivals entry.events++
        log.flatMap (refillArrivalLog p thread tripCount producer) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=(refillDispatch counter tripCount producer snapshot.computed.final).instruction
    exact ⟨[(counter,instruction)],.finish counter instruction exit,by
      simpa [instruction] using snapshot.source_arrivals⟩
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,events⟩:=ih
    let instruction:=(refillDispatch counter tripCount producer snapshot.computed.final).instruction
    refine ⟨(counter,instruction)::log,.advance counter instruction again tests,?_⟩
    rw [events,snapshot.source_arrivals]
    simp only [List.flatMap_cons,List.append_assoc]
    rfl

/-- With a positive loaded trip count, actual source tests enumerate every
counter exactly once. The premise concerns the loaded word; identifying it
with Pre's intended T remains a separate memory/parameter obligation. -/
theorem SourceIterationTrace.length {tripCount counter : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount counter log)
    (before : counter.toNat<tripCount.toNat) :
    log.length=tripCount.toNat-counter.toNat := by
  induction trace with
  | finish counter instruction exit=>
    have last:=loop_finishes_nat counter tripCount before exit
    simp only [List.length_singleton]
    omega
  | advance counter instruction again rest ih=>
    have nextBefore:=(loop_flag_nat counter tripCount).mp again
    have count:=ih nextBefore
    have next:=next_counter_nat counter tripCount before
    simp only [List.length_cons]
    omega

theorem SourceIterationTrace.counter_at {tripCount counter : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount counter log)
    (before : counter.toNat<tripCount.toNat) :
    ∀ i (bound : i<log.length),(log[i]'bound).1.toNat=counter.toNat+i := by
  induction trace with
  | finish counter instruction exit=>
    intro i bound
    have zero : i=0 := by simpa using bound
    subst i
    rfl
  | advance counter instruction again rest ih=>
    intro i bound
    cases i with
    | zero=>rfl
    | succ i=>
      have nextBefore:=(loop_flag_nat counter tripCount).mp again
      have next:=next_counter_nat counter tripCount before
      have tailBound : i<_ := Nat.lt_of_succ_lt_succ bound
      have entryValue:=ih nextBefore i tailBound
      simpa only [List.getElem_cons_succ] using
        (entryValue.trans (by rw [next];omega))

#print axioms source_arrivals_refill_dispatch
#print axioms RefillData.source_arrivals
#print axioms IterationSnapshot.source_arrivals
#print axioms LoopTrace.source_arrival_log
#print axioms SourceIterationTrace.length
#print axioms SourceIterationTrace.counter_at
end HopperMatmulParam
