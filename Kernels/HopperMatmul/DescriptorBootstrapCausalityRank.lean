import Kernels.HopperMatmul.DescriptorBootstrapMBarrierProtocolProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Proof-only ranking of this candidate's actual source edges. It admits no
execution, adds no ordering edge and is not used by the PTX interpreter. -/
abbrev DiagnosticRank:=Nat×Nat×Nat

def DiagnosticRankBefore (first last : DiagnosticRank) : Prop:=
  first.1<last.1 ∨ first.1=last.1 ∧
    (first.2.1<last.2.1 ∨ first.2.1=last.2.1 ∧ first.2.2<last.2.2)

theorem diagnosticRank_irreflexive (rank : DiagnosticRank) : ¬DiagnosticRankBefore rank rank:=by
  simp only [DiagnosticRankBefore];omega

theorem diagnosticRank_transitive (first middle last : DiagnosticRank)
    (left : DiagnosticRankBefore first middle) (right : DiagnosticRankBefore middle last) :
    DiagnosticRankBefore first last:=by
  simp only [DiagnosticRankBefore] at *
  omega

/-- Aligns actual producer/consumer source counters at their common CTA
invocations. It is a mathematical source measure, not an execution schedule. -/
def diagnosticNormalizedClock (thread : ThreadId) (instruction : Nat) : Nat:=
  if thread=(geometry params).threadId (coord params 0) then instruction
  else if instruction<8 then instruction else if instruction<10 then instruction+3 else instruction+9

theorem diagnosticNormalizedClock_strict (thread : ThreadId) (first last : Nat) (before : first<last) :
    diagnosticNormalizedClock thread first<diagnosticNormalizedClock thread last:=by
  unfold diagnosticNormalizedClock
  split_ifs <;> omega

theorem diagnosticNormalizedClock_ge (thread : ThreadId) (instruction : Nat) :
    instruction≤diagnosticNormalizedClock thread instruction:=by
  unfold diagnosticNormalizedClock
  split_ifs <;> omega

theorem diagnostic_producer_id (thread : ThreadCoord (geometry params)) :
    (geometry params).threadId thread=(geometry params).threadId (coord params 0) ↔ producerFlag params thread=true:=by
  constructor
  · intro same
    have coordinate:=(geometry params).threadId_injective same
    rw [coordinate]
    decide
  · intro producer
    rw [producer_coord_zero params thread producer]

theorem diagnosticNormalizedClock_thread (thread : ThreadCoord (geometry params)) (instruction : Nat) :
    diagnosticNormalizedClock ((geometry params).threadId thread) instruction=
      if producerFlag params thread then instruction
      else if instruction<8 then instruction else if instruction<10 then instruction+3 else instruction+9:=by
  unfold diagnosticNormalizedClock
  simp only [diagnostic_producer_id]

def diagnosticEventScore (event : Event SymbolicByte) : DiagnosticRank:=
  match event.origin with
  | .program point=>(diagnosticNormalizedClock point.thread point.instruction,1,point.phase)
  | .asynchronous issuer instruction _ _=>(diagnosticNormalizedClock issuer instruction,2,0)
  | .observer ..=>(1001,0,0)
  | .boundary _=>match event.kind with | .boundary .kernelStart=>(0,0,0) | _=>(1000,0,0)

noncomputable def diagnosticGraphScore (graph : ExecutionGraph SymbolicByte) (id : Nat) : DiagnosticRank:=
  match graph.event? id with | some event=>diagnosticEventScore event | none=>(0,0,0)

/-- Lexicographic clocks dominate arbitrary program subevent phases, so no
extra phase bound or sequential-thread assumption is needed for actual PO. -/
theorem diagnostic_program_score_before (first last : ProgramPoint) (before : first.before last) :
    DiagnosticRankBefore
      (diagnosticNormalizedClock first.thread first.instruction,1,first.phase)
      (diagnosticNormalizedClock last.thread last.instruction,1,last.phase):=by
  rcases before with ⟨sameThread,clock | ⟨sameClock,phase⟩⟩
  · apply Or.inl
    rw [sameThread]
    exact diagnosticNormalizedClock_strict last.thread first.instruction last.instruction clock
  · exact Or.inr ⟨by rw [sameThread,sameClock],Or.inr ⟨rfl,phase⟩⟩

theorem diagnostic_program_to_async_score (point : ProgramPoint) (issuer : ThreadId) (instruction : Nat)
    (thread : point.thread=issuer) (clock : point.instruction=instruction) :
    DiagnosticRankBefore
      (diagnosticNormalizedClock point.thread point.instruction,1,point.phase)
      (diagnosticNormalizedClock issuer instruction,2,0):=by
  exact Or.inr ⟨by rw [thread,clock],Or.inl (by change (1:Nat)<2;omega)⟩

theorem diagnostic_wait_normalized_clock (thread : ThreadCoord (geometry params)) (stage : Fin 2) :
    diagnosticNormalizedClock ((geometry params).threadId thread) (waitClock thread stage)=33+25*stage.val:=by
  rw [diagnosticNormalizedClock_thread]
  cases flag : producerFlag params thread
  · have clock : waitClock thread stage=24+25*stage.val:=by simp [waitClock,prefillSteps,flag]
    simp only [flag,Bool.false_eq_true,reduceIte,clock,
      show ¬(24+25*stage.val<8) from by omega,show ¬(24+25*stage.val<10) from by omega]
    omega
  · simp [flag,waitClock,prefillSteps]

#print axioms diagnosticRank_irreflexive
#print axioms diagnosticRank_transitive
#print axioms diagnosticNormalizedClock_strict
#print axioms diagnosticNormalizedClock_ge
#print axioms diagnostic_producer_id
#print axioms diagnosticNormalizedClock_thread
#print axioms diagnostic_program_score_before
#print axioms diagnostic_program_to_async_score
#print axioms diagnostic_wait_normalized_clock
end HopperMatmul.DescriptorBootstrap
