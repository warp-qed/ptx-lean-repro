import Kernels.HopperMatmul.DescriptorBootstrapMBarrierArrivalProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual per-object record sequence required by this fixed diagnostic:
init; original expect2304+arrive1; own A2240/B64 completions;128 successful
parity0 primary waits. Graph membership/coverage remains a separate obligation. -/
def diagnosticBarrierOperation (index : Nat) : MBarrierOperation:=
  if index=0 then .initialize .v0 1
  else if index=1 then .update (.arrive 1 false 2304 false) none
  else if index=2 then .update (.completeTx 2240) none
  else if index=3 then .update (.completeTx 64) none
  else .wait ⟨.primary,.parity 0,true,none⟩

def diagnosticBarrierCounts (primary pending : Nat) (transactions : Int) : MBarrierCounts:=
  ⟨.v0,primary,primary,1,pending,transactions,false,0⟩

def diagnosticBarrierLife (index : Nat) : MBarrierLife:=
  if index=0 then .initial
  else if index=1 then ⟨0,some (diagnosticBarrierCounts 0 1 0),fun _=>none⟩
  else if index=2 then ⟨0,some (diagnosticBarrierCounts 0 0 2304),fun _=>none⟩
  else if index=3 then ⟨0,some (diagnosticBarrierCounts 0 0 64),fun _=>none⟩
  else ⟨0,some (diagnosticBarrierCounts 1 1 0),PTX.put (fun _=>none) 0 (some (false,0))⟩

theorem diagnosticBarrierLife_transition (index : Nat) :
    (diagnosticBarrierLife index).apply 0 (diagnosticBarrierOperation index)=
      .ok (diagnosticBarrierLife (index+1)):=by
  rcases Nat.eq_zero_or_pos index with zero | positive
  · subst index;rfl
  rcases Nat.eq_or_lt_of_le positive with one | later
  · subst index;rfl
  rcases Nat.eq_or_lt_of_le later with two | later
  · subst index;rfl
  rcases Nat.eq_or_lt_of_le later with three | later
  · subst index;rfl
  have n0 : index≠0:=by omega
  have n1 : index≠1:=by omega
  have n2 : index≠2:=by omega
  have n3 : index≠3:=by omega
  have s0 : index+1≠0:=by omega
  have s1 : index+1≠1:=by omega
  have s2 : index+1≠2:=by omega
  have s3 : index+1≠3:=by omega
  simp only [diagnosticBarrierLife,diagnosticBarrierOperation,n0,n1,n2,n3,s0,s1,s2,s3,reduceIte]
  rfl

theorem diagnosticBarrierLife_initial : diagnosticBarrierLife 0=MBarrierLife.initial:=rfl

/-- The only arrival occurs in primary phase0, so the original phase-reuse
premise cannot be met. This does not supply graph/event coverage. -/
theorem diagnosticBarrierLife_arrival_primary_zero (index : Nat)
    (count tx : Nat) (drop noComplete : Bool) (token : Option (BitVec 64)) (state : MBarrierCounts)
    (arrival : diagnosticBarrierOperation index=.update (.arrive count drop tx noComplete) token)
    (active : (diagnosticBarrierLife index).active=some state) : state.primary=0:=by
  by_cases zero : index=0
  · simp [diagnosticBarrierOperation,zero] at arrival
  by_cases one : index=1
  · subst index
    have same:=Option.some.inj active
    rw [←same]
    rfl
  by_cases two : index=2
  · simp [diagnosticBarrierOperation,zero,one,two] at arrival
  by_cases three : index=3
  · simp [diagnosticBarrierOperation,zero,one,two,three] at arrival
  simp [diagnosticBarrierOperation,zero,one,two,three] at arrival

#print axioms diagnosticBarrierLife_transition
#print axioms diagnosticBarrierLife_initial
#print axioms diagnosticBarrierLife_arrival_primary_zero
end HopperMatmul.DescriptorBootstrap
