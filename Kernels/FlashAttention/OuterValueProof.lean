
import Kernels.FlashAttention.KeyValueProof
namespace FlashAttention.Online
open PTX.Model

def OnlineInvariant (s : MachineState) (scores values : Nat → ℝ) (count : Nat) : Prop :=
  ∃ maximum : ℝ,
    s.registers 24=some (.real .f32 maximum) ∧
    s.registers 25=some (.real .f32 (FlashAttention.normalizer scores count maximum)) ∧
    s.registers 26=some (.real .f32 (FlashAttention.numerator scores values count maximum))

def OnlinePreserved (r : Register) : Prop :=
  r≠0 ∧ r≠24 ∧ r≠25 ∧ r≠26 ∧ r≠32 ∧ r≠33 ∧ r≠34 ∧ r≠35

theorem first_guard_register_frame (s : MachineState) (j : BitVec 32)
    (r : Register) (hr : r≠0) :
    (firstGuarded s j).registers r=s.registers r := by
  unfold firstGuarded
  split <;> simp [firstCompared,MachineState.write,MachineState.advance,PTX.put,hr]

theorem first_update_register_frame (s : MachineState) (score value : ℝ)
    (r : Register) (h24 : r≠24) (h25 : r≠25) (h26 : r≠26) :
    (firstPrefix s score value 3).registers r=s.registers r := by
  simp [firstPrefix,firstDst,MachineState.write,MachineState.advance,PTX.put,h24,h25,h26]

theorem general_update_register_frame (s : MachineState) (maximum normalizer numerator score value : ℝ)
    (r : Register) (h24 : r≠24) (h25 : r≠25) (h26 : r≠26)
    (h32 : r≠32) (h33 : r≠33) (h34 : r≠34) (h35 : r≠35) :
    (generalPrefix s maximum normalizer numerator score value 10).registers r=s.registers r := by
  simp [generalPrefix,generalDst,MachineState.write,MachineState.advance,PTX.put,h24,h25,h26,h32,h33,h34,h35]

theorem key_zero_at (j : Nat) (hj : j<2^32) :
    keyZero (BitVec.ofNat 32 j)=decide (j=0) := by
  by_cases zero : j=0
  · subst j;rfl
  · have hword : BitVec.ofNat 32 j≠(0 : BitVec 32) := by
      intro equal
      have hh:=congrArg BitVec.toNat equal
      have hjn : j<4294967296:=hj
      have hz : j=0:=by simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hjn] using hh
      exact zero hz
    simp [keyZero,integerCompare,zero]
    exact hword

def updateSteps (j : Nat) : Nat:=if j=0 then 3 else 10

/-- Execute the actual first-key or general-key source path. At key zero,
no prior maximum/normalizer/numerator value is required. -/
theorem run_online_update {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (scores values : Nat → ℝ) (j : Nat) (bound : j<2^32)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=52) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hscore : s.registers 30=some (.real .f32 (scores j)))
    (hvalue : s.registers 31=some (.real .f32 (values j)))
    (old : j=0 ∨ OnlineInvariant s scores values j) :
    ∃ next : MachineState,
      runState (initial:=initial) p profile thread O (current+2+updateSteps j)=next ∧
      next.pc=67 ∧ next.status=.running ∧
      OnlineInvariant next scores values (j+1) ∧
      ∀ r : Register,OnlinePreserved r → next.registers r=s.registers r := by
  let guard:=firstGuarded s (BitVec.ofNat 32 j)
  have hguard:=first_guard_of_prefix (initial:=initial) p profile thread O s (BitVec.ofNat 32 j)
    current hpc hs hj hcurrent
  have hgs : guard.status=.running := by
    unfold guard firstGuarded
    split <;> simpa only [firstCompared,MachineState.write,MachineState.advance] using hs
  have hscoreG : guard.registers 30=some (.real .f32 (scores j)) :=
    (first_guard_register_frame s _ 30 (by decide)).trans hscore
  have hvalueG : guard.registers 31=some (.real .f32 (values j)) :=
    (first_guard_register_frame s _ 31 (by decide)).trans hvalue
  by_cases zero : j=0
  · subst j
    have hgp : guard.pc=64 := by
      simp [guard,firstGuarded,key_zero_at 0 (by decide),firstCompared,MachineState.write,MachineState.advance]
    let next:=firstPrefix guard (scores 0) (values 0) 3
    have hrun:=first_run_of_branch (initial:=initial) p profile thread O guard (scores 0) (values 0)
      (current+2) hgp hgs hscoreG hvalueG hguard 3 (by omega)
    have frame:=first_prefix_frame guard (scores 0) (values 0) 3 (by omega)
    refine ⟨next,?_,?_,frame.2.1.trans hgs,?_,?_⟩
    · simpa [updateSteps] using hrun
    · change guard.pc+3=67
      omega
    · exact ⟨scores 0,first_registers_online guard scores values⟩
    · intro r preserved
      obtain ⟨h0,h24,h25,h26,h32,h33,h34,h35⟩:=preserved
      exact (first_update_register_frame guard (scores 0) (values 0) r h24 h25 h26).trans
        (first_guard_register_frame s _ r h0)
  · have hz : keyZero (BitVec.ofNat 32 j)=false := by
      rw [key_zero_at j bound];simp [zero]
    have hgp : guard.pc=54 := by
      simp [guard,firstGuarded,hz,firstCompared,MachineState.write,MachineState.advance,hpc]
    obtain ⟨maximum,hm,hl,ho⟩:=old.resolve_left zero
    have hmg : guard.registers 24=some (.real .f32 maximum) :=
      (first_guard_register_frame s _ 24 (by decide)).trans hm
    have hlg : guard.registers 25=some (.real .f32 (FlashAttention.normalizer scores j maximum)) :=
      (first_guard_register_frame s _ 25 (by decide)).trans hl
    have hog : guard.registers 26=some (.real .f32 (FlashAttention.numerator scores values j maximum)) :=
      (first_guard_register_frame s _ 26 (by decide)).trans ho
    let next:=generalPrefix guard maximum (FlashAttention.normalizer scores j maximum)
      (FlashAttention.numerator scores values j maximum) (scores j) (values j) 10
    have hrun:=general_run_of_branch (initial:=initial) p profile thread O guard maximum
      (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
      (scores j) (values j) (current+2) hgp hgs hmg hlg hog hscoreG hvalueG hguard 10 (by omega)
    have frame:=general_prefix_frame guard maximum
      (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
      (scores j) (values j) 10 (by omega)
    refine ⟨next,?_,?_,frame.2.1.trans hgs,?_,?_⟩
    · simpa only [updateSteps,ite_eq_right zero] using hrun
    · exact frame.1
    · exact ⟨max maximum (scores j),general_registers_online guard scores values j maximum⟩
    · intro r preserved
      obtain ⟨h0,h24,h25,h26,h32,h33,h34,h35⟩:=preserved
      exact (general_update_register_frame guard maximum
        (FlashAttention.normalizer scores j maximum) (FlashAttention.numerator scores values j maximum)
        (scores j) (values j) r h24 h25 h26 h32 h33 h34 h35).trans
        (first_guard_register_frame s _ r h0)

#print axioms first_guard_register_frame
#print axioms first_update_register_frame
#print axioms general_update_register_frame
#print axioms key_zero_at
#print axioms run_online_update
end FlashAttention.Online
