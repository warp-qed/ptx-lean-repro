import Kernels.MoEExperts.GuardProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def loopInactive (k : BitVec 32) (j : Nat) : Bool :=
  integerCompare .ge false (BitVec.ofNat 32 j) k
def loopCompared (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  s.advance.write 3 (.predicate (loopInactive k j))
def loopGuarded (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  if loopInactive k j then {(loopCompared s k j).advance with pc:=47}
  else (loopCompared s k j).advance

def tailDst (i : Fin 4) : Register :=
  match i.val with | 0=>100 | 1=>50 | 2=>52 | _=>18
def tailValue (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) (i : Fin 4) : Scalar :=
  match i.val with
  | 0=>.real .f32 (a*b+acc)
  | 1=>.bits 64 (aPtr+4)
  | 2=>.bits 64 (bPtr+stride)
  | _=>.bits 32 (BitVec.ofNat 32 (j+1))
def tailOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.realFma .f32 ⟨some .rn,.precise,false,false⟩ 100
      (.register 98) (.register 99) (.register 100)
  | 1=>.integerBinary .add false .w64 50 (.register 50) (.immediate (.bits 64 4))
  | 2=>.integerBinary .add false .w64 52 (.register 52) (.register 53)
  | 3=>.integerBinary .add false .w32 18 (.register 18) (.immediate (.bits 32 1))
  | _=>.branch 38
def tailPrefix (s : MachineState) (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) :
    Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=tailPrefix s a b acc aPtr bPtr stride j count
    if bound : count<4 then previous.advance.write (tailDst ⟨count,bound⟩)
      (tailValue a b acc aPtr bPtr stride j ⟨count,bound⟩)
    else if count=4 then {previous.advance with pc:=38} else previous

theorem actual_loop_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hj : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 6=some (.bits 32 k)) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 3 none (.register 18) (.register 6) none))=
      .ok (loopCompared s k j) := by
  simp [loopCompared,loopInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hj,hk,IntegerWidth.bits,combinePredicates,
    pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_loop_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hs : s.status=.running) :
    (loopCompared s k j).step (geometry p) thread profile (memory p) O
      ⟨some ⟨3,false⟩,.scalar (.branch 47)⟩=loopGuarded s k j := by
  cases h : loopInactive k j <;>
    simp [loopCompared,loopGuarded,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem loop_guard_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j current : Nat)
    (hpc : s.pc=38) (hs : s.status=.running)
    (hj : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 6=some (.bits 32 k))
    (hcurrent : runState p profile thread O current=s) :
    runState p profile thread O (current+2)=loopGuarded s k j := by
  have hnext := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O current
    s (loopCompared s k j)
    (.scalar (.compare .ge (.unsigned .w32) 3 none (.register 18) (.register 6) none))
    hcurrent hs (by rw [hpc];rfl) (actual_loop_compare p profile thread O s k j hj hk)
  change runState p profile thread O (current+1)=loopCompared s k j at hnext
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O (current+1))=_
  rw [hnext]
  have hstatus : (loopCompared s k j).status=.running := by
    simpa only [loopCompared,MachineState.write,MachineState.advance] using hs
  have hcpc : (loopCompared s k j).pc=39 := by
    change s.pc+1=39
    rw [hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (loopCompared s k j).step (geometry p) thread profile (memory p) O
    ⟨some ⟨3,false⟩,.scalar (.branch 47)⟩=_
  exact actual_loop_branch p profile thread O s k j hs

theorem loop_guard_active (k : BitVec 32) (j : Nat) (hj : j<k.toNat) :
    loopInactive k j=false := by
  have hj32 : j<2^32 := lt_trans hj k.isLt
  have hvalue : (BitVec.ofNat 32 j).toNat=j := by
    change j%2^32=j
    exact Nat.mod_eq_of_lt hj32
  change decide (k.toNat≤(BitVec.ofNat 32 j).toNat)=false
  rw [hvalue]
  simp [Nat.not_le_of_gt hj]

theorem loop_guard_at_limit (k : BitVec 32) : loopInactive k k.toNat=true := by
  simp [loopInactive,integerCompare,BitVec.ofNat_toNat,BitVec.ule_eq_decide]

theorem tail_source_fetch (i : Fin 5) :
    program[42+i.val]?=some ⟨none,.scalar (tailOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_tail_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) (i : Fin 5)
    (ha : s.registers 98=some (.real .f32 a))
    (hb : s.registers 99=some (.real .f32 b))
    (hc : s.registers 100=some (.real .f32 acc))
    (hpa : s.registers 50=some (.bits 64 aPtr))
    (hpb : s.registers 52=some (.bits 64 bPtr))
    (hstride : s.registers 53=some (.bits 64 stride))
    (hj : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j))) :
    (tailPrefix s a b acc aPtr bPtr stride j i.val).evalOpcode
      (geometry p) thread profile (memory p) O (.scalar (tailOpcode i)) =
      .ok (tailPrefix s a b acc aPtr bPtr stride j (i.val+1)) := by
  fin_cases i <;>
    simp [tailPrefix,tailOpcode,tailDst,tailValue,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
      MachineState.real,MachineState.bits,MachineState.saturateReal,realFma,
      MachineState.chooseInteger,integerBinary,MachineState.write,MachineState.advance,PTX.put,
      ha,hb,hc,hpa,hpb,hstride,hj,IntegerWidth.bits,BitVec.ofNat_add,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem tail_prefix_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j count : Nat) (hc : count≤5) :
    (tailPrefix s a b acc aPtr bPtr stride j count).pc=(if count=5 then 38 else s.pc+count) ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).status=s.status ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).query=s.query ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).instruction=s.instruction+count ∧
    (tailPrefix s a b acc aPtr bPtr stride j count).events=s.events := by
  have cases : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tailPrefix,MachineState.write,MachineState.advance]

theorem tail_registers (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) :
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 100=some (.real .f32 (a*b+acc)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 50=some (.bits 64 (aPtr+4)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 52=some (.bits 64 (bPtr+stride)) ∧
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers 18=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) := by
  simp [tailPrefix,tailDst,tailValue,MachineState.write,MachineState.advance,PTX.put]

theorem tail_register_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j r : Nat)
    (h18 : r≠100) (h14 : r≠50) (h15 : r≠52) (h9 : r≠18) :
    (tailPrefix s a b acc aPtr bPtr stride j 5).registers r=s.registers r := by
  simp [tailPrefix,tailDst,MachineState.write,MachineState.advance,PTX.put,h18,h14,h15,h9]

theorem tail_run_of_reads (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j current : Nat)
    (hpc : s.pc=42) (hs : s.status=.running)
    (ha : s.registers 98=some (.real .f32 a))
    (hb : s.registers 99=some (.real .f32 b))
    (hc : s.registers 100=some (.real .f32 acc))
    (hpa : s.registers 50=some (.bits 64 aPtr))
    (hpb : s.registers 52=some (.bits 64 bPtr))
    (hstride : s.registers 53=some (.bits 64 stride))
    (hj : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j)))
    (hcurrent : runState p profile thread O current=s) :
    ∀ count,count≤5 →
      runState p profile thread O (current+count)=tailPrefix s a b acc aPtr bPtr stride j count := by
  intro count hcount
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=tail_prefix_frame s a b acc aPtr bPtr stride j count (by omega)
    have less : count≠5 := by omega
    have pcAt : (tailPrefix s a b acc aPtr bPtr stride j count).pc=42+count := by
      rw [frame.1,ite_eq_right less,hpc]
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+count)
      (tailPrefix s a b acc aPtr bPtr stride j count)
      (tailPrefix s a b acc aPtr bPtr stride j (count+1)) (.scalar (tailOpcode i))
      (ih (by omega)) (frame.2.1.trans hs)
      (by rw [pcAt];exact tail_source_fetch i)
      (actual_tail_step p profile thread O s a b acc aPtr bPtr stride j i ha hb hc hpa hpb hstride hj)


#print axioms actual_loop_compare
#print axioms actual_loop_branch
#print axioms loop_guard_of_prefix
#print axioms loop_guard_active
#print axioms loop_guard_at_limit
#print axioms tail_source_fetch
#print axioms actual_tail_step
#print axioms tail_prefix_frame
#print axioms tail_registers
#print axioms tail_register_frame
#print axioms tail_run_of_reads
end MoEExperts
