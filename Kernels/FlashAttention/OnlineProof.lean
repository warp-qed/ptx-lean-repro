import Common.Proof.Execution.Memory.RealMemoryForwardRules
import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.FlashAttention.OuterLoopProof
namespace FlashAttention.Online
open PTX.Model

def scoreOpcode : ScalarOpcode :=
  .realBinary .mul .f32 ⟨none,.precise,false,false⟩ 30 (.register 27) (.register 23)

def scoreResult (s : MachineState) (dot scale : ℝ) : MachineState :=
  s.advance.write 30 (.real .f32 (dot*scale))

def valueLoad : ScalarLoad :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,31,⟨.register 17,0⟩⟩

def valueReadResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (value : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
    with query:=s.query+1}).write 31 (.real .f32 value)

theorem score_source_fetch : program[50]?=some ⟨none,.scalar scoreOpcode⟩ := rfl

theorem value_source_fetch : program[51]?=some ⟨none,.load valueLoad⟩ := rfl

theorem actual_score {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (dot scale : ℝ)
    (hd : s.registers 27=some (.real .f32 dot)) (hs : s.registers 23=some (.real .f32 scale)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O (.scalar scoreOpcode)=
      .ok (scoreResult s dot scale) := by
  simp [scoreOpcode,scoreResult,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.real,MachineState.saturateReal,realBinary,hd,hs,
    pure,bind,Except.bind,Except.pure]

theorem value_pointer_of_register (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (ptr : BitVec 64) (hp : s.registers 17=some (.bits 64 ptr)) :
    s.memoryPointer (geometry p) thread valueLoad.address=.ok ptr := by
  simp [valueLoad,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
    hp,pure,Except.pure,bind,Except.bind]

theorem actual_value_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread valueLoad.address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory (initial:=initial) p) O valueLoad=.ok (valueReadResult p thread s x access) := by
  have result:=RealMemory.actual_load (geometry p) thread (memory (initial:=initial) p) O s
    valueLoad.dst valueLoad.address raw x access hp (by rfl) ho ha
  exact result

theorem successful_value_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory (initial:=initial) p) O valueLoad=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread valueLoad.address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧ next=valueReadResult p thread s x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O valueLoad h
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory (initial:=initial) p) ((geometry p).threadId thread) O s.query
    valueLoad.space raw valueLoad.type value (by decide) (by first | rfl | cases input <;> rfl) ho
  obtain ⟨x,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory (initial:=initial) p)
    valueLoad raw (by decide) hr (by rfl)
  rw [cursor] at hn
  exact ⟨raw,x,access,hr,oracleRead,haccess,hn⟩

theorem complete_score_value {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat)
    (s : MachineState) (dot scale : ℝ) (vptr : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hcurrent : runState (initial:=initial) p profile thread O current=s) (hpc : s.pc=50) (hs : s.status=.running)
    (hd : s.registers 27=some (.real .f32 dot)) (hscale : s.registers 23=some (.real .f32 scale))
    (hp : s.registers 17=some (.bits 64 vptr)) :
    ∃ (value : ℝ) (access : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 value) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global vptr
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      runState (initial:=initial) p profile thread O (current+2)=valueReadResult p thread (scoreResult s dot scale) value access := by
  have hscore:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O current
    s (scoreResult s dot scale) (.scalar scoreOpcode) hcurrent hs
    (by rw [hpc];exact score_source_fetch) (actual_score (initial:=initial) p profile thread O s dot scale hd hscale)
  change runState (initial:=initial) p profile thread O (current+1)=scoreResult s dot scale at hscore
  have hss : (scoreResult s dot scale).status=.running:=hs
  have hsp : (scoreResult s dot scale).pc=51:=by change s.pc+1=51;rw [hpc]
  have hsptr : (scoreResult s dot scale).registers 17=some (.bits 64 vptr) := by
    simp [scoreResult,MachineState.write,MachineState.advance,PTX.put,hp]
  have hsr : (runState (initial:=initial) p profile thread O (current+1)).status=.running:=by rw [hscore];exact hss
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps (current+1) hexit hsr
  obtain ⟨next,heval,hrun⟩:=MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) O steps (current+1) valueLoad hexit before hsr (by
      change program[(runState p profile thread O (current+1)).pc]?=some ⟨none,.load valueLoad⟩
      rw [hscore,hsp];exact value_source_fetch)
  change (runState (initial:=initial) p profile thread O (current+1)).evalLoad (geometry p) thread (memory (initial:=initial) p) O valueLoad=.ok next at heval
  rw [hscore] at heval
  obtain ⟨raw,value,access,hptr,ho,ha,hnext⟩:=successful_value_load (initial:=initial) p thread _ next O heval
  have hraw : raw=vptr:=Except.ok.inj (hptr.symm.trans (value_pointer_of_register p thread _ vptr hsptr))
  subst raw
  exact ⟨value,access,ho,ha,hrun.trans hnext⟩
#print axioms score_source_fetch
#print axioms value_source_fetch
#print axioms actual_score
#print axioms value_pointer_of_register
#print axioms actual_value_load
#print axioms successful_value_load
#print axioms complete_score_value

def firstDst (i : Fin 3) : Register := match i.val with | 0=>24 | 1=>25 | _=>26

def firstValue (score value : ℝ) (i : Fin 3) : Scalar :=
  match i.val with | 0=>.real .f32 score | 1=>.real .f32 1 | _=>.real .f32 value

def firstOpcode (i : Fin 3) : ScalarOpcode :=
  match i.val with
  | 0=>.move (.float .f32) 24 (.register 30)
  | 1=>.move (.float .f32) 25 (.immediate (.real .f32 1))
  | _=>.move (.float .f32) 26 (.register 31)

def firstPrefix (s : MachineState) (score value : ℝ) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=firstPrefix s score value count
    if h : count<3 then previous.advance.write (firstDst ⟨count,h⟩) (firstValue score value ⟨count,h⟩)
    else previous

theorem first_source_fetch (i : Fin 3) : program[64+i.val]?=some ⟨none,.scalar (firstOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_first_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (score value : ℝ)
    (hscore : s.registers 30=some (.real .f32 score))
    (hvalue : s.registers 31=some (.real .f32 value)) (i : Fin 3) :
    (firstPrefix s score value i.val).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (firstOpcode i))=.ok (firstPrefix s score value (i.val+1)) := by
  fin_cases i <;>
    simp [firstPrefix,firstDst,firstValue,firstOpcode,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,MachineState.operand,
      MachineState.write,MachineState.advance,PTX.put,hscore,hvalue,pure,Except.pure,bind,Except.bind]
  all_goals first
    | rfl
    | exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem first_prefix_frame (s : MachineState) (score value : ℝ) (count : Nat) (hc : count≤3) :
    (firstPrefix s score value count).pc=s.pc+count ∧
    (firstPrefix s score value count).status=s.status ∧
    (firstPrefix s score value count).query=s.query ∧
    (firstPrefix s score value count).instruction=s.instruction+count ∧
    (firstPrefix s score value count).events=s.events := by
  induction count with
  | zero=>simp [firstPrefix]
  | succ count ih=>
    obtain ⟨hp,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<3:=by omega
    simp only [firstPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem first_registers (s : MachineState) (score value : ℝ) :
    (firstPrefix s score value 3).registers 24=some (.real .f32 score) ∧
    (firstPrefix s score value 3).registers 25=some (.real .f32 1) ∧
    (firstPrefix s score value 3).registers 26=some (.real .f32 value) := by
  simp [firstPrefix,firstDst,firstValue,MachineState.write,MachineState.advance,PTX.put]

noncomputable def oldWeight (maximum score : ℝ) : ℝ:=realUnary .exp2 (maximum-max maximum score)
noncomputable def newWeight (maximum score : ℝ) : ℝ:=realUnary .exp2 (score-max maximum score)

def generalDst (i : Fin 9) : Register :=
  match i.val with | 0=>32 | 1 | 2=>33 | 3 | 4=>34 | 5=>25 | 6=>35 | 7=>26 | _=>24

noncomputable def generalValue (maximum normalizer numerator score value : ℝ) (i : Fin 9) : Scalar :=
  match i.val with
  | 0=>.real .f32 (max maximum score)
  | 1=>.real .f32 (maximum-max maximum score)
  | 2=>.real .f32 (oldWeight maximum score)
  | 3=>.real .f32 (score-max maximum score)
  | 4=>.real .f32 (newWeight maximum score)
  | 5=>.real .f32 (oldWeight maximum score*normalizer+newWeight maximum score)
  | 6=>.real .f32 (newWeight maximum score*value)
  | 7=>.real .f32 (oldWeight maximum score*numerator+newWeight maximum score*value)
  | _=>.real .f32 (max maximum score)

def generalOpcode (i : Fin 10) : ScalarOpcode :=
  match i.val with
  | 0=>.realBinary .max .f32 ⟨none,.precise,false,false⟩ 32 (.register 24) (.register 30)
  | 1=>.realBinary .sub .f32 ⟨none,.precise,false,false⟩ 33 (.register 24) (.register 32)
  | 2=>.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 33 (.register 33)
  | 3=>.realBinary .sub .f32 ⟨none,.precise,false,false⟩ 34 (.register 30) (.register 32)
  | 4=>.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 34 (.register 34)
  | 5=>.realFma .f32 ⟨some .rn,.precise,false,false⟩ 25 (.register 33) (.register 25) (.register 34)
  | 6=>.realBinary .mul .f32 ⟨none,.precise,false,false⟩ 35 (.register 34) (.register 31)
  | 7=>.realFma .f32 ⟨some .rn,.precise,false,false⟩ 26 (.register 33) (.register 26) (.register 35)
  | 8=>.move (.float .f32) 24 (.register 32)
  | _=>.branch 67

noncomputable def generalPrefix (s : MachineState) (maximum normalizer numerator score value : ℝ) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=generalPrefix s maximum normalizer numerator score value count
    if h : count<9 then previous.advance.write (generalDst ⟨count,h⟩)
      (generalValue maximum normalizer numerator score value ⟨count,h⟩)
    else if count=9 then {previous.advance with pc:=67}
    else previous

theorem general_source_fetch (i : Fin 10) : program[54+i.val]?=some ⟨none,.scalar (generalOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_general_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (maximum normalizer numerator score value : ℝ)
    (hm : s.registers 24=some (.real .f32 maximum))
    (hl : s.registers 25=some (.real .f32 normalizer))
    (ho : s.registers 26=some (.real .f32 numerator))
    (hs : s.registers 30=some (.real .f32 score))
    (hv : s.registers 31=some (.real .f32 value)) (i : Fin 10) :
    (generalPrefix s maximum normalizer numerator score value i.val).evalOpcode
      (geometry p) thread profile (memory (initial:=initial) p) O (.scalar (generalOpcode i))=
      .ok (generalPrefix s maximum normalizer numerator score value (i.val+1)) := by
  fin_cases i <;>
    simp [generalPrefix,generalOpcode,generalDst,generalValue,oldWeight,newWeight,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,MachineState.operand,MachineState.real,
      MachineState.saturateReal,realBinary,realFma,MachineState.write,MachineState.advance,
      PTX.put,hm,hl,ho,hs,hv,pure,Except.pure,bind,Except.bind]
  all_goals first
    | rfl
    | exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem general_prefix_frame (s : MachineState) (maximum normalizer numerator score value : ℝ)
    (count : Nat) (hc : count≤10) :
    (generalPrefix s maximum normalizer numerator score value count).pc=(if count=10 then 67 else s.pc+count) ∧
    (generalPrefix s maximum normalizer numerator score value count).status=s.status ∧
    (generalPrefix s maximum normalizer numerator score value count).query=s.query ∧
    (generalPrefix s maximum normalizer numerator score value count).instruction=s.instruction+count ∧
    (generalPrefix s maximum normalizer numerator score value count).events=s.events := by
  have cases : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 ∨ count=6 ∨ count=7 ∨ count=8 ∨ count=9 ∨ count=10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [generalPrefix,MachineState.write,MachineState.advance]

theorem general_registers (s : MachineState) (maximum normalizer numerator score value : ℝ) :
    (generalPrefix s maximum normalizer numerator score value 10).registers 24=some (.real .f32 (max maximum score)) ∧
    (generalPrefix s maximum normalizer numerator score value 10).registers 25=
      some (.real .f32 (oldWeight maximum score*normalizer+newWeight maximum score)) ∧
    (generalPrefix s maximum normalizer numerator score value 10).registers 26=
      some (.real .f32 (oldWeight maximum score*numerator+newWeight maximum score*value)) := by
  simp [generalPrefix,generalDst,generalValue,MachineState.write,MachineState.advance,PTX.put]
#print axioms first_source_fetch
#print axioms actual_first_step
#print axioms first_prefix_frame
#print axioms first_registers
#print axioms general_source_fetch
#print axioms actual_general_step
#print axioms general_prefix_frame
#print axioms general_registers

theorem first_run_of_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (score value : ℝ)
    (current : Nat) (hpc : s.pc=64) (hs : s.status=.running)
    (hscore : s.registers 30=some (.real .f32 score))
    (hvalue : s.registers 31=some (.real .f32 value))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    ∀ count,count≤3 → runState (initial:=initial) p profile thread O (current+count)=firstPrefix s score value count := by
  intro count hc
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 3:=⟨count,by omega⟩
    have frame:=first_prefix_frame s score value count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+count)
      (firstPrefix s score value count) (firstPrefix s score value (count+1))
      (.scalar (firstOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact first_source_fetch i)
      (actual_first_step (initial:=initial) p profile thread O s score value hscore hvalue i)

theorem general_run_of_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (maximum normalizer numerator score value : ℝ) (current : Nat)
    (hpc : s.pc=54) (hrunning : s.status=.running)
    (hm : s.registers 24=some (.real .f32 maximum))
    (hl : s.registers 25=some (.real .f32 normalizer))
    (ho : s.registers 26=some (.real .f32 numerator))
    (hs : s.registers 30=some (.real .f32 score))
    (hv : s.registers 31=some (.real .f32 value))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    ∀ count,count≤10 → runState (initial:=initial) p profile thread O (current+count)=generalPrefix s maximum normalizer numerator score value count := by
  intro count hc
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 10:=⟨count,by omega⟩
    have frame:=general_prefix_frame s maximum normalizer numerator score value count (by omega)
    have less : count≠10:=by omega
    have pcAt : (generalPrefix s maximum normalizer numerator score value count).pc=54+count := by
      rw [frame.1,ite_eq_right less,hpc]
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+count)
      (generalPrefix s maximum normalizer numerator score value count)
      (generalPrefix s maximum normalizer numerator score value (count+1))
      (.scalar (generalOpcode i)) (ih (by omega)) (frame.2.1.trans hrunning)
      (by rw [pcAt];exact general_source_fetch i)
      (actual_general_step (initial:=initial) p profile thread O s maximum normalizer numerator score value hm hl ho hs hv i)

theorem first_registers_online (s : MachineState) (scores values : Nat → ℝ) :
    (firstPrefix s (scores 0) (values 0) 3).registers 24=some (.real .f32 (scores 0)) ∧
    (firstPrefix s (scores 0) (values 0) 3).registers 25=
      some (.real .f32 (FlashAttention.normalizer scores 1 (scores 0))) ∧
    (firstPrefix s (scores 0) (values 0) 3).registers 26=
      some (.real .f32 (FlashAttention.numerator scores values 1 (scores 0))) := by
  simpa only [first_key_normalizer,first_key_numerator] using first_registers s (scores 0) (values 0)

theorem general_registers_online (s : MachineState) (scores values : Nat → ℝ) (count : Nat) (previous : ℝ) :
    let next:=generalPrefix s previous (FlashAttention.normalizer scores count previous)
      (FlashAttention.numerator scores values count previous) (scores count) (values count) 10
    next.registers 24=some (.real .f32 (max previous (scores count))) ∧
    next.registers 25=some (.real .f32 (FlashAttention.normalizer scores (count+1) (max previous (scores count)))) ∧
    next.registers 26=some (.real .f32 (FlashAttention.numerator scores values (count+1) (max previous (scores count)))) := by
  dsimp only
  rw [normalizer_online_step scores count previous (max previous (scores count)),
    numerator_online_step scores values count previous (max previous (scores count))]
  simpa only [oldWeight,newWeight,weight] using
    general_registers s previous (FlashAttention.normalizer scores count previous)
      (FlashAttention.numerator scores values count previous) (scores count) (values count)

def firstCompared (s : MachineState) (j : BitVec 32) : MachineState :=
  s.advance.write 0 (.predicate (keyZero j))

def firstGuarded (s : MachineState) (j : BitVec 32) : MachineState :=
  if keyZero j then {(firstCompared s j).advance with pc:=64}
  else (firstCompared s j).advance

theorem actual_first_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (j : BitVec 32)
    (hj : s.registers 9=some (.bits 32 j)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 9) (.immediate (.bits 32 0)) none))=
      .ok (firstCompared s j) := by
  simp [firstCompared,keyZero,MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
    MachineState.bits,hj,IntegerWidth.bits,combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_first_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (j : BitVec 32)
    (hs : s.status=.running) :
    (firstCompared s j).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 64)⟩=firstGuarded s j := by
  cases h : keyZero j <;>
    simp [firstCompared,firstGuarded,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem first_guard_of_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (j : BitVec 32)
    (current : Nat) (hpc : s.pc=52) (hs : s.status=.running)
    (hj : s.registers 9=some (.bits 32 j)) (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    runState (initial:=initial) p profile thread O (current+2)=firstGuarded s j := by
  have hnext:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O current
    s (firstCompared s j)
    (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 9) (.immediate (.bits 32 0)) none))
    hcurrent hs (by rw [hpc];rfl) (actual_first_compare (initial:=initial) p profile thread O s j hj)
  change runState (initial:=initial) p profile thread O (current+1)=firstCompared s j at hnext
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O (current+1))=_
  rw [hnext]
  have hstatus : (firstCompared s j).status=.running:=hs
  have hcpc : (firstCompared s j).pc=53 := by change s.pc+1=53;rw [hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (firstCompared s j).step (geometry p) thread profile (memory (initial:=initial) p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 64)⟩=_
  exact actual_first_branch (initial:=initial) p profile thread O s j hs
#print axioms first_run_of_branch
#print axioms general_run_of_branch
#print axioms first_registers_online
#print axioms general_registers_online
#print axioms actual_first_compare
#print axioms actual_first_branch
#print axioms first_guard_of_prefix

def nextDst (i : Fin 3) : Register := match i.val with | 0=>16 | 1=>17 | _=>9

def nextValue (kptr vptr stride : BitVec 64) (j : Nat) (i : Fin 3) : Scalar :=
  match i.val with
  | 0=>.bits 64 (kptr+stride) | 1=>.bits 64 (vptr+stride) | _=>.bits 32 (BitVec.ofNat 32 (j+1))

def nextOpcode (i : Fin 4) : ScalarOpcode :=
  match i.val with
  | 0=>.integerBinary .add false .w64 16 (.register 16) (.register 18)
  | 1=>.integerBinary .add false .w64 17 (.register 17) (.register 18)
  | 2=>.integerBinary .add false .w32 9 (.register 9) (.immediate (.bits 32 1))
  | _=>.branch 35

def nextPrefix (s : MachineState) (kptr vptr stride : BitVec 64) (j : Nat) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=nextPrefix s kptr vptr stride j count
    if h : count<3 then previous.advance.write (nextDst ⟨count,h⟩) (nextValue kptr vptr stride j ⟨count,h⟩)
    else if count=3 then {previous.advance with pc:=35}
    else previous

theorem next_source_fetch (i : Fin 4) : program[67+i.val]?=some ⟨none,.scalar (nextOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_next_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (kptr vptr stride : BitVec 64) (j : Nat)
    (hk : s.registers 16=some (.bits 64 kptr)) (hv : s.registers 17=some (.bits 64 vptr))
    (hs : s.registers 18=some (.bits 64 stride))
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j))) (i : Fin 4) :
    (nextPrefix s kptr vptr stride j i.val).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (nextOpcode i))=.ok (nextPrefix s kptr vptr stride j (i.val+1)) := by
  fin_cases i <;>
    simp [nextPrefix,nextDst,nextValue,nextOpcode,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.operand,MachineState.bits,MachineState.chooseInteger,integerBinary,
      MachineState.write,MachineState.advance,PTX.put,hk,hv,hs,hj,IntegerWidth.bits,BitVec.ofNat_add,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem next_prefix_frame (s : MachineState) (kptr vptr stride : BitVec 64) (j count : Nat) (hc : count≤4) :
    (nextPrefix s kptr vptr stride j count).pc=(if count=4 then 35 else s.pc+count) ∧
    (nextPrefix s kptr vptr stride j count).status=s.status ∧
    (nextPrefix s kptr vptr stride j count).query=s.query ∧
    (nextPrefix s kptr vptr stride j count).instruction=s.instruction+count ∧
    (nextPrefix s kptr vptr stride j count).events=s.events := by
  have cases : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [nextPrefix,MachineState.write,MachineState.advance]

theorem next_run_of_update {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (kptr vptr stride : BitVec 64) (j current : Nat)
    (hpc : s.pc=67) (hrunning : s.status=.running)
    (hk : s.registers 16=some (.bits 64 kptr)) (hv : s.registers 17=some (.bits 64 vptr))
    (hs : s.registers 18=some (.bits 64 stride))
    (hj : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    ∀ count,count≤4 → runState (initial:=initial) p profile thread O (current+count)=nextPrefix s kptr vptr stride j count := by
  intro count hc
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 4:=⟨count,by omega⟩
    have frame:=next_prefix_frame s kptr vptr stride j count (by omega)
    have less : count≠4:=by omega
    have pcAt : (nextPrefix s kptr vptr stride j count).pc=67+count := by rw [frame.1,ite_eq_right less,hpc]
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+count)
      (nextPrefix s kptr vptr stride j count) (nextPrefix s kptr vptr stride j (count+1))
      (.scalar (nextOpcode i)) (ih (by omega)) (frame.2.1.trans hrunning)
      (by rw [pcAt];exact next_source_fetch i)
      (actual_next_step (initial:=initial) p profile thread O s kptr vptr stride j hk hv hs hj i)

theorem next_registers (s : MachineState) (kptr vptr stride : BitVec 64) (j : Nat) :
    (nextPrefix s kptr vptr stride j 4).registers 16=some (.bits 64 (kptr+stride)) ∧
    (nextPrefix s kptr vptr stride j 4).registers 17=some (.bits 64 (vptr+stride)) ∧
    (nextPrefix s kptr vptr stride j 4).registers 9=some (.bits 32 (BitVec.ofNat 32 (j+1))) := by
  simp [nextPrefix,nextDst,nextValue,MachineState.write,MachineState.advance,PTX.put]

theorem next_register_frame (s : MachineState) (kptr vptr stride : BitVec 64) (j : Nat)
    (r : Register) (hk : r≠16) (hv : r≠17) (hj : r≠9) :
    (nextPrefix s kptr vptr stride j 4).registers r=s.registers r := by
  simp [nextPrefix,nextDst,MachineState.write,MachineState.advance,PTX.put,hk,hv,hj]
#print axioms next_source_fetch
#print axioms actual_next_step
#print axioms next_prefix_frame
#print axioms next_run_of_update
#print axioms next_registers
#print axioms next_register_frame
end FlashAttention.Online
