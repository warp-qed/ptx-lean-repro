import Common.Proof.Execution.Memory.RealMemoryForwardRules
import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.FlashAttention.InitializationProof
namespace FlashAttention.Dot
open PTX.Model

def loopInactive (k : BitVec 32) (j : Nat) : Bool :=
  integerCompare .ge false (BitVec.ofNat 32 j) k

def loopCompared (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  s.advance.write 0 (.predicate (loopInactive k j))

def loopGuarded (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  if loopInactive k j then {(loopCompared s k j).advance with pc:=50}
  else (loopCompared s k j).advance



inductive MatrixInput where
  | q | k
  deriving DecidableEq, Repr

def inputLoad (input : MatrixInput) : ScalarLoad :=
  match input with
  | .q => ⟨.float .f32,.global,⟨.weak,none,.generic⟩,28,⟨.register 19,0⟩⟩
  | .k => ⟨.float .f32,.global,⟨.weak,none,.generic⟩,29,⟨.register 20,0⟩⟩

def inputPC : MatrixInput → Nat
  | .q => 43 | .k => 44

def inputReadResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (value : ℝ) (access : MemoryAccess SymbolicByte) :
    MachineState :=
  ({(s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write (inputLoad input).dst (.real .f32 value)



theorem actual_loop_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hj : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 10) (.register 3) none))=
      .ok (loopCompared s k j) := by
  simp [loopCompared,loopInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,hj,hk,IntegerWidth.bits,combinePredicates,
    pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_loop_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j : Nat)
    (hs : s.status=.running) :
    (loopCompared s k j).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 50)⟩=loopGuarded s k j := by
  cases h : loopInactive k j <;>
    simp [loopCompared,loopGuarded,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem loop_guard_of_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (k : BitVec 32) (j current : Nat)
    (hpc : s.pc=41) (hs : s.status=.running)
    (hj : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    runState (initial:=initial) p profile thread O (current+2)=loopGuarded s k j := by
  have hnext := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O current
    s (loopCompared s k j)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 10) (.register 3) none))
    hcurrent hs (by rw [hpc];rfl) (actual_loop_compare (initial:=initial) p profile thread O s k j hj hk)
  change runState (initial:=initial) p profile thread O (current+1)=loopCompared s k j at hnext
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
    (runState (initial:=initial) p profile thread O (current+1))=_
  rw [hnext]
  have hstatus : (loopCompared s k j).status=.running := by
    simpa only [loopCompared,MachineState.write,MachineState.advance] using hs
  have hcpc : (loopCompared s k j).pc=42 := by
    change s.pc+1=42
    rw [hpc]
  simp only [MachineState.tick,hstatus,hcpc]
  change (loopCompared s k j).step (geometry p) thread profile (memory (initial:=initial) p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 50)⟩=_
  exact actual_loop_branch (initial:=initial) p profile thread O s k j hs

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




theorem input_source_fetch (input : MatrixInput) :
    program[inputPC input]?=some ⟨none,.load (inputLoad input)⟩ := by
  cases input <;> rfl

theorem actual_input_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (input : MatrixInput)
    (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory (initial:=initial) p) O (inputLoad input)=
      .ok (inputReadResult p thread s input x access) := by
  have result:=RealMemory.actual_load (geometry p) thread (memory (initial:=initial) p) O s
    (inputLoad input).dst (inputLoad input).address raw x access hp (by rfl) ho ha
  cases input <;> exact result

theorem successful_input_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle) (input : MatrixInput)
    (h : s.evalLoad (geometry p) thread (memory (initial:=initial) p) O (inputLoad input)=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=inputReadResult p thread s input x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O (inputLoad input) h
  have globalSpace : (inputLoad input).space≠.param:=by cases input <;> decide
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory (initial:=initial) p) ((geometry p).threadId thread) O s.query
    (inputLoad input).space raw (inputLoad input).type value globalSpace (by first | rfl | cases input <;> rfl) ho
  have typeEq : (inputLoad input).type=.float .f32 := by cases input <;> rfl
  rw [typeEq] at ht he
  obtain ⟨x,rfl⟩ := real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory (initial:=initial) p)
    (inputLoad input) raw (by cases input <;> decide) hr (by cases input <;> rfl)
  rw [cursor] at hn
  cases input <;> exact ⟨raw,x,access,hr,oracleRead,haccess,hn⟩

theorem input_read_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).pc=s.pc+1 ∧
    (inputReadResult p thread s input x access).status=s.status ∧
    (inputReadResult p thread s input x access).query=s.query+1 ∧
    (inputReadResult p thread s input x access).instruction=s.instruction+1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms actual_loop_compare
#print axioms actual_loop_branch
#print axioms loop_guard_of_prefix
#print axioms loop_guard_active
#print axioms loop_guard_at_limit
#print axioms input_source_fetch
#print axioms actual_input_load
#print axioms successful_input_load
#print axioms input_read_frame
def tailDst (i : Fin 4) : Register :=
  match i.val with | 0=>27 | 1=>19 | 2=>20 | _=>10

def tailValue (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j : Nat) (i : Fin 4) : Scalar :=
  match i.val with
  | 0=>.real .f32 (a*b+acc)
  | 1=>.bits 64 (aPtr+4)
  | 2=>.bits 64 (bPtr+4)
  | _=>.bits 32 (BitVec.ofNat 32 (j+1))

def tailOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.realFma .f32 ⟨some .rn,.precise,false,false⟩ 27
      (.register 28) (.register 29) (.register 27)
  | 1=>.integerBinary .add false .w64 19 (.register 19) (.immediate (.bits 64 4))
  | 2=>.integerBinary .add false .w64 20 (.register 20) (.immediate (.bits 64 4))
  | 3=>.integerBinary .add false .w32 10 (.register 10) (.immediate (.bits 32 1))
  | _=>.branch 41

def tailPrefix (s : MachineState) (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j : Nat) :
    Nat → MachineState
  | 0=>s
  | count+1=>
    let previous := tailPrefix s a b acc aPtr bPtr j count
    if h : count<4 then previous.advance.write (tailDst ⟨count,h⟩)
      (tailValue a b acc aPtr bPtr j ⟨count,h⟩)
    else if count=4 then {previous.advance with pc:=41}
    else previous

def inputPointerRegister : MatrixInput → Register
  | .q=>19 | .k=>20

theorem actual_accumulation_fma {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (a b acc : ℝ)
    (ha : s.registers 28=some (.real .f32 a))
    (hb : s.registers 29=some (.real .f32 b))
    (hc : s.registers 27=some (.real .f32 acc)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 27
        (.register 28) (.register 29) (.register 27))) =
      .ok (s.advance.write 27 (.real .f32 (a*b+acc))) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,ha,hb,hc,
    MachineState.real,MachineState.saturateReal,realFma,pure,bind,Except.bind,Except.pure]




theorem tail_source_fetch (i : Fin 5) :
    program[45+i.val]?=some ⟨none,.scalar (tailOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_tail_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j : Nat) (i : Fin 5)
    (ha : s.registers 28=some (.real .f32 a))
    (hb : s.registers 29=some (.real .f32 b))
    (hc : s.registers 27=some (.real .f32 acc))
    (hpa : s.registers 19=some (.bits 64 aPtr))
    (hpb : s.registers 20=some (.bits 64 bPtr))
    (hj : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j))) :
    (tailPrefix s a b acc aPtr bPtr j i.val).evalOpcode
      (geometry p) thread profile (memory (initial:=initial) p) O (.scalar (tailOpcode i)) =
      .ok (tailPrefix s a b acc aPtr bPtr j (i.val+1)) := by
  fin_cases i <;>
    simp [tailPrefix,tailOpcode,tailDst,tailValue,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
      MachineState.real,MachineState.bits,MachineState.saturateReal,realFma,
      MachineState.chooseInteger,integerBinary,MachineState.write,MachineState.advance,PTX.put,
      ha,hb,hc,hpa,hpb,hj,IntegerWidth.bits,BitVec.ofNat_add,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem tail_prefix_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j count : Nat) (hc : count≤5) :
    (tailPrefix s a b acc aPtr bPtr j count).pc=(if count=5 then 41 else s.pc+count) ∧
    (tailPrefix s a b acc aPtr bPtr j count).status=s.status ∧
    (tailPrefix s a b acc aPtr bPtr j count).query=s.query ∧
    (tailPrefix s a b acc aPtr bPtr j count).instruction=s.instruction+count ∧
    (tailPrefix s a b acc aPtr bPtr j count).events=s.events := by
  have cases : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tailPrefix,MachineState.write,MachineState.advance]

theorem tail_registers (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j : Nat) :
    (tailPrefix s a b acc aPtr bPtr j 5).registers 27=some (.real .f32 (a*b+acc)) ∧
    (tailPrefix s a b acc aPtr bPtr j 5).registers 19=some (.bits 64 (aPtr+4)) ∧
    (tailPrefix s a b acc aPtr bPtr j 5).registers 20=some (.bits 64 (bPtr+4)) ∧
    (tailPrefix s a b acc aPtr bPtr j 5).registers 10=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) := by
  simp [tailPrefix,tailDst,tailValue,MachineState.write,MachineState.advance,PTX.put]

theorem tail_register_frame (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j r : Nat)
    (h18 : r≠27) (h14 : r≠19) (h15 : r≠20) (h9 : r≠10) :
    (tailPrefix s a b acc aPtr bPtr j 5).registers r=s.registers r := by
  simp [tailPrefix,tailDst,MachineState.write,MachineState.advance,PTX.put,h18,h14,h15,h9]

theorem tail_run_of_reads {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (a b acc : ℝ) (aPtr bPtr : BitVec 64) (j current : Nat)
    (hpc : s.pc=45) (hs : s.status=.running)
    (ha : s.registers 28=some (.real .f32 a))
    (hb : s.registers 29=some (.real .f32 b))
    (hc : s.registers 27=some (.real .f32 acc))
    (hpa : s.registers 19=some (.bits 64 aPtr))
    (hpb : s.registers 20=some (.bits 64 bPtr))
    (hj : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j)))
    (hcurrent : runState (initial:=initial) p profile thread O current=s) :
    ∀ count,count≤5 →
      runState (initial:=initial) p profile thread O (current+count)=tailPrefix s a b acc aPtr bPtr j count := by
  intro count hcount
  induction count with
  | zero=>exact hcurrent
  | succ count ih=>
    let i : Fin 5:=⟨count,by omega⟩
    have frame:=tail_prefix_frame s a b acc aPtr bPtr j count (by omega)
    have less : count≠5 := by omega
    have pcAt : (tailPrefix s a b acc aPtr bPtr j count).pc=45+count := by
      rw [frame.1,ite_eq_right less,hpc]
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+count)
      (tailPrefix s a b acc aPtr bPtr j count)
      (tailPrefix s a b acc aPtr bPtr j (count+1)) (.scalar (tailOpcode i))
      (ih (by omega)) (frame.2.1.trans hs)
      (by rw [pcAt];exact tail_source_fetch i)
      (actual_tail_step (initial:=initial) p profile thread O s a b acc aPtr bPtr j i ha hb hc hpa hpb hj)

theorem input_pointer_of_register (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (ptr : BitVec 64)
    (hreg : s.registers (inputPointerRegister input)=some (.bits 64 ptr)) :
    s.memoryPointer (geometry p) thread (inputLoad input).address=.ok ptr := by
  cases input
  all_goals simp only [inputPointerRegister] at hreg
  all_goals simp [inputLoad,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,hreg,pure,Except.pure,bind,Except.bind]

theorem input_read_destination (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).registers (inputLoad input).dst=
      some (.real .f32 x) := by
  simp [inputReadResult,MachineState.write,PTX.put]

theorem input_read_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (r : Register) (hr : r≠(inputLoad input).dst) :
    (inputReadResult p thread s input x access).registers r=s.registers r := by
  simp [inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,hr]

theorem input_read_event (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (x : ℝ) (access : MemoryAccess SymbolicByte) :
    (inputReadResult p thread s input x access).events=
      s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
          some access,none⟩⟩] := rfl
#print axioms actual_accumulation_fma
#print axioms tail_source_fetch
#print axioms actual_tail_step
#print axioms tail_prefix_frame
#print axioms tail_registers
#print axioms tail_register_frame
#print axioms tail_run_of_reads
#print axioms input_pointer_of_register
#print axioms input_read_destination
#print axioms input_read_register_frame
#print axioms input_read_event
structure IterationData where
  q : ℝ
  k : ℝ
  readA : MemoryAccess SymbolicByte
  readB : MemoryAccess SymbolicByte

structure LoopInvariant (s : MachineState) (k : BitVec 32) (j : Nat)
    (acc : ℝ) (aPtr bPtr : BitVec 64) : Prop where
  pc : s.pc=41
  running : s.status=.running
  counter : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j))
  inner : s.registers 3=some (.bits 32 k)
  accumulator : s.registers 27=some (.real .f32 acc)
  aPointer : s.registers 19=some (.bits 64 aPtr)
  bPointer : s.registers 20=some (.bits 64 bPtr)

def iterationResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64) : MachineState :=
  tailPrefix (inputReadResult p thread
    (inputReadResult p thread (loopGuarded s k j) .q data.q data.readA) .k data.k data.readB)
    data.q data.k acc aPtr bPtr j 5

theorem complete_loop_iteration {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=41) (hs : s.status=.running) (hj : j<k.toNat)
    (hjreg : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hacc : s.registers 27=some (.real .f32 acc))
    (hpa : s.registers 19=some (.bits 64 aPtr))
    (hpb : s.registers 20=some (.bits 64 bPtr))
    :
    ∃ (a b : ℝ) (readA readB : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 a) ∧
      O (s.query+1)=.scalar (.real .f32 b) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 a⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 b⟩ 4=.ok readB ∧
      runState (initial:=initial) p profile thread O (current+9)=
        tailPrefix (inputReadResult p thread
          (inputReadResult p thread (loopGuarded s k j) .q a readA) .k b readB)
          a b acc aPtr bPtr j 5 := by
  let guard := loopGuarded s k j
  have hactive := loop_guard_active k j hj
  have hguard : runState (initial:=initial) p profile thread O (current+2)=guard :=
    loop_guard_of_prefix (initial:=initial) p profile thread O s k j current hpc hs hjreg hk hcurrent
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgp : guard.pc=43 := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgq : guard.query=s.query := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance]
  have hga : guard.registers 19=some (.bits 64 aPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpa]
  have hgb : guard.registers 20=some (.bits 64 bPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpb]
  have hgsRun : (runState (initial:=initial) p profile thread O (current+2)).status=.running := by rw [hguard];exact hgs
  have beforeA := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps (current+2) hexit hgsRun
  obtain ⟨nextA,evalA,runA⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) O steps (current+2) (inputLoad .q)
    hexit beforeA hgsRun (by
      change program[(runState p profile thread O (current+2)).pc]?=some ⟨none,.load (inputLoad .q)⟩
      rw [hguard,hgp];exact input_source_fetch .q)
  change runState (initial:=initial) p profile thread O (current+3)=nextA at runA
  change (runState (initial:=initial) p profile thread O (current+2)).evalLoad
    (geometry p) thread (memory (initial:=initial) p) O (inputLoad .q)=.ok nextA at evalA
  rw [hguard] at evalA
  obtain ⟨rawA,a,readA,ptrA,oracleA,accessA,resultA⟩ := successful_input_load (initial:=initial) p thread guard nextA O .q evalA
  have rawAeq : rawA=aPtr :=
    Except.ok.inj (ptrA.symm.trans (input_pointer_of_register p thread guard .q aPtr hga))
  subst rawA
  let sa := inputReadResult p thread guard .q a readA
  have hrunA : runState (initial:=initial) p profile thread O (current+3)=sa := runA.trans resultA
  have hsaStatus : sa.status=.running := by
    simpa only [sa,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hgs
  have hsaPC : sa.pc=44 := by
    change guard.pc+1=44
    rw [hgp]
  have hsaQuery : sa.query=s.query+1 := by
    change guard.query+1=s.query+1
    rw [hgq]
  have hsaB : sa.registers 20=some (.bits 64 bPtr) :=
    (input_read_register_frame p thread guard .q a readA 20 (by decide)).trans hgb
  have hsaStatusRun : (runState (initial:=initial) p profile thread O (current+3)).status=.running := by
    rw [hrunA];exact hsaStatus
  have beforeB := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps (current+3) hexit hsaStatusRun
  obtain ⟨nextB,evalB,runB⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) O steps (current+3) (inputLoad .k)
    hexit beforeB hsaStatusRun (by
      change program[(runState p profile thread O (current+3)).pc]?=some ⟨none,.load (inputLoad .k)⟩
      rw [hrunA,hsaPC];exact input_source_fetch .k)
  change runState (initial:=initial) p profile thread O (current+4)=nextB at runB
  change (runState (initial:=initial) p profile thread O (current+3)).evalLoad
    (geometry p) thread (memory (initial:=initial) p) O (inputLoad .k)=.ok nextB at evalB
  rw [hrunA] at evalB
  obtain ⟨rawB,b,readB,ptrB,oracleB,accessB,resultB⟩ := successful_input_load (initial:=initial) p thread sa nextB O .k evalB
  have rawBeq : rawB=bPtr :=
    Except.ok.inj (ptrB.symm.trans (input_pointer_of_register p thread sa .k bPtr hsaB))
  subst rawB
  let sb := inputReadResult p thread sa .k b readB
  have hrunB : runState (initial:=initial) p profile thread O (current+4)=sb := runB.trans resultB
  have hsbStatus : sb.status=.running := by
    simpa only [sb,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hsaStatus
  have hsbPC : sb.pc=45 := by
    change sa.pc+1=45
    rw [hsaPC]
  have hsbA : sb.registers 28=some (.real .f32 a) :=
    (input_read_register_frame p thread sa .k b readB 28 (by decide)).trans
      (input_read_destination p thread guard .q a readA)
  have hsbB : sb.registers 29=some (.real .f32 b) :=
    input_read_destination p thread sa .k b readB
  have unchanged (r : Register) (h0 : r≠0) (h19 : r≠28) (h20 : r≠29) :
      sb.registers r=s.registers r := by
    simp [sb,sa,inputReadResult,inputLoad,guard,loopGuarded,hactive,loopCompared,
      MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,h0,h19,h20]
  have htail := tail_run_of_reads (initial:=initial) p profile thread O sb a b acc aPtr bPtr j (current+4)
    hsbPC hsbStatus hsbA hsbB
    ((unchanged 27 (by decide) (by decide) (by decide)).trans hacc)
    ((unchanged 19 (by decide) (by decide) (by decide)).trans hpa)
    ((unchanged 20 (by decide) (by decide) (by decide)).trans hpb)
    ((unchanged 10 (by decide) (by decide) (by decide)).trans hjreg) hrunB 5 (by decide)
  change runState (initial:=initial) p profile thread O (current+9)=tailPrefix sb a b acc aPtr bPtr j 5 at htail
  refine ⟨a,b,readA,readB,?_,?_,accessA,accessB,htail⟩
  · simpa only [hgq] using oracleA
  · simpa only [hsaQuery] using oracleB

theorem iteration_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64) (hactive : loopInactive k j=false) :
    (iterationResult p thread s k j data acc aPtr bPtr).pc=41 ∧
    (iterationResult p thread s k j data acc aPtr bPtr).status=s.status ∧
    (iterationResult p thread s k j data acc aPtr bPtr).query=s.query+2 ∧
    (iterationResult p thread s k j data acc aPtr bPtr).instruction=s.instruction+9 := by
  simp [iterationResult,tailPrefix,loopGuarded,hactive,loopCompared,inputReadResult,
    MachineState.write,MachineState.advance,MachineState.emitMemory,Nat.add_assoc]

theorem iteration_updated_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64) :
    (iterationResult p thread s k j data acc aPtr bPtr).registers 27=
      some (.real .f32 (data.q*data.k+acc)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr).registers 19=some (.bits 64 (aPtr+4)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr).registers 20=some (.bits 64 (bPtr+4)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr).registers 10=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) :=
  tail_registers _ data.q data.k acc aPtr bPtr j

theorem iteration_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64) (r : Register)
    (hactive : loopInactive k j=false)
    (h0 : r≠0) (h19 : r≠28) (h20 : r≠29)
    (h18 : r≠27) (h14 : r≠19) (h15 : r≠20) (h9 : r≠10) :
    (iterationResult p thread s k j data acc aPtr bPtr).registers r=s.registers r := by
  simp [iterationResult,tailPrefix,tailDst,inputReadResult,inputLoad,loopGuarded,hactive,
    loopCompared,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,
    h0,h19,h20,h18,h14,h15,h9]
#print axioms complete_loop_iteration
#print axioms iteration_frame
#print axioms iteration_updated_registers
#print axioms iteration_register_frame

theorem iteration_invariant (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64)
    (invariant : LoopInvariant s k j acc aPtr bPtr) (hj : j<k.toNat) :
    LoopInvariant (iterationResult p thread s k j data acc aPtr bPtr)
      k (j+1) (data.q*data.k+acc) (aPtr+4) (bPtr+4) := by
  have active:=loop_guard_active k j hj
  have frame:=iteration_frame p thread s k j data acc aPtr bPtr active
  have updated:=iteration_updated_registers p thread s k j data acc aPtr bPtr
  refine ⟨frame.1,frame.2.1.trans invariant.running,updated.2.2.2,?_,
    updated.1,updated.2.1,updated.2.2.1⟩
  exact (iteration_register_frame p thread s k j data acc aPtr bPtr 3 active
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans invariant.inner

theorem complete_iteration_data {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (invariant : LoopInvariant s k j acc aPtr bPtr) (hj : j<k.toNat) :
    ∃ data : IterationData,
      O s.query=.scalar (.real .f32 data.q) ∧ O (s.query+1)=.scalar (.real .f32 data.k) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 data.q⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 data.k⟩ 4=.ok data.readB ∧
      runState (initial:=initial) p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr := by
  obtain ⟨a,b,readA,readB,ha,hb,accessA,accessB,hrun⟩:=
    complete_loop_iteration (initial:=initial) p profile thread O steps current s k j acc aPtr bPtr
      hexit hcurrent invariant.pc invariant.running hj invariant.counter invariant.inner
      invariant.accumulator invariant.aPointer invariant.bPointer
  exact ⟨⟨a,b,readA,readB⟩,ha,hb,accessA,accessB,hrun⟩
#print axioms iteration_invariant
#print axioms complete_iteration_data

def pointerAfter (pointer increment : BitVec 64) : Nat → BitVec 64
  | 0=>pointer
  | n+1=>pointerAfter pointer increment n+increment

/-- History is newest first. These are state normal forms, admitted only when
the following actual-query/access facts and the common-run equality are proved. -/

def historyAccumulator : List IterationData → ℝ
  | []=>0
  | data::earlier=>data.q*data.k+historyAccumulator earlier

def historyState (p : Params) (thread : ThreadCoord (geometry p))
    (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64) :
    List IterationData → MachineState
  | []=>entry
  | data::earlier=>
      iterationResult p thread (historyState p thread entry k a0 b0 earlier)
        k earlier.length data (historyAccumulator earlier)
        (pointerAfter a0 4 earlier.length) (pointerAfter b0 4 earlier.length) 

def HistoryValid {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64) :
    List IterationData → Prop
  | []=>True
  | data::earlier=>
      HistoryValid (initial:=initial) p thread O entry k a0 b0 earlier ∧ earlier.length<k.toNat ∧
      O (historyState p thread entry k a0 b0 earlier).query=.scalar (.real .f32 data.q) ∧
      O ((historyState p thread entry k a0 b0 earlier).query+1)=.scalar (.real .f32 data.k) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (pointerAfter a0 4 earlier.length) ⟨4,by decide,realBytes .f32 data.q⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (pointerAfter b0 4 earlier.length) ⟨4,by decide,realBytes .f32 data.k⟩ 4=.ok data.readB

def inputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

def historyEvents (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) :
    List IterationData → List (Event SymbolicByte)
  | []=>[]
  | data::earlier=>historyEvents p thread instruction earlier++
      [inputEvent p thread (instruction+9*earlier.length+2) data.readA,
       inputEvent p thread (instruction+9*earlier.length+3) data.readB]

theorem history_invariant {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64)
    (base : LoopInvariant entry k 0 0 a0 b0)
    (history : List IterationData) (valid : HistoryValid (initial:=initial) p thread O entry k a0 b0 history) :
    LoopInvariant (historyState p thread entry k a0 b0 history)
      k history.length (historyAccumulator history)
      (pointerAfter a0 4 history.length) (pointerAfter b0 4 history.length)  := by
  induction history with
  | nil=>exact base
  | cons data earlier ih=>
    have previous := ih valid.1
    have next := iteration_invariant p thread _ k earlier.length data _ _ _  previous valid.2.1
    simpa only [historyState,historyAccumulator,List.length_cons,pointerAfter] using next

theorem complete_loop_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps entryStep : Nat)
    (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hentry : runState (initial:=initial) p profile thread O entryStep=entry)
    (base : LoopInvariant entry k 0 0 a0 b0) :
    ∀ count,count≤k.toNat →
      ∃ history : List IterationData,
        history.length=count ∧ HistoryValid (initial:=initial) p thread O entry k a0 b0 history ∧
        runState (initial:=initial) p profile thread O (entryStep+9*count)=historyState p thread entry k a0 b0 history := by
  intro count hc
  induction count with
  | zero=>exact ⟨[],rfl,True.intro,hentry⟩
  | succ count ih=>
    obtain ⟨history,hlen,hvalid,hrun⟩ := ih (by omega)
    have inv := history_invariant (initial:=initial) p thread O entry k a0 b0 base history hvalid
    have hnext : history.length<k.toNat := by omega
    obtain ⟨data,ha,hb,accessA,accessB,hrunNext⟩ :=
      complete_iteration_data (initial:=initial) p profile thread O steps (entryStep+9*count) _ k history.length
        _ _ _  hexit hrun inv hnext
    have hindex : entryStep+9*count+9=entryStep+9*(count+1) := by omega
    rw [hindex] at hrunNext
    refine ⟨data::history,?_,?_,hrunNext⟩
    · simp only [List.length_cons,hlen]
    · exact ⟨hvalid,hnext,ha,hb,accessA,accessB⟩

theorem history_register_frame {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64)
    (history : List IterationData) (valid : HistoryValid (initial:=initial) p thread O entry k a0 b0 history)
    (r : Register) (h0 : r≠0) (h19 : r≠28) (h20 : r≠29)
    (h18 : r≠27) (h14 : r≠19) (h15 : r≠20) (h9 : r≠10) :
    (historyState p thread entry k a0 b0 history).registers r=entry.registers r := by
  induction history with
  | nil=>rfl
  | cons data earlier ih=>
    have active:=loop_guard_active k earlier.length valid.2.1
    have frame:=iteration_register_frame p thread
      (historyState p thread entry k a0 b0 earlier) k earlier.length data
      (historyAccumulator earlier) (pointerAfter a0 4 earlier.length)
      (pointerAfter b0 4 earlier.length)  r active h0 h19 h20 h18 h14 h15 h9
    simpa only [historyState] using frame.trans (ih valid.1)

theorem history_metadata {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64)
    (history : List IterationData) (valid : HistoryValid (initial:=initial) p thread O entry k a0 b0 history) :
    (historyState p thread entry k a0 b0 history).query=entry.query+2*history.length ∧
    (historyState p thread entry k a0 b0 history).instruction=entry.instruction+9*history.length := by
  induction history with
  | nil=>simp [historyState]
  | cons data earlier ih=>
    have previous:=ih valid.1
    have active:=loop_guard_active k earlier.length valid.2.1
    have frame:=iteration_frame p thread (historyState p thread entry k a0 b0 earlier)
      k earlier.length data (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 4 earlier.length)  active
    simp only [historyState,List.length_cons]
    constructor
    · rw [frame.2.2.1,previous.1];omega
    · rw [frame.2.2.2,previous.2];omega

theorem iteration_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr : BitVec 64) (hactive : loopInactive k j=false) :
    (iterationResult p thread s k j data acc aPtr bPtr).events=
      s.events++[inputEvent p thread (s.instruction+2) data.readA,
        inputEvent p thread (s.instruction+3) data.readB] := by
  simp [iterationResult,tailPrefix,loopGuarded,hactive,loopCompared,inputReadResult,inputEvent,
    MachineState.write,MachineState.advance,MachineState.emitMemory,List.append_assoc,Nat.add_assoc]

theorem history_events {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 : BitVec 64)
    (history : List IterationData) (valid : HistoryValid (initial:=initial) p thread O entry k a0 b0 history) :
    (historyState p thread entry k a0 b0 history).events=
      entry.events++historyEvents p thread entry.instruction history := by
  induction history with
  | nil=>simp [historyState,historyEvents]
  | cons data earlier ih=>
    have active:=loop_guard_active k earlier.length valid.2.1
    have metadata:=history_metadata (initial:=initial) p thread O entry k a0 b0 earlier valid.1
    change (iterationResult p thread (historyState p thread entry k a0 b0 earlier)
      k earlier.length data (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 4 earlier.length) ).events=_
    rw [iteration_events p thread _ k earlier.length data _ _ _  active,
      ih valid.1,metadata.2]
    simp only [historyEvents,List.append_assoc]

#print axioms history_invariant
#print axioms complete_loop_prefix
#print axioms history_register_frame
#print axioms history_metadata
#print axioms iteration_events
#print axioms history_events

/-- A complete thread execution determines the full raw dot history at any
actual dynamic entry. Read values remain the original oracle answers. -/
theorem complete_dot_to_score {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps entryStep : Nat)
    (entry : MachineState) (dimension : BitVec 32) (q0 k0 : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hentry : runState (initial:=initial) p profile thread O entryStep=entry)
    (base : LoopInvariant entry dimension 0 0 q0 k0) :
    ∃ history : List IterationData,
      history.length=dimension.toNat ∧ HistoryValid (initial:=initial) p thread O entry dimension q0 k0 history ∧
      runState (initial:=initial) p profile thread O (entryStep+9*dimension.toNat+2)=
        loopGuarded (historyState p thread entry dimension q0 k0 history) dimension dimension.toNat ∧
      (loopGuarded (historyState p thread entry dimension q0 k0 history) dimension dimension.toNat).pc=50 ∧
      (loopGuarded (historyState p thread entry dimension q0 k0 history) dimension dimension.toNat).registers 27=
        some (.real .f32 (historyAccumulator history)) := by
  obtain ⟨history,hlen,hvalid,hrun⟩:=complete_loop_prefix (initial:=initial) p profile thread O steps entryStep
    entry dimension q0 k0 hexit hentry base dimension.toNat (by omega)
  have inv:=history_invariant (initial:=initial) p thread O entry dimension q0 k0 base history hvalid
  have hcounter : (historyState p thread entry dimension q0 k0 history).registers 10=
      some (.bits 32 (BitVec.ofNat 32 dimension.toNat)) := by simpa only [hlen] using inv.counter
  have hguard:=loop_guard_of_prefix (initial:=initial) p profile thread O _ dimension dimension.toNat
    (entryStep+9*dimension.toNat) inv.pc inv.running hcounter inv.inner hrun
  refine ⟨history,hlen,hvalid,hguard,?_,?_⟩
  · simp [loopGuarded,loop_guard_at_limit]
  · simp only [loopGuarded,loop_guard_at_limit,reduceIte,loopCompared,
      MachineState.write,MachineState.advance,PTX.put]
    exact inv.accumulator
#print axioms complete_dot_to_score
end FlashAttention.Dot
