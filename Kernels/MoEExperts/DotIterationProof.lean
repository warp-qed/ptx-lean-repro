import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.MoEExperts.InitializationProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

inductive MatrixInput where
  | a | b
  deriving DecidableEq, Repr
def inputLoad (input : MatrixInput) : ScalarLoad :=
  match input with
  | .a=>⟨.float .f32,.global,⟨.weak,none,.generic⟩,98,⟨.register 50,0⟩⟩
  | .b=>⟨.float .f32,.global,⟨.weak,none,.generic⟩,99,⟨.register 52,0⟩⟩
def inputPC : MatrixInput → Nat
  | .a=>40 | .b=>41
def inputReadResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (value : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write (inputLoad input).dst (.real .f32 value)
def inputPointerRegister : MatrixInput → Register
  | .a=>50 | .b=>52
structure IterationData where
  a : ℝ
  b : ℝ
  readA : MemoryAccess SymbolicByte
  readB : MemoryAccess SymbolicByte
def iterationResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) : MachineState :=
  tailPrefix (inputReadResult p thread
    (inputReadResult p thread (loopGuarded s k j) .a data.a data.readA) .b data.b data.readB)
    data.a data.b acc aPtr bPtr stride j 5

theorem input_source_fetch (input : MatrixInput) :
    program[inputPC input]?=some ⟨none,.load (inputLoad input)⟩ := by
  cases input <;> rfl

theorem successful_input_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle) (input : MatrixInput)
    (h : s.evalLoad (geometry p) thread (memory p) O (inputLoad input)=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread (inputLoad input).address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=inputReadResult p thread s input x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O (inputLoad input) h
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory p) ((geometry p).threadId thread) O s.query (inputLoad input).space raw
    (inputLoad input).type value (by cases input <;> decide) (by first | rfl | cases input <;> rfl) ho
  have typeEq : (inputLoad input).type=.float .f32 := by cases input <;> rfl
  rw [typeEq] at ht he
  obtain ⟨x,rfl⟩ := real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory p)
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

theorem accumulation_source_fetch :
    program[42]?=some ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 100
      (.register 98) (.register 99) (.register 100))⟩:=tail_source_fetch 0

theorem actual_accumulation_fma (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (a b acc : ℝ)
    (ha : s.registers 98=some (.real .f32 a))
    (hb : s.registers 99=some (.real .f32 b))
    (hc : s.registers 100=some (.real .f32 acc)) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 100
        (.register 98) (.register 99) (.register 100))) =
      .ok (s.advance.write 100 (.real .f32 (a*b+acc))) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,ha,hb,hc,
    MachineState.real,MachineState.saturateReal,realFma,pure,bind,Except.bind,Except.pure]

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

theorem complete_loop_iteration (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hcurrent : runState p profile thread O current=s)
    (hpc : s.pc=38) (hs : s.status=.running) (hj : j<k.toNat)
    (hjreg : s.registers 18=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 6=some (.bits 32 k))
    (hacc : s.registers 100=some (.real .f32 acc))
    (hpa : s.registers 50=some (.bits 64 aPtr))
    (hpb : s.registers 52=some (.bits 64 bPtr))
    (hstride : s.registers 53=some (.bits 64 stride)) :
    ∃ (a b : ℝ) (readA readB : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 a) ∧
      O (s.query+1)=.scalar (.real .f32 b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 a⟩ 4=.ok readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 b⟩ 4=.ok readB ∧
      runState p profile thread O (current+9)=
        tailPrefix (inputReadResult p thread
          (inputReadResult p thread (loopGuarded s k j) .a a readA) .b b readB)
          a b acc aPtr bPtr stride j 5 := by
  let guard := loopGuarded s k j
  have hactive := loop_guard_active k j hj
  have hguard : runState p profile thread O (current+2)=guard :=
    loop_guard_of_prefix p profile thread O s k j current hpc hs hjreg hk hcurrent
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgp : guard.pc=40 := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgq : guard.query=s.query := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance]
  have hga : guard.registers 50=some (.bits 64 aPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpa]
  have hgb : guard.registers 52=some (.bits 64 bPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpb]
  have hgsRun : (runState p profile thread O (current+2)).status=.running := by rw [hguard];exact hgs
  have beforeA := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+2) hexit hgsRun
  obtain ⟨nextA,evalA,runA⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps (current+2) (inputLoad .a)
    hexit beforeA hgsRun (by
      change program[(runState p profile thread O (current+2)).pc]?=some ⟨none,.load (inputLoad .a)⟩
      rw [hguard,hgp];exact input_source_fetch .a)
  change runState p profile thread O (current+3)=nextA at runA
  change (runState p profile thread O (current+2)).evalLoad
    (geometry p) thread (memory p) O (inputLoad .a)=.ok nextA at evalA
  rw [hguard] at evalA
  obtain ⟨rawA,a,readA,ptrA,oracleA,accessA,resultA⟩ := successful_input_load p thread guard nextA O .a evalA
  have rawAeq : rawA=aPtr :=
    Except.ok.inj (ptrA.symm.trans (input_pointer_of_register p thread guard .a aPtr hga))
  subst rawA
  let sa := inputReadResult p thread guard .a a readA
  have hrunA : runState p profile thread O (current+3)=sa := runA.trans resultA
  have hsaStatus : sa.status=.running := by
    simpa only [sa,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hgs
  have hsaPC : sa.pc=41 := by
    change guard.pc+1=41
    rw [hgp]
  have hsaQuery : sa.query=s.query+1 := by
    change guard.query+1=s.query+1
    rw [hgq]
  have hsaB : sa.registers 52=some (.bits 64 bPtr) :=
    (input_read_register_frame p thread guard .a a readA 52 (by decide)).trans hgb
  have hsaStatusRun : (runState p profile thread O (current+3)).status=.running := by
    rw [hrunA];exact hsaStatus
  have beforeB := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (current+3) hexit hsaStatusRun
  obtain ⟨nextB,evalB,runB⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps (current+3) (inputLoad .b)
    hexit beforeB hsaStatusRun (by
      change program[(runState p profile thread O (current+3)).pc]?=some ⟨none,.load (inputLoad .b)⟩
      rw [hrunA,hsaPC];exact input_source_fetch .b)
  change runState p profile thread O (current+4)=nextB at runB
  change (runState p profile thread O (current+3)).evalLoad
    (geometry p) thread (memory p) O (inputLoad .b)=.ok nextB at evalB
  rw [hrunA] at evalB
  obtain ⟨rawB,b,readB,ptrB,oracleB,accessB,resultB⟩ := successful_input_load p thread sa nextB O .b evalB
  have rawBeq : rawB=bPtr :=
    Except.ok.inj (ptrB.symm.trans (input_pointer_of_register p thread sa .b bPtr hsaB))
  subst rawB
  let sb := inputReadResult p thread sa .b b readB
  have hrunB : runState p profile thread O (current+4)=sb := runB.trans resultB
  have hsbStatus : sb.status=.running := by
    simpa only [sb,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hsaStatus
  have hsbPC : sb.pc=42 := by
    change sa.pc+1=42
    rw [hsaPC]
  have hsbA : sb.registers 98=some (.real .f32 a) :=
    (input_read_register_frame p thread sa .b b readB 98 (by decide)).trans
      (input_read_destination p thread guard .a a readA)
  have hsbB : sb.registers 99=some (.real .f32 b) :=
    input_read_destination p thread sa .b b readB
  have unchanged (r : Register) (h0 : r≠3) (h19 : r≠98) (h20 : r≠99) :
      sb.registers r=s.registers r := by
    simp [sb,sa,inputReadResult,inputLoad,guard,loopGuarded,hactive,loopCompared,
      MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,h0,h19,h20]
  have htail := tail_run_of_reads p profile thread O sb a b acc aPtr bPtr stride j (current+4)
    hsbPC hsbStatus hsbA hsbB
    ((unchanged 100 (by decide) (by decide) (by decide)).trans hacc)
    ((unchanged 50 (by decide) (by decide) (by decide)).trans hpa)
    ((unchanged 52 (by decide) (by decide) (by decide)).trans hpb)
    ((unchanged 53 (by decide) (by decide) (by decide)).trans hstride)
    ((unchanged 18 (by decide) (by decide) (by decide)).trans hjreg) hrunB 5 (by decide)
  change runState p profile thread O (current+9)=tailPrefix sb a b acc aPtr bPtr stride j 5 at htail
  refine ⟨a,b,readA,readB,?_,?_,accessA,accessB,htail⟩
  · simpa only [hgq] using oracleA
  · simpa only [hsaQuery] using oracleB

theorem iteration_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) (hactive : loopInactive k j=false) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).pc=38 ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).status=s.status ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).query=s.query+2 ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).instruction=s.instruction+9 := by
  simp [iterationResult,tailPrefix,loopGuarded,hactive,loopCompared,inputReadResult,
    MachineState.write,MachineState.advance,MachineState.emitMemory,Nat.add_assoc]

theorem iteration_updated_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 100=
      some (.real .f32 (data.a*data.b+acc)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 50=some (.bits 64 (aPtr+4)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 52=some (.bits 64 (bPtr+stride)) ∧
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers 18=
      some (.bits 32 (BitVec.ofNat 32 (j+1))) :=
  tail_registers _ data.a data.b acc aPtr bPtr stride j

theorem iteration_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) (r : Register)
    (hactive : loopInactive k j=false)
    (h0 : r≠3) (h19 : r≠98) (h20 : r≠99)
    (h18 : r≠100) (h14 : r≠50) (h15 : r≠52) (h9 : r≠18) :
    (iterationResult p thread s k j data acc aPtr bPtr stride).registers r=s.registers r := by
  simp [iterationResult,tailPrefix,tailDst,inputReadResult,inputLoad,loopGuarded,hactive,
    loopCompared,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,
    h0,h19,h20,h18,h14,h15,h9]

theorem iteration_invariant (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (invariant : LoopInvariant s k j acc aPtr bPtr stride) (hj : j<k.toNat) :
    LoopInvariant (iterationResult p thread s k j data acc aPtr bPtr stride)
      k (j+1) (data.a*data.b+acc) (aPtr+4) (bPtr+stride) stride := by
  have active := loop_guard_active k j hj
  have frame := iteration_frame p thread s k j data acc aPtr bPtr stride active
  have updated := iteration_updated_registers p thread s k j data acc aPtr bPtr stride
  refine ⟨frame.1,frame.2.1.trans invariant.running,updated.2.2.2,?_,
    updated.1,updated.2.1,updated.2.2.1,?_⟩
  · exact (iteration_register_frame p thread s k j data acc aPtr bPtr stride 6 active
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans invariant.inner
  · exact (iteration_register_frame p thread s k j data acc aPtr bPtr stride 53 active
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans invariant.stride

theorem complete_iteration_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hcurrent : runState p profile thread O current=s)
    (invariant : LoopInvariant s k j acc aPtr bPtr stride) (hj : j<k.toNat) :
    ∃ data : IterationData,
      O s.query=.scalar (.real .f32 data.a) ∧
      O (s.query+1)=.scalar (.real .f32 data.b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB ∧
      runState p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr stride := by
  obtain ⟨a,b,readA,readB,ha,hb,accessA,accessB,hrun⟩ :=
    complete_loop_iteration p profile thread O steps current s k j acc aPtr bPtr stride
      hexit hcurrent invariant.pc invariant.running hj invariant.counter invariant.inner
      invariant.accumulator invariant.aPointer invariant.bPointer invariant.stride
  exact ⟨⟨a,b,readA,readB⟩,ha,hb,accessA,accessB,hrun⟩


#print axioms input_source_fetch
#print axioms successful_input_load
#print axioms input_read_frame
#print axioms accumulation_source_fetch
#print axioms actual_accumulation_fma
#print axioms input_pointer_of_register
#print axioms input_read_destination
#print axioms input_read_register_frame
#print axioms input_read_event
#print axioms complete_loop_iteration
#print axioms iteration_frame
#print axioms iteration_updated_registers
#print axioms iteration_register_frame
#print axioms iteration_invariant
#print axioms complete_iteration_data
end MoEExperts
