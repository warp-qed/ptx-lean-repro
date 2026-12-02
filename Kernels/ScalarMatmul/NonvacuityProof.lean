import Kernels.ScalarMatmul.CorrectnessProof

namespace ScalarMatmul
open PTX.Model

-- ForwardIteration
theorem run_iteration_of_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (hcurrent : runState p profile thread O current=s)
    (hpc : s.pc=27) (hs : s.status=.running) (hj : j<k.toNat)
    (hjreg : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hacc : s.registers 18=some (.real .f32 acc))
    (hpa : s.registers 14=some (.bits 64 aPtr))
    (hpb : s.registers 15=some (.bits 64 bPtr))
    (hstride : s.registers 16=some (.bits 64 stride))
    (data : IterationData)
    (oracleA : O s.query=.scalar (.real .f32 data.a))
    (oracleB : O (s.query+1)=.scalar (.real .f32 data.b))
    (accessA : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global aPtr
      ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA)
    (accessB : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global bPtr
      ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB) :
    runState p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr stride := by
  let guard := loopGuarded s k j
  have hactive := loop_guard_active k j hj
  have hguard : runState p profile thread O (current+2)=guard :=
    loop_guard_of_prefix p profile thread O s k j current hpc hs hjreg hk hcurrent
  have hgs : guard.status=.running := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hs]
  have hgp : guard.pc=29 := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,hpc]
  have hgq : guard.query=s.query := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance]
  have hga : guard.registers 14=some (.bits 64 aPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpa]
  have hgb : guard.registers 15=some (.bits 64 bPtr) := by
    simp [guard,loopGuarded,hactive,loopCompared,MachineState.write,MachineState.advance,PTX.put,hpb]
  let a:=data.a
  let b:=data.b
  let readA:=data.readA
  let readB:=data.readB
  have evalA:=actual_input_load p thread guard O .a aPtr a readA
    (input_pointer_of_register p thread guard .a aPtr hga)
    (by simpa only [hgq] using oracleA) accessA
  have hrunA : runState p profile thread O (current+3)=
      inputReadResult p thread guard .a a readA :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+2)
      guard (inputReadResult p thread guard .a a readA) (.load (inputLoad .a))
      hguard hgs (by rw [hgp];exact input_source_fetch .a) evalA
  let sa := inputReadResult p thread guard .a a readA
  have hsaStatus : sa.status=.running := by
    simpa only [sa,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hgs
  have hsaPC : sa.pc=30 := by
    change guard.pc+1=30
    rw [hgp]
  have hsaQuery : sa.query=s.query+1 := by
    change guard.query+1=s.query+1
    rw [hgq]
  have hsaB : sa.registers 15=some (.bits 64 bPtr) :=
    (input_read_register_frame p thread guard .a a readA 15 (by decide)).trans hgb
  have evalB:=actual_input_load p thread sa O .b bPtr b readB
    (input_pointer_of_register p thread sa .b bPtr hsaB)
    (by simpa only [hsaQuery] using oracleB) accessB
  have hrunB : runState p profile thread O (current+4)=
      inputReadResult p thread sa .b b readB :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+3)
      sa (inputReadResult p thread sa .b b readB) (.load (inputLoad .b))
      hrunA hsaStatus (by rw [hsaPC];exact input_source_fetch .b) evalB
  let sb := inputReadResult p thread sa .b b readB
  have hsbStatus : sb.status=.running := by
    simpa only [sb,inputReadResult,MachineState.write,MachineState.advance,MachineState.emitMemory] using hsaStatus
  have hsbPC : sb.pc=31 := by
    change sa.pc+1=31
    rw [hsaPC]
  have hsbA : sb.registers 19=some (.real .f32 a) :=
    (input_read_register_frame p thread sa .b b readB 19 (by decide)).trans
      (input_read_destination p thread guard .a a readA)
  have hsbB : sb.registers 20=some (.real .f32 b) :=
    input_read_destination p thread sa .b b readB
  have unchanged (r : Register) (h0 : r≠0) (h19 : r≠19) (h20 : r≠20) :
      sb.registers r=s.registers r := by
    simp [sb,sa,inputReadResult,inputLoad,guard,loopGuarded,hactive,loopCompared,
      MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,h0,h19,h20]
  have htail := tail_run_of_reads p profile thread O sb a b acc aPtr bPtr stride j (current+4)
    hsbPC hsbStatus hsbA hsbB
    ((unchanged 18 (by decide) (by decide) (by decide)).trans hacc)
    ((unchanged 14 (by decide) (by decide) (by decide)).trans hpa)
    ((unchanged 15 (by decide) (by decide) (by decide)).trans hpb)
    ((unchanged 16 (by decide) (by decide) (by decide)).trans hstride)
    ((unchanged 9 (by decide) (by decide) (by decide)).trans hjreg) hrunB 5 (by decide)
  change runState p profile thread O (current+9)=tailPrefix sb a b acc aPtr bPtr stride j 5 at htail
  exact htail

#print axioms run_iteration_of_data

-- ForwardHistory
theorem run_history_of_valid (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry : MachineState)
    (k : BitVec 32) (a0 b0 stride : BitVec 64)
    (base : LoopInvariant entry k 0 0 a0 b0 stride)
    (runEntry : runState p profile thread O 27=entry)
    (history : List IterationData)
    (valid : HistoryValid p thread O entry k a0 b0 stride history) :
    runState p profile thread O (27+9*history.length)=historyState p thread entry k a0 b0 stride history := by
  revert valid
  induction history with
  | nil=>
    intro valid
    exact runEntry
  | cons data earlier ih=>
    intro valid
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have invariant:=history_invariant p thread O entry k a0 b0 stride base earlier previousValid
    have previousRun:=ih previousValid
    have next:=run_iteration_of_data p profile thread O (27+9*earlier.length)
      (historyState p thread entry k a0 b0 stride earlier)
      k earlier.length (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride
      previousRun invariant.pc invariant.running hlt invariant.counter invariant.inner invariant.accumulator
      invariant.aPointer invariant.bPointer invariant.stride data hoa hob haccessA haccessB
    have hindex : 27+9*(data::earlier).length=(27+9*earlier.length)+9 := by simp;omega
    rw [hindex]
    exact next

#print axioms run_history_of_valid

-- ForwardFinish
theorem actual_output_store (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread outputStore.address=.ok raw)
    (hv : s.registers 18=some (.real .f32 value))
    (ha : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    s.evalStore (geometry p) thread (memory p) outputStore=.ok (outputResult p thread s access) := by
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.real .f32 value) := by
    simp [outputStore,MachineState.operand,hv]
  have hspace:=(actual_global4_shape p thread raw value access ha).1
  simp only [MachineState.evalStore]
  rw [hp]
  simp only [bind,Except.bind]
  rw [hop]
  simp [inputLoad,outputStore,MachineState.requireType,hop,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,ha,hspace,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,outputResult,
    pure,bind,Except.bind,Except.pure,Except.mapError]
theorem run_finish_of_access (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (k : BitVec 32) (acc : ℝ) (aPtr bPtr stride : BitVec 64)
    (row : BitVec 32) (colOffset cPtr : BitVec 64)
    (hcurrent : runState p profile thread O current=s)
    (invariant : LoopInvariant s k k.toNat acc aPtr bPtr stride)
    (hrow : s.registers 8=some (.bits 32 row))
    (hcol : s.registers 13=some (.bits 64 colOffset))
    (hcptr : s.registers 12=some (.bits 64 cPtr))
    (access : MemoryAccess SymbolicByte)
    (accessValid : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress row stride colOffset cPtr) ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access) :
    runState p profile thread O (current+8)=exitResult p thread (outputResult p thread
      (outputPrefix (loopGuarded s k k.toNat) row stride colOffset cPtr 4) access) := by
  let guard:=loopGuarded s k k.toNat
  have limit:=loop_guard_at_limit k
  have hguard : runState p profile thread O (current+2)=guard :=
    loop_guard_of_prefix p profile thread O s k k.toNat current invariant.pc invariant.running
      invariant.counter invariant.inner hcurrent
  have guardStatus : guard.status=.running := by
    simp [guard,loopGuarded,limit,loopCompared,MachineState.write,MachineState.advance,invariant.running]
  have guardPC : guard.pc=36 := by
    simp [guard,loopGuarded,limit]
  have guardReg (r : Register) (hr : r≠0) : guard.registers r=s.registers r := by
    simp [guard,loopGuarded,limit,loopCompared,MachineState.write,MachineState.advance,PTX.put,hr]
  have computedPrefix:=output_run_of_guard p profile thread O guard row stride colOffset cPtr (current+2)
    guardPC guardStatus
    ((guardReg 8 (by decide)).trans hrow)
    ((guardReg 16 (by decide)).trans invariant.stride)
    ((guardReg 13 (by decide)).trans hcol)
    ((guardReg 12 (by decide)).trans hcptr) hguard 4 (by decide)
  let storeState:=outputPrefix guard row stride colOffset cPtr 4
  have runStore : runState p profile thread O (current+6)=storeState := computedPrefix
  have frame:=output_prefix_frame guard row stride colOffset cPtr 4 (by decide)
  have storePC : storeState.pc=40 := by
    dsimp only [storeState]
    rw [frame.1,guardPC]
  have storeStatus : storeState.status=.running := frame.2.1.trans guardStatus
  have storeAcc : storeState.registers 18=some (.real .f32 acc) :=
    (output_prefix_registers guard row stride colOffset cPtr).2.trans
      ((guardReg 18 (by decide)).trans invariant.accumulator)
  have targetRegister : storeState.registers 17=
      some (.bits 64 (outputAddress row stride colOffset cPtr)) :=
    (output_prefix_registers guard row stride colOffset cPtr).1
  have targetPointer : storeState.memoryPointer (geometry p) thread outputStore.address=
      .ok (outputAddress row stride colOffset cPtr) := by
    simp [outputStore,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      targetRegister,pure,Except.pure,bind,Except.bind]
  have evalStore:=actual_output_store p thread storeState (outputAddress row stride colOffset cPtr)
    acc access targetPointer storeAcc accessValid
  have runExit : runState p profile thread O (current+7)=outputResult p thread storeState access :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+6)
      storeState (outputResult p thread storeState access) (.store outputStore)
      runStore storeStatus (by rw [storePC];rfl) evalStore
  have storedFrame:=output_result_frame p thread storeState access
  have exitStatus : (outputResult p thread storeState access).status=.running :=
    storedFrame.2.1.trans storeStatus
  have exitPC : (outputResult p thread storeState access).pc=41 := by
    rw [storedFrame.1,storePC]
  have hfinished:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+7)
    (outputResult p thread storeState access)
    (exitResult p thread (outputResult p thread storeState access)) (.scalar .exit)
    runExit exitStatus (by rw [exitPC];rfl) (by rfl)
  change runState p profile thread O (current+8)=_ at hfinished
  exact hfinished

#print axioms actual_output_store
#print axioms run_finish_of_access

-- ForwardDispatch
theorem run_parameters_of_answers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : ∀ slot,ParameterAnswer slot)
    (ho : ∀ slot,O slot.val=.scalar (answers slot).value) (count : Nat) (hc : count≤6) :
    runState p profile thread O count=parameterPrefix p thread answers count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<6:=by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    let s:=parameterPrefix p thread answers count
    obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread answers count (by omega)
    have hstep:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O count
      s (parameterResult p thread s slot (answers slot).value (answers slot).encoded (answers slot).size)
      (.load (parameterLoad slot)) (ih (by omega)) hs
      (by change program[(parameterPrefix p thread answers count).pc]?=_;rw [hpc];exact source_parameter_fetch slot)
      (actual_parameter_load p thread s slot (answers slot).value (answers slot).encoded
        (answers slot).size (answers slot).typed (answers slot).encoding O
        (by change O (parameterPrefix p thread answers count).query=_;rw [hq];exact ho slot))
    change runState p profile thread O (count+1)=_ at hstep
    rw [hstep]
    simp [parameterPrefix,hlt,slot,s]
#print axioms run_parameters_of_answers

theorem run_coordinates_of_parameters (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (hpc : s.pc=6) (hs : s.status=.running) (h6 : runState p profile thread O 6=s) :
    ∀ count,count≤8 →
      runState p profile thread O (6+count)=coordinatePrefix p thread s count := by
  intro count hc
  induction count with
  | zero=>exact h6
  | succ count ih=>
    let i : Fin 8:=⟨count,by omega⟩
    have frame:=coordinate_prefix_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (6+count)
      (coordinatePrefix p thread s count) (coordinatePrefix p thread s (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step p profile thread O s i)

#print axioms run_coordinates_of_parameters

-- ForwardActive
theorem run_active_path (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr cPtr : BitVec 64)
    (hpc : s.pc=6) (hs : s.status=.running)
    (hn : s.registers 2=some (.bits 32 n)) (hk : s.registers 3=some (.bits 32 k))
    (ha : s.registers 10=some (.bits 64 aPtr)) (hb : s.registers 11=some (.bits 64 bPtr))
    (hc : s.registers 12=some (.bits 64 cPtr))
    (hrow : rowInactive p thread m=false) (hcol : colInactive p thread n=false)
    (h18 : runState p profile thread O 18=afterColGuard p thread s m n)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (hlen : history.length=k.toNat)
    (hvalid : HistoryValid p thread O (initialPrefix p thread s m n k aPtr bPtr 9) k
      (aPtr+rowProduct p thread k*4) (bPtr+colBytes p thread) (strideBytes n) history)
    (access : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (strideBytes n) (colBytes p thread) cPtr)
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write) :
    runState p profile thread O (35+9*k.toNat)=
      exitResult p thread (outputResult p thread
        (outputPrefix (loopGuarded
          (historyState p thread (initialPrefix p thread s m n k aPtr bPtr 9) k
            (aPtr+rowProduct p thread k*4) (bPtr+colBytes p thread) (strideBytes n) history) k k.toNat)
          (rowWord p thread) (strideBytes n) (colBytes p thread) cPtr 4) write) := by
  let entry:=initialPrefix p thread s m n k aPtr bPtr 9
  let a0:=aPtr+rowProduct p thread k*4
  let b0:=bPtr+colBytes p thread
  let stride:=strideBytes n
  obtain ⟨runEntry,base⟩:=active_loop_entry p profile thread O s m n k aPtr bPtr
    hpc hs hn hk ha hb hrow hcol h18
  have runHistory : runState p profile thread O (27+9*k.toNat)=
      historyState p thread entry k a0 b0 stride history := by
    simpa only [hlen] using run_history_of_valid p profile thread O entry k a0 b0 stride base runEntry history hvalid
  have invariant:=history_invariant p thread O entry k a0 b0 stride base history hvalid
  have atLimit : LoopInvariant (historyState p thread entry k a0 b0 stride history)
      k k.toNat (historyAccumulator history)
      (pointerAfter a0 4 k.toNat) (pointerAfter b0 stride k.toNat) stride := by
    simpa only [hlen] using invariant
  have preserved (r : Register) (h0 : r≠0) (h19 : r≠19) (h20 : r≠20)
      (h18 : r≠18) (h14 : r≠14) (h15 : r≠15) (h9 : r≠9) :
      (historyState p thread entry k a0 b0 stride history).registers r=entry.registers r :=
    history_register_frame p thread O entry k a0 b0 stride history hvalid r h0 h19 h20 h18 h14 h15 h9
  have registers:=initial_loop_registers p thread s m n k aPtr bPtr hrow hcol
  have histRow : (historyState p thread entry k a0 b0 stride history).registers 8=
      some (.bits 32 (rowWord p thread)) :=
    (preserved 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      registers.2.2.2.2.2.2.2
  have histCol : (historyState p thread entry k a0 b0 stride history).registers 13=
      some (.bits 64 (colBytes p thread)) :=
    (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      registers.2.2.1
  have histCPtr : (historyState p thread entry k a0 b0 stride history).registers 12=
      some (.bits 64 cPtr) :=
    (preserved 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((initial_keeps_parameter_registers p thread s m n k aPtr bPtr 2 hrow hcol).trans hc)
  have finish:=run_finish_of_access p profile thread O (27+9*k.toNat)
    (historyState p thread entry k a0 b0 stride history) k (historyAccumulator history)
    (pointerAfter a0 4 k.toNat) (pointerAfter b0 stride k.toNat) stride
    (rowWord p thread) (colBytes p thread) cPtr runHistory atLimit histRow histCol histCPtr write access
  have hindex : 27+9*k.toNat+8=35+9*k.toNat := by omega
  rw [hindex] at finish
  exact finish

#print axioms run_active_path

-- ForwardThread
theorem run_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (d : ThreadData)
    (hd : d.Valid p thread O) (hOracle : d.ParameterOracle O) :
    runState p profile thread O d.steps=d.finalState p thread := by
  let raw:=d.parameters
  let s:=raw.state p thread
  have run6 : runState p profile thread O 6=s :=
    run_parameters_of_answers p profile thread O raw.answers hOracle 6 (by decide)
  obtain ⟨hpc,hs,hq,hi⟩:=raw_parameter_frame raw p thread
  obtain ⟨ha,hb,hc,hm,hn,hk⟩:=raw_parameter_registers raw p thread
  have run14:=run_coordinates_of_parameters p profile thread O s hpc hs run6 8 (by decide)
  have run16:=row_guard_of_coordinate_prefix p profile thread O s raw.m hpc hs hm run14
  cases ho : d.outcome with
  | rowOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho] at valid
    have result:=row_out_of_range_exits p profile thread O s raw.m hs valid run16
    simpa only [ThreadData.steps,ThreadData.finalState,ho] using result
  | colOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho] at valid
    have run18:=col_guard_of_row_prefix p profile thread O s raw.m raw.n hpc hs hn valid.1 run16
    have result:=col_out_of_range_exits p profile thread O s raw.m raw.n hs valid.1 valid.2 run18
    simpa only [ThreadData.steps,ThreadData.finalState,ho] using result
  | active history write=>
    have valid:=hd
    simp only [ThreadData.Valid,ho] at valid
    obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=valid
    have run18:=col_guard_of_row_prefix p profile thread O s raw.m raw.n hpc hs hn hrow run16
    have result:=run_active_path p profile thread O s raw.m raw.n raw.k raw.aPtr raw.bPtr raw.cPtr
      hpc hs hn hk ha hb hc hrow hcol run18 history write hlen hhistory haccess
    simpa only [ThreadData.steps,ThreadData.finalState,ho,RawParameters.loopEnd,
      RawParameters.entry,RawParameters.a0,RawParameters.b0,RawParameters.stride] using result

theorem thread_data_exited (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) :
    (d.finalState p thread).status=.exited := by
  cases ho : d.outcome <;> simp [ThreadData.finalState,ho,exitResult]

#print axioms run_thread_data
#print axioms thread_data_exited

-- WitnessOracle
def expectedParameterValue (p : Params) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.a | 1=>.bits 64 p.b | 2=>.bits 64 p.c
  | 3=>.bits 32 p.m | 4=>.bits 32 p.n | _=>.bits 32 p.k

def expectedParameterEncoding (p : Params) (slot : ParameterSlot) : EncodedScalar :=
  match slot.val with
  | 0=>⟨8,by decide,integerBytes 8 p.a⟩
  | 1=>⟨8,by decide,integerBytes 8 p.b⟩
  | 2=>⟨8,by decide,integerBytes 8 p.c⟩
  | 3=>⟨4,by decide,integerBytes 4 p.m⟩
  | 4=>⟨4,by decide,integerBytes 4 p.n⟩
  | _=>⟨4,by decide,integerBytes 4 p.k⟩

def witnessAnswer (p : Params) (slot : ParameterSlot) : ParameterAnswer slot where
  value:=expectedParameterValue p slot
  encoded:=expectedParameterEncoding p slot
  size:=by fin_cases slot <;> rfl
  typed:=by fin_cases slot <;> rfl
  encoding:=by fin_cases slot <;> rfl

def witnessParameters (p : Params) : RawParameters where
  answers:=witnessAnswer p
  aPtr:=p.a
  bPtr:=p.b
  cPtr:=p.c
  m:=p.m
  n:=p.n
  k:=p.k
  aValue:=rfl
  bValue:=rfl
  cValue:=rfl
  mValue:=rfl
  nValue:=rfl
  kValue:=rfl

noncomputable def witnessOracle (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (thread : ThreadCoord (geometry p)) : Oracle := fun query=>
  if h : query<6 then .scalar ((witnessAnswer p ⟨query,h⟩).value)
  else if hr : row p thread<p.m.toNat then
    if hc : col p thread<p.n.toNat then
      if hj : (query-6)/2<p.k.toNat then
        if (query-6)%2=0 then .scalar (.real .f32 (a ⟨row p thread,hr⟩ ⟨(query-6)/2,hj⟩))
        else .scalar (.real .f32 (b ⟨(query-6)/2,hj⟩ ⟨col p thread,hc⟩))
      else .scalar (.bits 32 0)
    else .scalar (.bits 32 0)
  else .scalar (.bits 32 0)

theorem witness_parameter_oracle (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    witnessOracle p a b thread slot.val=.scalar ((witnessAnswer p slot).value) := by
  simp [witnessOracle,slot.isLt]

theorem witness_oracle_a (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin p.k.toNat) :
    witnessOracle p a b thread (6+2*j.val)=.scalar (.real .f32 (a ⟨row p thread,hr⟩ j)) := by
  have hge : ¬6+2*j.val<6:=by omega
  have hsub : 6+2*j.val-6=2*j.val:=by omega
  have hdiv : (2*j.val)/2=j.val:=by omega
  have hmod : (2*j.val)%2=0:=by omega
  simp [witnessOracle,hge,hr,hc,hsub,hdiv,hmod,j.isLt]

theorem witness_oracle_b (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) (j : Fin p.k.toNat) :
    witnessOracle p a b thread (6+2*j.val+1)=.scalar (.real .f32 (b j ⟨col p thread,hc⟩)) := by
  have hge : ¬6+2*j.val+1<6:=by omega
  have hsub : 6+2*j.val+1-6=2*j.val+1:=by omega
  have hdiv : (2*j.val+1)/2=j.val:=by omega
  have hmod : (2*j.val+1)%2≠0:=by omega
  simp [witnessOracle,hge,hr,hc,hsub,hdiv,hmod,j.isLt]

#print axioms witness_parameter_oracle
#print axioms witness_oracle_a
#print axioms witness_oracle_b

-- WitnessHistory
theorem active_guards_of_bounds (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    rowInactive p thread p.m=false ∧ colInactive p thread p.n=false := by
  have hrow : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
  have hcol : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.colNoWrap
  constructor
  · change decide (p.m.toNat≤(rowWord p thread).toNat)=false
    simp [hrow,Nat.not_le.mpr hr]
  · change decide (p.n.toNat≤(colWord p thread).toNat)=false
    simp [hcol,Nat.not_le.mpr hc]

noncomputable def witnessIteration (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (j : Fin p.k.toNat) : IterationData :=
  ⟨a ⟨row p thread,hr⟩ j,b j ⟨col p thread,hc⟩,
    bufferAccess p .a ⟨row p thread*p.k.toNat+j.val,matrix_cell_lt hr j.isLt⟩
      (a ⟨row p thread,hr⟩ j) (pre.noWrap .a),
    bufferAccess p .b ⟨j.val*p.n.toNat+col p thread,matrix_cell_lt j.isLt hc⟩
      (b j ⟨col p thread,hc⟩) (pre.noWrap .b)⟩

theorem witness_iteration_access (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (j : Fin p.k.toNat) :
    let data:=witnessIteration p initial a b pre thread hr hc j
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (pointerAfter (p.a+rowProduct p thread p.k*4) 4 j.val)
      ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA ∧
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (pointerAfter (p.b+colBytes p thread) (strideBytes p.n) j.val)
      ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB := by
  dsimp only
  rw [input_a_pointer_closed p thread pre.rowNoWrap,input_b_pointer_closed p thread pre.colNoWrap]
  exact ⟨buffer_access_valid p initial a b pre thread .a
      ⟨row p thread*p.k.toNat+j.val,matrix_cell_lt hr j.isLt⟩ (a ⟨row p thread,hr⟩ j),
    buffer_access_valid p initial a b pre thread .b
      ⟨j.val*p.n.toNat+col p thread,matrix_cell_lt j.isLt hc⟩ (b j ⟨col p thread,hc⟩)⟩

noncomputable def witnessHistory (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    (count : Nat) → count≤p.k.toNat → List IterationData
  | 0,_=>[]
  | count+1,h=>witnessIteration p initial a b pre thread hr hc ⟨count,by omega⟩::
      witnessHistory p initial a b pre thread hr hc count (by omega)

theorem witness_history_length (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (count : Nat) (hcount : count≤p.k.toNat) :
    (witnessHistory p initial a b pre thread hr hc count hcount).length=count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    simp only [witnessHistory,List.length_cons,ih (by omega)]

theorem witness_history_valid (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (count : Nat) (hcount : count≤p.k.toNat) :
    HistoryValid p thread (witnessOracle p a b thread) ((witnessParameters p).entry p thread)
      p.k ((witnessParameters p).a0 p thread) ((witnessParameters p).b0 p thread) (strideBytes p.n)
      (witnessHistory p initial a b pre thread hr hc count hcount) := by
  induction count with
  | zero=>trivial
  | succ count ih=>
    have hlt : count<p.k.toNat:=by omega
    let previous:=witnessHistory p initial a b pre thread hr hc count (by omega)
    have previousValid:=ih (by omega)
    have hlen : previous.length=count:=witness_history_length p initial a b pre thread hr hc count (by omega)
    obtain ⟨hrow,hcol⟩:=active_guards_of_bounds p initial a b pre thread hr hc
    have entryMeta:=raw_entry_metadata (witnessParameters p) p thread hrow hcol
    have histMeta:=history_metadata p thread (witnessOracle p a b thread) ((witnessParameters p).entry p thread)
      p.k ((witnessParameters p).a0 p thread) ((witnessParameters p).b0 p thread)
      (strideBytes p.n) previous previousValid
    have hquery : (historyState p thread ((witnessParameters p).entry p thread)
        p.k ((witnessParameters p).a0 p thread) ((witnessParameters p).b0 p thread)
        (strideBytes p.n) previous).query=6+2*count := by
      rw [histMeta.1,entryMeta.1,hlen]
    change HistoryValid p thread (witnessOracle p a b thread) ((witnessParameters p).entry p thread)
      p.k ((witnessParameters p).a0 p thread) ((witnessParameters p).b0 p thread) (strideBytes p.n)
      (witnessIteration p initial a b pre thread hr hc ⟨count,hlt⟩::previous)
    refine ⟨previousValid,by rw [hlen];exact hlt,?_,?_,?_,?_⟩
    · rw [hquery]
      exact witness_oracle_a p a b thread hr hc ⟨count,hlt⟩
    · rw [hquery]
      exact witness_oracle_b p a b thread hr hc ⟨count,hlt⟩
    · simpa only [hlen,RawParameters.a0,witnessParameters] using
        (witness_iteration_access p initial a b pre thread hr hc ⟨count,hlt⟩).1
    · simpa only [hlen,RawParameters.b0,witnessParameters] using
        (witness_iteration_access p initial a b pre thread hr hc ⟨count,hlt⟩).2

#print axioms active_guards_of_bounds
#print axioms witness_iteration_access
#print axioms witness_history_length
#print axioms witness_history_valid

-- WitnessData
noncomputable def witnessData (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : ThreadData where
  parameters:=witnessParameters p
  outcome:=
    if hr : row p thread<p.m.toNat then
      if hc : col p thread<p.n.toNat then
        let history:=witnessHistory p initial a b pre thread hr hc p.k.toNat (by omega)
        .active history (bufferAccess p .c (outputCell p thread hr hc)
          (historyAccumulator history) (pre.noWrap .c))
      else .colOut
    else .rowOut

theorem witness_data_parameter_oracle (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (witnessData p initial a b pre thread).ParameterOracle (witnessOracle p a b thread) := by
  intro slot
  exact witness_parameter_oracle p a b thread slot

theorem witness_data_valid (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (witnessData p initial a b pre thread).Valid p thread (witnessOracle p a b thread) := by
  have hrowword : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
  have hcolword : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.colNoWrap
  unfold ThreadData.Valid witnessData
  split_ifs with hr hc
  · obtain ⟨hrow,hcol⟩:=active_guards_of_bounds p initial a b pre thread hr hc
    refine ⟨hrow,hcol,witness_history_length p initial a b pre thread hr hc p.k.toNat (by omega),
      witness_history_valid p initial a b pre thread hr hc p.k.toNat (by omega),?_⟩
    change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c)
      ⟨4,by decide,realBytes .f32 _⟩ 4=.ok _
    rw [output_pointer_closed p thread pre.rowNoWrap pre.colNoWrap]
    exact buffer_access_valid p initial a b pre thread .c (outputCell p thread hr hc) _
  · constructor
    · change decide (p.m.toNat≤(rowWord p thread).toNat)=false
      simp [hrowword,Nat.not_le.mpr hr]
    · change decide (p.n.toNat≤(colWord p thread).toNat)=true
      simp [hcolword,Nat.le_of_not_lt hc]
  · change decide (p.m.toNat≤(rowWord p thread).toNat)=true
    simp [hrowword,Nat.le_of_not_lt hr]

theorem witness_thread_run (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    runState p profile thread (witnessOracle p a b thread)
      (witnessData p initial a b pre thread).steps=(witnessData p initial a b pre thread).finalState p thread :=
  run_thread_data p profile thread (witnessOracle p a b thread) (witnessData p initial a b pre thread)
    (witness_data_valid p initial a b pre thread) (witness_data_parameter_oracle p initial a b pre thread)

theorem witness_thread_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (runState p profile thread (witnessOracle p a b thread)
      (witnessData p initial a b pre thread).steps).status=.exited := by
  rw [witness_thread_run]
  exact thread_data_exited p thread (witnessData p initial a b pre thread)

#print axioms witness_data_parameter_oracle
#print axioms witness_data_valid
#print axioms witness_thread_run
#print axioms witness_thread_complete

-- WitnessObserved
noncomputable def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ExecutionCandidate (kernel p profile initial) :=
  ⟨witnessOracle p a b,fun thread=>(witnessData p initial a b pre thread).steps⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (witnessExecution p profile initial a b pre).Complete := by
  intro thread
  exact witness_thread_complete p profile initial a b pre thread

abbrev ObservationPair (p : Params) := (buffer : Buffer) × Fin (4*p.elements buffer)

def observationSite (p : Params) (pair : ObservationPair p) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨allocation pair.1,pair.2.val⟩⟩

def observationPairs (p : Params) : List (ObservationPair p) :=
  ([.a,.b,.c] : List Buffer).flatMap fun buffer=>
    (List.finRange (4*p.elements buffer)).map fun i=>(⟨buffer,i⟩ : ObservationPair p)

def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (4*p.elements buffer)) :
    (⟨buffer,i⟩ : ObservationPair p)∈observationPairs p := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : ObservationPair p=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,allocation]
  subst yb
  have hi : xi=yi:=Fin.ext ho
  subst yi;rfl

theorem observation_pairs_unique (p : Params) : (observationPairs p).Nodup := by
  change (observationPairs p).Pairwise (·≠·)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro buffer hbuffer
    exact (List.nodup_finRange (4*p.elements buffer)).map (by
      intro i j h
      cases h
      rfl)
  · apply List.Pairwise.imp _ (show ([Buffer.a,.b,.c] : List Buffer).Pairwise (·≠·) by decide)
    intro first last hne x hx y hy heq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hy
    exact hne (congrArg Sigma.fst heq)

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [observationSites,List.map_map]
  exact (observation_pairs_unique p).map (observation_physical_injective p)

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical∈(observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      have hi : offset.toNat-p.a.toNat<4*p.elements .a:=by omega
      let i : Fin (4*p.elements .a):=⟨offset.toNat-p.a.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p ⟨.a,i⟩,
        List.mem_map.mpr ⟨⟨.a,i⟩,observation_pair_mem p .a i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        have hi : offset.toNat-p.b.toNat<4*p.elements .b:=by omega
        let i : Fin (4*p.elements .b):=⟨offset.toNat-p.b.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p ⟨.b,i⟩,
          List.mem_map.mpr ⟨⟨.b,i⟩,observation_pair_mem p .b i,rfl⟩,rfl⟩
      · split at h
        · rename_i hmem
          have hi : offset.toNat-p.c.toNat<4*p.elements .c:=by omega
          let i : Fin (4*p.elements .c):=⟨offset.toNat-p.c.toNat,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p ⟨.c,i⟩,
            List.mem_map.mpr ⟨⟨.c,i⟩,observation_pair_mem p .c i,rfl⟩,rfl⟩
        · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) : GlobalObservationDomain (memory p).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial a b pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover p

noncomputable def resultMemory (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) : InitialMemory := fun byte=>
  if byte.allocation=2 then
    if hi : byte.offset<4*(p.m.toNat*p.n.toNat) then
      matrixByte p.m.toNat p.n.toNat (product p a b) ⟨byte.offset,hi⟩
    else initial byte
  else initial byte

noncomputable def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ObservedExecution (kernel p profile initial) :=
  ⟨witnessExecution p profile initial a b pre,observationDomain p initial a b pre,resultMemory p initial a b⟩

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial a b pre).threadEvents thread=
      (witnessData p initial a b pre thread).events p thread := by
  change (runState p profile thread (witnessOracle p a b thread)
    (witnessData p initial a b pre thread).steps).events=_
  rw [witness_thread_run,thread_data_events _ p thread (witnessOracle p a b thread)
    (witness_data_valid p initial a b pre thread)]

#print axioms witness_execution_complete
#print axioms observation_pair_mem
#print axioms observation_physical_injective
#print axioms observation_pairs_unique
#print axioms observation_sites_unique
#print axioms observation_sites_cover
#print axioms witness_thread_events

end ScalarMatmul
