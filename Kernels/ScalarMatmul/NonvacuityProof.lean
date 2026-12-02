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

-- WitnessEventRange
def sameThreadIncreasing (x y : Event SymbolicByte) : Prop :=
  ∀ first last,x.programPoint=some first → y.programPoint=some last →
    first.thread=last.thread → first.instruction<last.instruction

theorem history_event_range (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List IterationData) (event : Event SymbolicByte)
    (hmem : event∈historyEvents p thread base history) :
    ∃ (point : Nat) (access : MemoryAccess SymbolicByte),
      event=inputEvent p thread point access ∧ base+2≤point ∧ point<base+9*history.length := by
  induction history with
  | nil=>simp [historyEvents] at hmem
  | cons data earlier ih=>
    simp only [historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with previous | rfl | rfl
    · obtain ⟨point,access,he,hl,hu⟩:=ih previous
      exact ⟨point,access,he,hl,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+2,data.readA,rfl,by omega,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+3,data.readB,rfl,by omega,by simp only [List.length_cons];omega⟩

theorem history_events_increasing (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List IterationData) :
    (historyEvents p thread base history).Pairwise sameThreadIncreasing := by
  induction history with
  | nil=>simp [historyEvents]
  | cons data earlier ih=>
    apply List.pairwise_append.mpr
    refine ⟨ih,?_,?_⟩
    · simp [sameThreadIncreasing,inputEvent,Event.programPoint,EventOrigin.programPoint]
    · intro x hx y hy first last hfirst hlast heq
      obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread base earlier x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl <;> cases hfirst <;> cases hlast <;> dsimp only at ⊢ <;> omega

theorem data_events_program_owner (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event∈d.events p thread)
    (point : ProgramPoint) (hp : event.programPoint=some point) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 := by
  simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with ((rfl | hpar) | hbody)
  · cases hp;exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    cases hp;exact ⟨rfl,rfl,rfl⟩
  · cases ho : d.outcome with
    | rowOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event;cases hp;exact ⟨rfl,rfl,rfl⟩
    | colOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event;cases hp;exact ⟨rfl,rfl,rfl⟩
    | active history write=>
      simp only [ho,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hbody
      rcases hbody with hread | rfl | rfl
      · obtain ⟨i,access,rfl,hl,hu⟩:=history_event_range p thread 28 history event hread
        cases hp;exact ⟨rfl,rfl,rfl⟩
      · cases hp;exact ⟨rfl,rfl,rfl⟩
      · cases hp;exact ⟨rfl,rfl,rfl⟩

#print axioms history_event_range
#print axioms history_events_increasing
#print axioms data_events_program_owner

-- WitnessIncreasing
theorem data_events_increasing (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (O : Oracle) (valid : d.Valid p thread O) :
    (d.events p thread).Pairwise sameThreadIncreasing := by
  let firstEvents : List (Event SymbolicByte):=
    [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++parameterEvents d.parameters p thread
  let body : List (Event SymbolicByte):=
    match d.outcome with
    | .rowOut=>[exitEvent p thread 17]
    | .colOut=>[exitEvent p thread 19]
    | .active history write=>historyEvents p thread 28 history++
        [outputEvent p thread (34+9*d.parameters.k.toNat) write,
          exitEvent p thread (35+9*d.parameters.k.toNat)]
  have firstIncreasing : firstEvents.Pairwise sameThreadIncreasing := by
    simp [firstEvents,parameterEvents,List.finRange,sameThreadIncreasing,parameterEvent,
      Event.programPoint,EventOrigin.programPoint]
  have firstRange (x : Event SymbolicByte) (hx : x∈firstEvents)
      (point : ProgramPoint) (hp : x.programPoint=some point) : point.instruction≤6 := by
    simp only [firstEvents,List.mem_append,List.mem_singleton] at hx
    rcases hx with rfl | hparam
    · cases hp;dsimp only;decide
    · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hparam
      cases hp
      change slot.val+1≤6
      exact slot.isLt
  have bodyRange (x : Event SymbolicByte) (hx : x∈body)
      (point : ProgramPoint) (hp : x.programPoint=some point) : 17≤point.instruction := by
    cases ho : d.outcome with
    | rowOut=>
      simp only [body,ho,List.mem_singleton] at hx
      subst x;cases hp;dsimp only;decide
    | colOut=>
      simp only [body,ho,List.mem_singleton] at hx
      subst x;cases hp;dsimp only;decide
    | active history write=>
      simp only [body,ho,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with hread | rfl | rfl
      · obtain ⟨i,access,rfl,hl,hu⟩:=history_event_range p thread 28 history x hread
        have heq : (⟨(geometry p).threadId thread,i,0,0⟩ : ProgramPoint)=point:=Option.some.inj hp
        rw [←heq]
        dsimp only
        omega
      · cases hp;change 17≤34+9*d.parameters.k.toNat;omega
      · cases hp;change 17≤35+9*d.parameters.k.toNat;omega
  have bodyIncreasing : body.Pairwise sameThreadIncreasing := by
    cases ho : d.outcome with
    | rowOut=>simp [body,ho]
    | colOut=>simp [body,ho]
    | active history write=>
      have hd:=valid
      simp only [ThreadData.Valid,ho] at hd
      obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=hd
      simp only [body,ho]
      change (historyEvents p thread 28 history++
        [outputEvent p thread (34+9*d.parameters.k.toNat) write,
          exitEvent p thread (35+9*d.parameters.k.toNat)]).Pairwise sameThreadIncreasing
      apply List.pairwise_append.mpr
      refine ⟨history_events_increasing p thread 28 history,?_,?_⟩
      · simp [sameThreadIncreasing,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
      · intro x hx y hy first last hfirst hlast heq
        obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread 28 history x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl <;> cases hfirst <;> cases hlast <;>
          dsimp only at ⊢ <;> rw [hlen] at hu <;> omega
  change (firstEvents++body).Pairwise sameThreadIncreasing
  apply List.pairwise_append.mpr
  refine ⟨firstIncreasing,bodyIncreasing,?_⟩
  intro x hx y hy first last hfirst hlast heq
  have hf:=firstRange x hx first hfirst
  have hl:=bodyRange y hy last hlast
  omega

#print axioms data_events_increasing

-- WitnessOrder
theorem witness_raw_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (witnessExecution p profile initial a b pre).events.Pairwise sameThreadIncreasing := by
  change ((geometry p).threadCoords.flatMap
    (witnessExecution p profile initial a b pre).threadEvents).Pairwise sameThreadIncreasing
  apply List.pairwise_flatMap.mpr
  constructor
  · intro thread ht
    rw [witness_thread_events p profile initial a b pre thread]
    exact data_events_increasing p thread _ (witnessOracle p a b thread)
      (witness_data_valid p initial a b pre thread)
  · apply List.Pairwise.imp _ (geometry p).threadCoords_nodup
    intro first last hne x hx y hy firstPoint lastPoint hxa hyb heq
    rw [witness_thread_events p profile initial a b pre first] at hx
    rw [witness_thread_events p profile initial a b pre last] at hy
    have hfirst:=(data_events_program_owner p first _ x hx firstPoint hxa).1
    have hlast:=(data_events_program_owner p last _ y hy lastPoint hyb).1
    exact False.elim (hne ((geometry p).threadId_injective (hfirst.symm.trans (heq.trans hlast))))

theorem witness_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (witnessObserved p profile initial a b pre).events.Pairwise sameThreadIncreasing := by
  let e:=witnessObserved p profile initial a b pre
  have hobs : e.observerEvents.Pairwise sameThreadIncreasing := by
    unfold ObservedExecution.observerEvents
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b first last hfirst hlast heq
    cases hfirst
  have hobsnone (event : Event SymbolicByte) (he : event ∈ e.observerEvents) : event.programPoint=none := by
    obtain ⟨site,hs,rfl⟩:=List.mem_map.mp he
    rfl
  change e.events.Pairwise sameThreadIncreasing
  unfold ObservedExecution.events
  apply List.pairwise_append.mpr
  refine ⟨?_,hobs,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨by simp,witness_raw_increasing p profile initial a b pre,?_⟩
      intro x hx y hy a b hxa hyb heq
      have hxeq:=List.mem_singleton.mp hx
      subst x
      cases hxa
    · intro x hx y hy a b hxa hyb heq
      have hyeq:=List.mem_singleton.mp hy
      subst y
      cases hyb
  · intro x hx y hy a b hxa hyb heq
    rw [hobsnone y hy] at hyb
    cases hyb
#print axioms witness_raw_increasing
#print axioms witness_events_increasing


theorem witness_program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((witnessObserved p profile initial a b pre).toGraph rf co sc).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (witness_events_increasing p profile initial a b pre)
  intro x y hxy first hfirst last hlast heq
  subst last
  have hbad:=hxy first first hfirst hlast rfl
  omega

theorem witness_po_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).po x y) :
    x<y := by
  let g:=(witnessObserved p profile initial a b pre).toGraph rf co sc
  obtain ⟨first,last,hfirst,hlast,hbefore⟩:=h
  change g.programPoint x=some first at hfirst
  change g.programPoint y=some last at hlast
  have hne : x≠y := by
    intro heq;subst y
    exact first.before_irreflexive (by
      have hp : first=last:=Option.some.inj (hfirst.symm.trans hlast)
      simpa only [hp] using hbefore)
  by_contra hnot
  have hrev : y<x:=by omega
  cases hx : g.event? x with
  | none=>simp [ExecutionGraph.programPoint,hx] at hfirst
  | some ex=>
    cases hy : g.event? y with
    | none=>simp [ExecutionGraph.programPoint,hy] at hlast
    | some ey=>
      simp only [ExecutionGraph.programPoint,hx,Option.bind_some] at hfirst
      simp only [ExecutionGraph.programPoint,hy,Option.bind_some] at hlast
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hx
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hy
      have hpair:=(witness_events_increasing p profile initial a b pre).rel_getElem_of_lt hyb hxb hrev
      rw [hyval,hxval] at hpair
      have hbad:=hpair last first hlast hfirst hbefore.1.symm
      have hb:=hbefore.2
      omega
#print axioms witness_program_points_unique
#print axioms witness_po_forward

-- WitnessBasic
theorem data_events_basic (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event∈d.events p thread) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with ((rfl | hpar) | hbody)
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,parameterEvent,EventOrigin.participant]
  · cases ho : d.outcome with
    | rowOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event
      simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,exitEvent]
    | colOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event
      simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,exitEvent]
    | active history write=>
      simp only [ho,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hbody
      rcases hbody with hread | rfl | rfl
      · obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread 28 history event hread
        simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,inputEvent,EventOrigin.participant]
      · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,outputEvent,EventOrigin.participant]
      · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,exitEvent]

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial a b pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ observationSites p,event=
      observerEvent (geometry p).launch site (resultMemory p initial a b site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial a b pre).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial a b pre).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial a b pre).threadEvents thread at ht
    rw [witness_thread_events p profile initial a b pre thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial a b pre rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic



#print axioms data_events_basic

-- WitnessValues
theorem witness_any_data_parameters (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (ha : d.ParameterOracle (witnessOracle p a b thread)) :
    d.parameters.aPtr=p.a ∧ d.parameters.bPtr=p.b ∧ d.parameters.cPtr=p.c ∧
    d.parameters.m=p.m ∧ d.parameters.n=p.n ∧ d.parameters.k=p.k := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 0).trans (congrArg OracleValue.scalar d.parameters.aValue)).symm.trans
      (witness_parameter_oracle p a b thread 0)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 1).trans (congrArg OracleValue.scalar d.parameters.bValue)).symm.trans
      (witness_parameter_oracle p a b thread 1)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha 2).trans (congrArg OracleValue.scalar d.parameters.cValue)).symm.trans
      (witness_parameter_oracle p a b thread 2)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 3).trans (congrArg OracleValue.scalar d.parameters.mValue)).symm.trans
      (witness_parameter_oracle p a b thread 3)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 4).trans (congrArg OracleValue.scalar d.parameters.nValue)).symm.trans
      (witness_parameter_oracle p a b thread 4)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha 5).trans (congrArg OracleValue.scalar d.parameters.kValue)).symm.trans
      (witness_parameter_oracle p a b thread 5)

theorem witness_history_product (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (raw : RawParameters) (hk : raw.k=p.k)
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (entryQuery : (raw.entry p thread).query=6)
    (history : List IterationData)
    (valid : HistoryValid p thread (witnessOracle p a b thread) (raw.entry p thread)
      raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride history) :
    historyAccumulator history=
      partialProduct p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ history.length := by
  revert valid
  induction history with
  | nil=>
    intro valid
    simp [historyAccumulator,partial_product_zero]
  | cons data earlier ih=>
    intro valid
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have hj : earlier.length<p.k.toNat:=by simpa only [hk] using hlt
    have hframe:=history_metadata p thread (witnessOracle p a b thread) (raw.entry p thread)
      raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride earlier previousValid
    have hquery : (historyState p thread (raw.entry p thread)
        raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride earlier).query=6+2*earlier.length := by
      rw [hframe.1,entryQuery]
    rw [hquery] at hoa hob
    have hA := hoa.symm.trans (witness_oracle_a p a b thread hr hc ⟨earlier.length,hj⟩)
    have hB := hob.symm.trans (witness_oracle_b p a b thread hr hc ⟨earlier.length,hj⟩)
    have haValue : data.a=a ⟨row p thread,hr⟩ ⟨earlier.length,hj⟩ := by
      simpa only [OracleValue.scalar.injEq,Scalar.real.injEq,true_and] using hA
    have hbValue : data.b=b ⟨earlier.length,hj⟩ ⟨col p thread,hc⟩ := by
      simpa only [OracleValue.scalar.injEq,Scalar.real.injEq,true_and] using hB
    rw [historyAccumulator,haValue,hbValue,ih previousValid]
    exact (partial_product_step p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ earlier.length hj).symm

#print axioms witness_any_data_parameters
#print axioms witness_history_product

-- WitnessOutputValues
theorem witness_any_active_output_access (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (witnessOracle p a b thread)) (ha : d.ParameterOracle (witnessOracle p a b thread))
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
      (hi : row p thread*p.n.toNat+col p thread<p.elements .c),
      write=bufferAccess p .c ⟨row p thread*p.n.toNat+col p thread,hi⟩
        (historyAccumulator history) (pre.noWrap .c) := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    witness_any_data_parameters p a b thread d ha
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,hwrite⟩:=valid
  rw [hm] at hrow
  rw [hn] at hcol
  have hr:=active_row_lt p thread pre.rowNoWrap hrow
  have hc:=active_col_lt p thread pre.colNoWrap hcol
  have hi : row p thread*p.n.toNat+col p thread<p.elements .c :=
    matrix_cell_lt hr hc
  refine ⟨hr,hc,hi,?_⟩
  have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p .c (row p thread*p.n.toNat+col p thread))
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write := by
    simpa only [RawParameters.finalAddress,RawParameters.stride,hpc,hn,
      output_pointer_closed p thread pre.rowNoWrap pre.colNoWrap] using hwrite
  exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial a b pre thread
    .c ⟨row p thread*p.n.toNat+col p thread,hi⟩ (historyAccumulator history)))

theorem witness_any_active_product (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (witnessOracle p a b thread)) (ha : d.ParameterOracle (witnessOracle p a b thread))
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat),
      historyAccumulator history=product p a b ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    witness_any_data_parameters p a b thread d ha
  obtain ⟨hr,hc,hi,hwrite⟩:=
    witness_any_active_output_access p initial a b pre thread d hd ha history write ho
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,haccess⟩:=valid
  have entryMeta:=raw_entry_metadata d.parameters p thread hrow hcol
  have hresult:=witness_history_product p initial a b pre thread d.parameters hk hr hc
    entryMeta.1 history hhistory
  rw [hlen,hk,partial_product_final] at hresult
  exact ⟨hr,hc,hresult⟩


#print axioms witness_any_active_output_access
#print axioms witness_any_active_product

-- WitnessWrites
theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat)
      (hc : col p thread<p.n.toNat) (j : Fin 4),
      ((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=some
        (outputEvent p thread (34+9*p.k.toNat)
          (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      byte=⟨2,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      value=realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨thread,d,history,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial (witnessObserved p profile initial a b pre)
      (witness_execution_complete p profile initial a b pre) rf co sc id byte value h
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=witness_any_data_parameters p a b thread d ha
  obtain ⟨hr,hc,hi,hwrite⟩:=witness_any_active_output_access p initial a b pre thread d hd ha history write ho
  obtain ⟨hr2,hc2,hproduct⟩:=witness_any_active_product p initial a b pre thread d hd ha history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    simpa only [hproduct,outputCell,outputProduct] using hwrite
  rw [hcanonical,hk] at hevent
  rw [hcanonical] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre .c
    (outputCell p thread hr hc) (outputProduct p a b thread hr hc) byte value hphysical
  exact ⟨thread,hr,hc,j,hevent,hbyte,hvalue⟩

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,hrx,hcx,jx,hex,hbx,hvx⟩:=witness_write_cases p profile initial a b pre rf co sc x byte vx hx
  obtain ⟨ty,hry,hcy,jy,hey,hby,hvy⟩:=witness_write_cases p profile initial a b pre rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbx.symm.trans hby)
  have ht : tx=ty := by
    apply output_cell_injective p tx ty hcx hcy
    have hjx:=jx.isLt
    have hjy:=jy.isLt
    change 4*(row p tx*p.n.toNat+col p tx)+jx.val=
      4*(row p ty*p.n.toNat+col p ty)+jy.val at hoff
    omega
  subst ty
  have hj : jx=jy := Fin.ext (by
    change 4*(outputCell p tx hrx hcx).val+jx.val=4*(outputCell p tx hrx hcx).val+jy.val at hoff
    omega)
  subst jy
  constructor
  · apply witness_program_points_unique p profile initial a b pre rf co sc x y
      ⟨(geometry p).threadId tx,34+9*p.k.toNat,0,0⟩
    · simp [ExecutionGraph.programPoint,hex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact hvx.trans hvy.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial a b byte := by
  obtain ⟨thread,hr,hc,j,he,hbyte,hvalue⟩:=witness_write_cases p profile initial a b pre rf co sc id byte value h
  have hi : (outputCell p thread hr hc).val<p.m.toNat*p.n.toNat := (outputCell p thread hr hc).isLt
  have hj:=j.isLt
  have hb : 4*(outputCell p thread hr hc).val+j.val<4*(p.m.toNat*p.n.toNat):=by omega
  rw [hbyte,hvalue]
  simp only [resultMemory,ite_true,dif_pos hb]
  exact (matrix_byte_at_cell p.m.toNat p.n.toNat (product p a b)
    ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j hb).symm

#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result

-- WitnessInputBytes
theorem pre_matrix_a_bytes (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (r : Fin p.m.toNat) (j : Fin p.k.toNat) (byte : Fin 4) :
    initial ⟨0,4*(r.val*p.k.toNat+j.val)+byte.val⟩=realBytes .f32 (a r j) byte := by
  have hi:=matrix_cell_lt r.isLt j.isLt
  have hbyte:=byte.isLt
  have hb : 4*(r.val*p.k.toNat+j.val)+byte.val<4*(p.m.toNat*p.k.toNat):=by omega
  exact (pre.inputA ⟨_,hb⟩).trans (matrix_byte_at_cell _ _ a r j byte hb)

theorem pre_matrix_b_bytes (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (j : Fin p.k.toNat) (c : Fin p.n.toNat) (byte : Fin 4) :
    initial ⟨1,4*(j.val*p.n.toNat+c.val)+byte.val⟩=realBytes .f32 (b j c) byte := by
  have hi:=matrix_cell_lt j.isLt c.isLt
  have hbyte:=byte.isLt
  have hb : 4*(j.val*p.n.toNat+c.val)+byte.val<4*(p.k.toNat*p.n.toNat):=by omega
  exact (pre.inputB ⟨_,hb⟩).trans (matrix_byte_at_cell _ _ b j c byte hb)

theorem witness_history_read_initial (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (count : Nat) (hcount : count≤p.k.toNat)
    (event : Event SymbolicByte)
    (hmem : event∈historyEvents p thread 28 (witnessHistory p initial a b pre thread hr hc count hcount))
    (op : MemoryOperation SymbolicByte) (hm : event.memory?=some op)
    (access : MemoryAccess SymbolicByte) (hread : op.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte) (hphysical : access.atPhysical (memory p).layout byte value) :
    byte.allocation≠2 ∧ value=initial byte := by
  induction count generalizing event op access byte value with
  | zero=>simp [witnessHistory,historyEvents] at hmem
  | succ count ih=>
    have hj : count<p.k.toNat:=by omega
    simp only [witnessHistory,historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with previous | rfl | rfl
    · exact ih (by omega) event previous op hm access hread byte value hphysical
    · cases hm
      cases hread
      obtain ⟨k,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre .a
        ⟨row p thread*p.k.toNat+count,matrix_cell_lt hr hj⟩
        (a ⟨row p thread,hr⟩ ⟨count,hj⟩) byte value hphysical
      rw [hbyte]
      exact ⟨by change 0≠2;decide,hvalue.trans (pre_matrix_a_bytes p initial a b pre
        ⟨row p thread,hr⟩ ⟨count,hj⟩ k).symm⟩
    · cases hm
      cases hread
      obtain ⟨k,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre .b
        ⟨count*p.n.toNat+col p thread,matrix_cell_lt hj hc⟩
        (b ⟨count,hj⟩ ⟨col p thread,hc⟩) byte value hphysical
      rw [hbyte]
      exact ⟨by change 1≠2;decide,hvalue.trans (pre_matrix_b_bytes p initial a b pre
        ⟨count,hj⟩ ⟨col p thread,hc⟩ k).symm⟩

theorem witness_parameter_payload (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (slot : ParameterSlot) (i : Fin (witnessAnswer p slot).encoded.size) :
    (witnessAnswer p slot).encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  fin_cases slot
  · exact (pre_parameter_a p initial a b pre i).symm
  · exact (pre_parameter_b p initial a b pre i).symm
  · exact (pre_parameter_c p initial a b pre i).symm
  · exact (pre_parameter_m p initial a b pre i).symm
  · exact (pre_parameter_n p initial a b pre i).symm
  · exact (pre_parameter_k p initial a b pre i).symm

theorem witness_parameter_read_initial (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess p slot (witnessAnswer p slot).encoded (witnessAnswer p slot).size).atPhysical
      (memory p).layout byte value) : byte.allocation≠2 ∧ value=initial byte := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=parameter_byte_resolves p slot (witnessAnswer p slot).encoded (witnessAnswer p slot).size i
  have hb : byte=⟨3,slotOffset slot+i.val⟩:=Option.some.inj (hl.symm.trans hr)
  rw [hb]
  exact ⟨by change 3≠2;decide,hv.symm.trans (witness_parameter_payload p initial a b pre slot i)⟩

#print axioms pre_matrix_a_bytes
#print axioms pre_matrix_b_bytes
#print axioms witness_history_read_initial
#print axioms witness_parameter_payload
#print axioms witness_parameter_read_initial

-- WitnessReadPartition
theorem witness_data_read_initial (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (hmem : event∈(witnessData p initial a b pre thread).events p thread)
    (op : MemoryOperation SymbolicByte) (hm : event.memory?=some op)
    (access : MemoryAccess SymbolicByte) (hread : op.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte) (hphysical : access.atPhysical (memory p).layout byte value) :
    byte.allocation≠2 ∧ value=initial byte := by
  simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with ((rfl | hpar) | hbody)
  · cases hm
  · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hpar
    cases hm
    cases hread
    exact witness_parameter_read_initial p initial a b pre slot byte value hphysical
  · by_cases hr : row p thread<p.m.toNat
    · by_cases hc : col p thread<p.n.toNat
      · simp [witnessData,hr,hc] at hbody
        rcases hbody with hhist | rfl | rfl
        · exact witness_history_read_initial p initial a b pre thread hr hc p.k.toNat (by omega)
            event hhist op hm access hread byte value hphysical
        · cases hm;cases hread
        · cases hm
      · simp [witnessData,hr,hc] at hbody
        subst event;cases hm
    · simp [witnessData,hr] at hbody
      subst event;cases hm

theorem witness_read_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (byte.allocation≠2 ∧ value=initial byte) ∨
    (∃ site∈observationSites p,
      ((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (resultMemory p initial a b site.physical)) ∧
      byte=site.physical ∧ value=resultMemory p initial a b byte) := by
  let e:=witnessObserved p profile initial a b pre
  let g:=e.toGraph rf co sc
  obtain ⟨op,hm,access,hread,hphysical⟩:=h
  change g.memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have hmemory : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial a b pre rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hmemory
    · exact Or.inl (witness_data_read_initial p initial a b pre thread event ht op hmemory access hread byte value hphysical)
    · cases hmemory
    · cases hmemory
      cases hread
      have hb:=observer_access_physical_unique (memory p).layout site (resultMemory p initial a b site.physical)
        byte value (e.domain.resolved site hs) hphysical
      refine Or.inr ⟨site,hs,?_,hb.1,?_⟩
      · rfl
      · simpa only [hb.1] using hb.2

#print axioms witness_data_read_initial
#print axioms witness_read_partition

-- WitnessOutputExists
theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ id : Nat,((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=some
      (outputEvent p thread (34+9*p.k.toNat)
        (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes
        id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ (realBytes .f32 (outputProduct p a b thread hr hc) j) := by
  let e:=witnessObserved p profile initial a b pre
  let d:=witnessData p initial a b pre thread
  let history:=witnessHistory p initial a b pre thread hr hc p.k.toNat (by omega)
  let write:=bufferAccess p .c (outputCell p thread hr hc) (historyAccumulator history) (pre.noWrap .c)
  have ho : d.outcome=.active history write := by simp [d,witnessData,hr,hc,history,write]
  have hd:=witness_data_valid p initial a b pre thread
  have ha:=witness_data_parameter_oracle p initial a b pre thread
  obtain ⟨hr2,hc2,hproduct⟩:=witness_any_active_product p initial a b pre thread d hd ha history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    dsimp only [write]
    rw [hproduct]
    rfl
  have ht : outputEvent p thread (34+9*p.k.toNat) write∈e.execution.threadEvents thread := by
    change outputEvent p thread (34+9*p.k.toNat) write∈(witnessExecution p profile initial a b pre).threadEvents thread
    rw [witness_thread_events]
    change outputEvent p thread (34+9*d.parameters.k.toNat) write∈d.events p thread
    simp [ThreadData.events,ho]
  rw [hcanonical] at ht
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial a b pre .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset : Fin (4*(p.m.toNat*p.n.toNat))) :
    ∃ id : Nat,((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes id
      ⟨2,offset.val⟩ (resultMemory p initial a b ⟨2,offset.val⟩) := by
  let cell:=offset.val/4
  have hcell : cell<p.m.toNat*p.n.toNat:=by have hi:=offset.isLt;dsimp [cell];omega
  have hn : 0<p.n.toNat:=by
    by_contra hz
    have hz : p.n.toNat=0:=by omega
    simp [hz] at hcell
  let r : Fin p.m.toNat:=⟨cell/p.n.toNat,(Nat.div_lt_iff_lt_mul hn).mpr hcell⟩
  let c : Fin p.n.toNat:=⟨cell%p.n.toNat,Nat.mod_lt _ hn⟩
  let j : Fin 4:=⟨offset.val%4,by omega⟩
  have hrp : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have hcp : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.n.toNat:=by rw [hcol];exact c.isLt
  have hindex : (outputCell p thread hr hc).val=cell:=by
    change row p thread*p.n.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.n.toNat
  have hbyte : 4*(outputCell p thread hr hc).val+j.val=offset.val:=by rw [hindex];dsimp [cell,j];omega
  obtain ⟨id,he,hwrite⟩:=witness_store_event p profile initial a b pre rf co sc thread hr hc
  have hw:=hwrite j
  have hresult:=witness_write_result p profile initial a b pre rf co sc id _ _ hw
  rw [hbyte] at hw hresult
  exact ⟨id,by simpa only [hresult] using hw⟩

#print axioms witness_store_event
#print axioms witness_output_byte_written

-- WitnessRelations
theorem witness_read_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (value=initial byte ∧ byte.allocation≠2) ∨
      ∃ write,((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.writes write byte value := by
  rcases witness_read_partition p profile initial a b pre rf co sc id byte value h with
    ⟨halloc,hvalue⟩ | ⟨site,hs,he,rfl,rfl⟩
  · exact Or.inl ⟨hvalue,halloc⟩
  · obtain ⟨⟨buffer,delta⟩,hpair,rfl⟩:=List.mem_map.mp hs
    cases buffer with
    | a=>left;simp [resultMemory,observationSite,allocation]
    | b=>left;simp [resultMemory,observationSite,allocation]
    | c=>
      right
      obtain ⟨write,hw⟩:=witness_output_byte_written p profile initial a b pre rf co sc delta
      exact ⟨write,hw⟩
#print axioms witness_read_source_value

section WitnessRelations
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
local notation "observation" => witnessObserved p profile initial a b pre
local notation "baseGraph" => ObservedExecution.toGraph (witnessObserved p profile initial a b pre) (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

noncomputable def selectedSource (byte : PhysicalByte) : WriteSource := by
  classical
  exact if h : ∃ id value,(baseGraph).toByteGraph.writes id byte value then .event (Classical.choose h)
  else .initial

theorem selected_source_exists (byte : PhysicalByte) :
    (baseGraph).toByteGraph.sourceExists byte (selectedSource p profile initial a b pre byte) := by
  unfold selectedSource
  split
  · rename_i h
    exact Classical.choose_spec h
  · exact ⟨initial byte,rfl⟩

theorem selected_source_of_write (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hwrite : (baseGraph).toByteGraph.writes id byte value) :
    selectedSource p profile initial a b pre byte=.event id := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨written,hw⟩:=Classical.choose_spec h
    have heq:=(witness_writes_unique p profile initial a b pre _ _ _
      (Classical.choose h) id byte written value hw hwrite).1
    exact congrArg WriteSource.event heq
  · rename_i h
    exact False.elim (h ⟨id,value,hwrite⟩)

noncomputable def witnessRF (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource p profile initial a b pre byte ∧
    (baseGraph).toByteGraph.readsByte read byte
noncomputable def witnessCO (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ id value,target=.event id ∧ (baseGraph).toByteGraph.writes id byte value

local notation "graph" => ObservedExecution.toGraph (witnessObserved p profile initial a b pre) (witnessRF p profile initial a b pre)
  (witnessCO p profile initial a b pre) (fun _ _=>False)

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource p profile initial a b pre byte,
    selected_source_exists p profile initial a b pre byte,⟨rfl,hr⟩,?_⟩
  intro other hother
  exact hother.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hread _ hrf
  have hs : source=selectedSource p profile initial a b pre byte:=hrf.1
  rw [hs]
  cases hselected : selectedSource p profile initial a b pre byte with
  | initial=>
    rcases witness_read_source_value p profile initial a b pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨write,hwrite⟩
    · exact hvalue.symm
    · have he:=selected_source_of_write p profile initial a b pre write byte value hwrite
      rw [hselected] at he
      cases he
  | event write=>
    have hexists:=selected_source_exists p profile initial a b pre byte
    rw [hselected] at hexists
    obtain ⟨written,hwrite⟩:=hexists
    rcases witness_read_source_value p profile initial a b pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨other,hother⟩
    · obtain ⟨thread,hr,hc,j,he,hbyte,hv⟩:=witness_write_cases p profile initial a b pre _ _ _
        write byte written hwrite
      have hb : byte.allocation=2:=congrArg PhysicalByte.allocation hbyte
      exact False.elim (hallocation hb)
    · have hvalue:=(witness_writes_unique p profile initial a b pre _ _ _
        write other byte written value hwrite hother).2
      rw [←hvalue]
      exact hwrite

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read hrf
  refine ⟨hrf.2,?_⟩
  rw [hrf.1]
  exact selected_source_exists p profile initial a b pre byte

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨rfl,id,value,rfl,hw⟩
  exact ⟨⟨initial byte,rfl⟩,⟨value,hw⟩⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro byte source ⟨rfl,id,value,he,hw⟩
    cases he
  · rintro byte source middle target ⟨rfl,id,value,rfl,hw⟩ hnext
    cases hnext.1
  · exact witness_co_endpoints p profile initial a b pre
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩

#print axioms selected_source_exists
#print axioms selected_source_of_write
#print axioms witness_read_source_law
#print axioms witness_value_agreement
#print axioms witness_rf_endpoints
#print axioms witness_co_endpoints
#print axioms witness_coherence_structure
end WitnessRelations

-- WitnessPositions
theorem data_event_origin_program (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event∈d.events p thread) :
    ∃ point,event.origin=.program point := by
  simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with ((rfl | hpar) | hbody)
  · exact ⟨_,rfl⟩
  · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hpar
    exact ⟨_,rfl⟩
  · cases ho : d.outcome with
    | rowOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event;exact ⟨_,rfl⟩
    | colOut=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hbody
      subst event;exact ⟨_,rfl⟩
    | active history write=>
      simp only [ho,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hbody
      rcases hbody with hread | rfl | rfl
      · obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread 28 history event hread
        exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

theorem witness_event_position (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial inputA inputB pre).toGraph rf co sc).event? id=some event) :
    (id=0 ∧ event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩) ∨
    (0 < id ∧ id < 1+(witnessExecution p profile initial inputA inputB pre).events.length ∧
      ∃ point,event.origin=.program point) ∨
    (id=1+(witnessExecution p profile initial inputA inputB pre).events.length ∧
      event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩) ∨
    (1+(witnessExecution p profile initial inputA inputB pre).events.length < id ∧
      ∃ site ∈ observationSites p,event=
        observerEvent (geometry p).launch site (resultMemory p initial inputA inputB site.physical)) := by
  let e:=witnessObserved p profile initial inputA inputB pre
  have hes : e.events=
      ⟨.boundary (geometry p).launch,.boundary .kernelStart⟩::
        (e.execution.events++⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩::e.observerEvents) := by
    simp [ObservedExecution.events,List.append_assoc,e,kernel]
  change e.events[id]?=some event at he
  rw [hes] at he
  cases id with
  | zero=>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at he
    exact Or.inl ⟨rfl,he.symm⟩
  | succ n=>
    simp only [List.getElem?_cons_succ] at he
    by_cases hn : n<e.execution.events.length
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      have hm:=List.mem_of_getElem? he
      obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hm
      change event ∈ (witnessExecution p profile initial inputA inputB pre).threadEvents thread at ht
      rw [witness_thread_events p profile initial inputA inputB pre thread] at ht
      exact Or.inr (Or.inl ⟨by omega,by change n+1<1+e.execution.events.length;omega,
        data_event_origin_program p thread _ event ht⟩)
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      by_cases heq : n=e.execution.events.length
      · rw [heq,Nat.sub_self] at he
        simp only [List.getElem?_cons_zero,Option.some.injEq] at he
        exact Or.inr (Or.inr (Or.inl ⟨by change n+1=1+e.execution.events.length;omega,he.symm⟩))
      · have hsub : n-e.execution.events.length=(n-e.execution.events.length-1)+1:=by omega
        rw [hsub] at he
        simp only [List.getElem?_cons_succ] at he
        obtain ⟨site,hs,hevent⟩:=List.mem_map.mp (List.mem_of_getElem? he)
        refine Or.inr (Or.inr (Or.inr ⟨?_,site,hs,hevent.symm⟩))
        change 1+e.execution.events.length<n+1
        omega
#print axioms witness_event_position


section WitnessPositions
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial inputA inputB pre) rf co sc
local notation "ending" => 1+List.length (ExecutionCandidate.events (witnessExecution p profile initial inputA inputB pre))

theorem witness_program_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (point : ProgramPoint) (hp : event.origin=.program point) : 0 < id ∧ id < ending := by
  rcases witness_event_position p profile initial inputA inputB pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨hpos,hbound,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hp
  · exact ⟨hpos,hbound⟩
  · cases hp
  · cases hp

theorem witness_end_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelEnd) :
    id=ending := by
  rcases witness_event_position p profile initial inputA inputB pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨hpos,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hk
  · rw [hpoint] at ho;cases ho
  · exact hpos
  · cases ho

theorem witness_start_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelStart) :
    id=0 := by
  rcases witness_event_position p profile initial inputA inputB pre rf co sc id event he with
    ⟨hpos,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · exact hpos
  · rw [hpoint] at ho;cases ho
  · cases hk
  · cases ho

theorem witness_observer_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (address : ByteAddress) (ho : event.origin=.observer launch address) :
    ending < id := by
  rcases witness_event_position p profile initial inputA inputB pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨hpos,site,hs,rfl⟩
  · cases ho
  · rw [hpoint] at ho;cases ho
  · cases ho
  · exact hpos

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,launch,address,ha,hb,hao,hak,hbo,hbm⟩ |
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,ha,hb,hao,hbo,hbk,hlaunch⟩
  · have hx:=witness_program_position p profile initial inputA inputB pre rf co sc x a ha point hao
    have hy:=witness_end_position p profile initial inputA inputB pre rf co sc y b hb launch hbo hbk
    omega
  · have hx:=witness_end_position p profile initial inputA inputB pre rf co sc x a ha launch hao hak
    have hy:=witness_observer_position p profile initial inputA inputB pre rf co sc y b hb launch address hbo
    omega
  · have hx:=witness_start_position p profile initial inputA inputB pre rf co sc x a ha launch hao hak
    have hy:=witness_program_position p profile initial inputA inputB pre rf co sc y b hb point hbo
    omega
  · have hp:=(witness_event_basic p profile initial inputA inputB pre rf co sc x a ha).1
    simp [PlainEvent,hao] at hp
end WitnessPositions
#print axioms witness_completion_forward

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (hb : byte.allocation=2) :
    ∃ site∈observationSites p,
      ((witnessObserved p profile initial a b pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial a b site.physical)) := by
  rcases witness_read_partition p profile initial a b pre rf co sc id byte value h with
    ⟨halloc,hvalue⟩ | ⟨site,hs,he,hbyte,hvalue⟩
  · exact False.elim (halloc hb)
  · exact ⟨site,hs,he⟩

#print axioms data_event_origin_program
#print axioms witness_read_is_observer

-- WitnessClosure
noncomputable def relationWitness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB) : ConsistencyWitness :=
  { rf:=witnessRF p profile initial inputA inputB pre
    co:=witnessCO p profile initial inputA inputB pre
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB) :
    ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial inputA inputB pre).graph
    (witnessObserved p profile initial inputA inputB pre)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB)
local notation "rwitness" => relationWitness p profile initial inputA inputB pre
local notation "observation" => witnessObserved p profile initial inputA inputB pre
local notation "graph" => witnessGraph p profile initial inputA inputB pre
local notation "baseGraph" => ObservedExecution.toGraph (witnessObserved p profile initial inputA inputB pre)
  (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)


theorem witness_reads_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.reads id byte value ↔ (baseGraph).toByteGraph.reads id byte value := Iff.rfl
theorem witness_writes_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.writes id byte value ↔ (baseGraph).toByteGraph.writes id byte value := Iff.rfl

theorem witness_plain_events : (graph).PlainEvents :=
  fun id event he=>(witness_event_basic p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).1
theorem witness_ownership : (graph).eventOwnership :=
  fun id event he=>(witness_event_basic p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.1
theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (graph).event? id=some event) :
    event.hasRelease=false :=
  (witness_event_basic p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.2

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  have hs : WriteSource.event write=selectedSource p profile initial inputA inputB pre byte:=h.1
  have hexists:=selected_source_exists p profile initial inputA inputB pre byte
  rw [←hs] at hexists
  obtain ⟨written,hwrite⟩:=hexists
  obtain ⟨thread,hr,hc,j,hevent,hbyte,hvalue⟩:=witness_write_cases p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc write byte written hwrite
  have hb : byte.allocation=2:=congrArg PhysicalByte.allocation hbyte
  obtain ⟨value,hread⟩:=h.2
  obtain ⟨site,hsite,hobserver⟩:=witness_read_is_observer p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc read byte value hread hb
  have hwpos:=witness_program_position p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc write _ hevent
    ⟨(geometry p).threadId thread,34+9*p.k.toNat,0,0⟩ rfl
  have hrpos:=witness_observer_position p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc read _ hobserver
    (geometry p).launch site.address rfl
  omega

theorem witness_from_read_empty (byte : PhysicalByte) (read write : Nat)
    (h : (graph).toByteGraph.fr byte read write) : False := by
  obtain ⟨source,hrf,hco⟩:=h
  obtain ⟨hsource,id,value,htarget,hwrite⟩:=hco
  subst source
  have hs:=selected_source_of_write p profile initial inputA inputB pre id byte value hwrite
  have he : WriteSource.initial=.event id:=hrf.1.trans hs
  cases he

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  rintro read write byte other source _ _ ⟨value,hw⟩ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial inputA inputB pre actual other written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  exact False.elim (hne (witness_writes_unique p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y _
  constructor <;> intro h <;> cases h.1

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,h⟩:=h
  rcases h with hr | hc | hf
  · exact witness_rf_event_forward p profile initial inputA inputB pre byte x y hr
  · cases hc.1
  · exact False.elim (witness_from_read_empty p profile initial inputA inputB pre byte x y hf.2)

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact witness_po_forward p profile initial inputA inputB pre
      (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial inputA inputB pre x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial inputA inputB pre)
    (witness_no_release p profile initial inputA inputB pre)
    (fun _ _ h=>h)
    (witness_po_forward p profile initial inputA inputB pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_completion_forward p profile initial inputA inputB pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial inputA inputB pre)
    (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom : (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  have heq:=(witness_writes_unique p profile initial inputA inputB pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1
  have hlt:=witness_cause_forward p profile initial inputA inputB pre byte x y hc
  omega

theorem witness_read_before_write : (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial inputA inputB pre byte read write hc
  have hb:=witness_rf_event_forward p profile initial inputA inputB pre byte write read hrf
  omega

theorem witness_write_before_read : (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  rintro write read byte source value hw _ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial inputA inputB pre actual byte written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_memory_axioms : (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial inputA inputB pre _ _,
    witness_value_agreement p profile initial inputA inputB pre _ _,
    witness_coherence_structure p profile initial inputA inputB pre,
    witness_co_comparability p profile initial inputA inputB pre,
    witness_co_races p profile initial inputA inputB pre _,
    witness_coherence_axiom p profile initial inputA inputB pre,
    witness_single_copy p profile initial inputA inputB pre,
    witness_rmw_atomicity p profile initial inputA inputB pre,
    witness_sc_per_location p profile initial inputA inputB pre,
    witness_read_before_write p profile initial inputA inputB pre,
    witness_write_before_read p profile initial inputA inputB pre⟩

#print axioms witness_rf_event_forward
#print axioms witness_cause_forward
#print axioms witness_memory_axioms
end WitnessMemory


section WitnessClosure
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (inputA : Matrix p.m.toNat p.k.toNat) (inputB : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial inputA inputB)
local notation "rwitness" => relationWitness p profile initial inputA inputB pre
local notation "observation" => witnessObserved p profile initial inputA inputB pre
local notation "graph" => witnessGraph p profile initial inputA inputB pre

theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial inputA inputB pre
  have noSC : ∀ id,¬(graph).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have hempty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>hempty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem all_candidate_constraints : CandidateConstraints (observation) (rwitness) := by
  have plain:=witness_plain_events p profile initial inputA inputB pre
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _
        (witness_execution_complete p profile initial inputA inputB pre)
      ownership:=witness_ownership p profile initial inputA inputB pre
      programPoints:=witness_program_points_unique p profile initial inputA inputB pre
        (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial inputA inputB pre
      coherenceEndpoints:=witness_co_endpoints p profile initial inputA inputB pre
      scStructure:=witness_sc_structure p profile initial inputA inputB pre
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph) plain (geometry p) (rwitness).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((rwitness).base (observation))
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph) plain (geometry p) (rwitness).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph) plain (geometry p) (rwitness).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph) plain (geometry p) (rwitness).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph) plain (observation).execution
        (rwitness).wgmma (rwitness).wgmmaControls ((rwitness).cause (observation))
      memory:=witness_memory_axioms p profile initial inputA inputB pre }
  · intro id point fence h
    change (graph).proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (graph) plain] at h
    cases h

include pre in
theorem joint_nonvacuity :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨observation,
    ⟨kernel_admitted p profile initial inputA inputB pre,
      ⟨rwitness,all_candidate_constraints p profile initial inputA inputB pre⟩⟩,
    witness_execution_complete p profile initial inputA inputB pre⟩

include pre in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (kernel p profile initial),
      Consistent e → e.execution.Complete → Post p inputA inputB e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hcons hcomplete=>universal_correctness p profile initial inputA inputB pre e hcons hcomplete,
    joint_nonvacuity p profile initial inputA inputB pre⟩
end WitnessClosure
#print axioms witness_sc_structure
#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity

end ScalarMatmul
