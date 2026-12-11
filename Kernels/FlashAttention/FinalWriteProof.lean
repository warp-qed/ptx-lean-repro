
import Kernels.FlashAttention.WholeLoopProof
namespace FlashAttention
open PTX.Model

def finalDivision : ScalarOpcode :=
  .realBinary .div .f32 ⟨some .rn,.precise,false,false⟩ 26 (.register 26) (.register 25)

def finalStore : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 26,⟨.register 21,0⟩⟩

noncomputable def divisionResult (s : MachineState) (numerator denominator : ℝ) : MachineState :=
  s.advance.write 26 (.real .f32 (numerator/denominator))

def outputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (access : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance

theorem actual_final_division {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (numerator denominator : ℝ)
    (hn : s.registers 26=some (.real .f32 numerator))
    (hd : s.registers 25=some (.real .f32 denominator)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O (.scalar finalDivision)=
      .ok (divisionResult s numerator denominator) := by
  simp [finalDivision,divisionResult,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.real,MachineState.saturateReal,realBinary,hn,hd,
    pure,bind,Except.bind,Except.pure]

theorem actual_output_store (p : Params) (_profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (cell : Fin (p.elements .o)) (value : ℝ)
    (hp : s.registers 21=some (.bits 64 (elementAddress p .o cell.val)))
    (hv : s.registers 26=some (.real .f32 value)) :
    s.evalStore (geometry p) thread (memory (initial:=initial) p) finalStore=
      .ok (outputResult p thread s (bufferAccess p .o cell value (pre.noWrap .o))) := by
  have pointer : s.memoryPointer (geometry p) thread finalStore.address=
      .ok (elementAddress p .o cell.val) := by
    simp [finalStore,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      hp,pure,Except.pure,bind,Except.bind]
  have operand : s.operand (geometry p) thread finalStore.value=.ok (.real .f32 value) := by
    simp [finalStore,MachineState.operand,hv]
  have valid:=buffer_access_valid p initial q k v alpha pre thread .o cell value
  have parametersWritable : MachineState.checkEntryParameterWrite (memory (initial:=initial) p)
      ((geometry p).threadId thread) (bufferAccess p .o cell value (pre.noWrap .o)).footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl]
    rfl
  dsimp only [bufferAccess] at parametersWritable
  simp only [MachineState.evalStore]
  rw [pointer]
  simp only [bind,Except.bind]
  rw [operand]
  simp [parametersWritable,finalStore,MachineState.requireTransferType,ScalarType.acceptsRegister,MachineState.requireType,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,valid,bufferAccess,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,outputResult,
    pure,Except.pure]

/-- The actual final division/store/exit, using the original memory layout. -/
theorem finish_of_division (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (row : Fin p.m.toNat) (col : Fin p.d.toNat) (maximum : ℝ)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=71) (hs : s.status=.running)
    (hn : s.registers 26=some (.real .f32
      (numerator (scoresFor p q k alpha row) (valuesFor p v col) p.n.toNat maximum)))
    (hd : s.registers 25=some (.real .f32
      (normalizer (scoresFor p q k alpha row) p.n.toNat maximum)))
    (hp : s.registers 21=some (.bits 64 (elementAddress p .o (row.val*p.d.toNat+col.val)))) :
    let value:=attention p q k v alpha row col
    let cell : Fin (p.elements .o):=⟨row.val*p.d.toNat+col.val,matrix_cell_lt row.isLt col.isLt⟩
    let store:=s.advance.write 26 (.real .f32 value)
    let written:=outputResult p thread store (bufferAccess p .o cell value (pre.noWrap .o))
    runState (initial:=initial) p profile thread O (current+3)=exitResult p thread written := by
  dsimp only
  let value:=attention p q k v alpha row col
  let cell : Fin (p.elements .o):=⟨row.val*p.d.toNat+col.val,matrix_cell_lt row.isLt col.isLt⟩
  let store:=s.advance.write 26 (.real .f32 value)
  let access:=bufferAccess p .o cell value (pre.noWrap .o)
  let written:=outputResult p thread store access
  have evalDivision:=actual_final_division (initial:=initial) p profile thread O s _ _ hn hd
  unfold divisionResult at evalDivision
  rw [show numerator (scoresFor p q k alpha row) (valuesFor p v col) p.n.toNat maximum/
      normalizer (scoresFor p q k alpha row) p.n.toNat maximum=value from
        online_ratio_matches_attention p q k v alpha row col maximum] at evalDivision
  have storeRun : runState (initial:=initial) p profile thread O (current+1)=store :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O current s store
      (.scalar finalDivision) hcurrent hs (by rw [hpc];rfl) evalDivision
  have storePC : store.pc=72:=by change s.pc+1=72;omega
  have storeRunning : store.status=.running:=hs
  have storeValue : store.registers 26=some (.real .f32 value) := by
    simp [store,MachineState.write,PTX.put]
  have storePointer : store.registers 21=some (.bits 64 (elementAddress p .o cell.val)) := by
    simpa [store,MachineState.write,MachineState.advance,PTX.put] using hp
  have evalStore:=actual_output_store p profile initial q k v alpha pre thread store cell value storePointer storeValue
  have writtenRun : runState (initial:=initial) p profile thread O (current+2)=written :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+1) store written
      (.store finalStore) storeRun storeRunning (by rw [storePC];rfl) evalStore
  have writtenPC : written.pc=73:=by change store.pc+1=73;omega
  have writtenRunning : written.status=.running:=storeRunning
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+2)
    written (exitResult p thread written) (.scalar .exit) writtenRun writtenRunning (by rw [writtenPC];rfl) rfl

#print axioms actual_final_division
#print axioms actual_output_store
#print axioms finish_of_division

/-- Any two exited finite prefixes of this deterministic oracle execution
denote the same final state, regardless of the candidate's extra idle steps. -/
theorem completed_run_eq {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps finished : Nat) (final : MachineState)
    (complete : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (runFinal : runState (initial:=initial) p profile thread O finished=final) (exited : final.status=.exited) :
    runState (initial:=initial) p profile thread O steps=final := by
  have finishedStatus : (runState (initial:=initial) p profile thread O finished).status=.exited:=by rw [runFinal];exact exited
  by_cases bound : finished≤steps
  · have frozen:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p) O
      finished (steps-finished) finishedStatus
    have index : finished+(steps-finished)=steps:=by omega
    rw [index] at frozen
    exact frozen.trans runFinal
  · have frozen:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p) O
      steps (finished-steps) complete
    have index : steps+(finished-steps)=finished:=by omega
    rw [index] at frozen
    exact frozen.symm.trans runFinal

/-- Full actual active-thread execution from launch to the final real output
store and exit. This statement still precedes the Observer/Post proof. -/
theorem consistent_active_final_state (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (division : MachineState),
      division.pc=71 ∧ division.status=.running ∧
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (Outer.loopTime p p.n.toNat+2)=division ∧
      let value:=attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
      let cell : Fin (p.elements .o):=⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
      e.execution.finalState thread=exitResult p thread
        (outputResult p thread (division.advance.write 26 (.real .f32 value))
          (bufferAccess p .o cell value (pre.noWrap .o))) := by
  obtain ⟨hr,hc,division,maximum,divisionRun,divisionPC,divisionRunning,denominator,numerator,output⟩:=
    Outer.consistent_active_to_division p profile initial q k v alpha pre e consistent complete w constraints
      thread hrow hcol
  have finalRun:=finish_of_division p profile initial q k v alpha pre thread (e.execution.oracle thread)
    (Outer.loopTime p p.n.toNat+2) division ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ maximum
    divisionRun divisionPC divisionRunning numerator denominator output
  refine ⟨hr,hc,division,divisionPC,divisionRunning,divisionRun,?_⟩
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread)=_
  exact completed_run_eq (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    ((Outer.loopTime p p.n.toNat+2)+3) _ (complete thread) finalRun rfl

theorem consistent_active_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (instruction id : Nat),
      e.events[id]?=some
        ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,
            some (bufferAccess p .o
              ⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
              (attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) (pre.noWrap .o))⟩⟩ := by
  obtain ⟨hr,hc,division,divisionPC,divisionRunning,divisionRun,finalState⟩:=
    consistent_active_final_state p profile initial q k v alpha pre e consistent complete w constraints thread hrow hcol
  let value:=attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
  let cell : Fin (p.elements .o):=⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId thread,division.instruction+1,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,
        some (bufferAccess p .o cell value (pre.noWrap .o))⟩⟩
  have present : event∈(e.execution.finalState thread).events := by
    rw [finalState]
    simp [event,value,cell,exitResult,outputResult,MachineState.emitMemory,MachineState.advance,MachineState.write]
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial e event
    ((e.execution.event_mem event).mpr ⟨thread,present⟩))
  exact ⟨hr,hc,division.instruction+1,id,hid⟩

#print axioms completed_run_eq
#print axioms consistent_active_final_state
#print axioms consistent_active_output_event

end FlashAttention
