import Kernels.FlashAttention.InputValueProof
namespace FlashAttention.Dot
open PTX.Model

theorem run_iteration_of_data {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (k : BitVec 32) (j : Nat) (acc : ℝ) (aPtr bPtr : BitVec 64)
    (hcurrent : runState (initial:=initial) p profile thread O current=s)
    (hpc : s.pc=41) (hs : s.status=.running) (hj : j<k.toNat)
    (hjreg : s.registers 10=some (.bits 32 (BitVec.ofNat 32 j)))
    (hk : s.registers 3=some (.bits 32 k))
    (hacc : s.registers 27=some (.real .f32 acc))
    (hpa : s.registers 19=some (.bits 64 aPtr))
    (hpb : s.registers 20=some (.bits 64 bPtr))
    (data : IterationData)
    (oracleA : O s.query=.scalar (.real .f32 data.q))
    (oracleB : O (s.query+1)=.scalar (.real .f32 data.k))
    (accessA : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global aPtr
      ⟨4,by decide,realBytes .f32 data.q⟩ 4=.ok data.readA)
    (accessB : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global bPtr
      ⟨4,by decide,realBytes .f32 data.k⟩ 4=.ok data.readB) :
    runState (initial:=initial) p profile thread O (current+9)=iterationResult p thread s k j data acc aPtr bPtr := by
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
  let a:=data.q
  let b:=data.k
  let readA:=data.readA
  let readB:=data.readB
  have evalA:=actual_input_load (initial:=initial) p thread guard O .q aPtr a readA
    (input_pointer_of_register p thread guard .q aPtr hga)
    (by simpa only [hgq] using oracleA) accessA
  have hrunA : runState (initial:=initial) p profile thread O (current+3)=
      inputReadResult p thread guard .q a readA :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+2)
      guard (inputReadResult p thread guard .q a readA) (.load (inputLoad .q))
      hguard hgs (by rw [hgp];exact input_source_fetch .q) evalA
  let sa := inputReadResult p thread guard .q a readA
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
  have evalB:=actual_input_load (initial:=initial) p thread sa O .k bPtr b readB
    (input_pointer_of_register p thread sa .k bPtr hsaB)
    (by simpa only [hsaQuery] using oracleB) accessB
  have hrunB : runState (initial:=initial) p profile thread O (current+4)=
      inputReadResult p thread sa .k b readB :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (current+3)
      sa (inputReadResult p thread sa .k b readB) (.load (inputLoad .k))
      hrunA hsaStatus (by rw [hsaPC];exact input_source_fetch .k) evalB
  let sb := inputReadResult p thread sa .k b readB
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
  exact htail


-- ForwardHistory
theorem run_history_of_valid {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entryStep : Nat) (entry : MachineState)
    (k : BitVec 32) (a0 b0 : BitVec 64)
    (base : LoopInvariant entry k 0 0 a0 b0)
    (runEntry : runState (initial:=initial) p profile thread O entryStep=entry)
    (history : List IterationData)
    (valid : HistoryValid (initial:=initial) p thread O entry k a0 b0 history) :
    runState (initial:=initial) p profile thread O (entryStep+9*history.length)=historyState p thread entry k a0 b0 history := by
  revert valid
  induction history with
  | nil=>
    intro valid
    exact runEntry
  | cons data earlier ih=>
    intro valid
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have invariant:=history_invariant (initial:=initial) p thread O entry k a0 b0 base earlier previousValid
    have previousRun:=ih previousValid
    have next:=run_iteration_of_data (initial:=initial) p profile thread O (entryStep+9*earlier.length)
      (historyState p thread entry k a0 b0 earlier)
      k earlier.length (historyAccumulator earlier)
      (pointerAfter a0 4 earlier.length) (pointerAfter b0 4 earlier.length) 
      previousRun invariant.pc invariant.running hlt invariant.counter invariant.inner invariant.accumulator
      invariant.aPointer invariant.bPointer  data hoa hob haccessA haccessB
    have hindex : entryStep+9*(data::earlier).length=(entryStep+9*earlier.length)+9 := by simp;omega
    rw [hindex]
    exact next


-- ForwardFinish
#print axioms run_iteration_of_data
#print axioms run_history_of_valid

theorem pointer_after_closed (pointer increment : BitVec 64) (j : Nat) :
    pointerAfter pointer increment j=pointer+BitVec.ofNat 64 j*increment := by
  induction j with
  | zero=>simp [pointerAfter]
  | succ j ih=>
    rw [pointerAfter,ih]
    simp [BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem pointer_after_cell (p : Params) (buffer : Buffer) (cell j : Nat) :
    pointerAfter (elementAddress p buffer cell) 4 j=elementAddress p buffer (cell+j) := by
  rw [pointer_after_closed]
  change (p.pointer buffer+BitVec.ofNat 64 (4*cell))+
    BitVec.ofNat 64 j*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add]
  simp only [elementAddress]
  congr 2
  omega

noncomputable def partialDot (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (r : Fin p.m.toNat) (key : Fin p.n.toNat) (count : Nat) : ℝ :=
  ∑ d ∈ Finset.range count,if h : d<p.d.toNat then q r ⟨d,h⟩*k key ⟨d,h⟩ else 0

theorem partial_dot_zero (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (r : Fin p.m.toNat) (key : Fin p.n.toNat) :
    partialDot p q k r key 0=0 := by simp [partialDot]

theorem partial_dot_step (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (r : Fin p.m.toNat) (key : Fin p.n.toNat)
    (count : Nat) (hc : count<p.d.toNat) :
    partialDot p q k r key (count+1)=q r ⟨count,hc⟩*k key ⟨count,hc⟩+
      partialDot p q k r key count := by
  simp only [partialDot,Finset.sum_range_succ,dite_eq_left hc]
  ring

theorem partial_dot_final (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (r : Fin p.m.toNat) (key : Fin p.n.toNat) :
    partialDot p q k r key p.d.toNat=dot p q k r key := by
  classical
  simpa [partialDot,dot] using
    (Finset.sum_fin_eq_sum_range (fun d : Fin p.d.toNat=>q r d*k key d)).symm

theorem consistent_input_event_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (instruction id : Nat)
    (buffer : Buffer) (cell : Fin (p.elements buffer)) (value expected : ℝ)
    (outside : allocation buffer≠3)
    (initialized : ∀ byte : Fin 4,initial ⟨allocation buffer,4*cell.val+byte.val⟩=realBytes .f32 expected byte)
    (event : e.events[id]?=some (inputEvent p thread instruction
      (bufferAccess p buffer cell value (pre.noWrap buffer)))) : value=expected := by
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (bufferAccess p buffer cell value (pre.noWrap buffer)),none⟩
  have hm : (w.graph e).memory? id=some operation := by
    change e.events[id]?.bind Event.memory?=some operation
    rw [event]
    rfl
  exact consistent_buffer_read_value p profile initial q k v alpha pre e consistent complete
    w constraints id operation buffer cell value expected outside initialized hm rfl

/-- The original raw history, with no expected oracle responses assumed, has
the mathematical Q-row/K-row dot accumulator under the common constraints. -/
theorem consistent_history_dot (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (entry : MachineState)
    (r : Fin p.m.toNat) (key : Fin p.n.toNat)
    (history : List IterationData)
    (valid : HistoryValid (initial:=initial) p thread (e.execution.oracle thread) entry p.d
      (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history)
    (hEvents : ∀ event∈historyEvents p thread entry.instruction history,
      ∃ id : Nat,e.events[id]?=some event) :
    historyAccumulator history=partialDot p q k r key history.length := by
  revert valid hEvents
  induction history with
  | nil=>
    intro valid hEvents
    simp [historyAccumulator,partial_dot_zero]
  | cons data earlier ih=>
    intro valid hEvents
    obtain ⟨previousValid,hlt,hoa,hob,haccessA,haccessB⟩:=valid
    have hia : r.val*p.d.toNat+earlier.length<p.elements .q:=matrix_cell_lt r.isLt hlt
    have hib : key.val*p.d.toNat+earlier.length<p.elements .k:=matrix_cell_lt key.isLt hlt
    have haActual : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (elementAddress p .q (r.val*p.d.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.q⟩ 4=.ok data.readA := by
      simpa only [pointer_after_cell] using haccessA
    have hbActual : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (elementAddress p .k (key.val*p.d.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.k⟩ 4=.ok data.readB := by
      simpa only [pointer_after_cell] using haccessB
    have haAccess : data.readA=bufferAccess p .q
        ⟨r.val*p.d.toNat+earlier.length,hia⟩ data.q (pre.noWrap .q) :=
      Except.ok.inj (haActual.symm.trans (buffer_access_valid p initial q k v alpha pre thread
        .q ⟨r.val*p.d.toNat+earlier.length,hia⟩ data.q))
    have hbAccess : data.readB=bufferAccess p .k
        ⟨key.val*p.d.toNat+earlier.length,hib⟩ data.k (pre.noWrap .k) :=
      Except.ok.inj (hbActual.symm.trans (buffer_access_valid p initial q k v alpha pre thread
        .k ⟨key.val*p.d.toNat+earlier.length,hib⟩ data.k))
    obtain ⟨ida,haEvent⟩:=hEvents (inputEvent p thread (entry.instruction+9*earlier.length+2) data.readA)
      (by simp [historyEvents])
    obtain ⟨idb,hbEvent⟩:=hEvents (inputEvent p thread (entry.instruction+9*earlier.length+3) data.readB)
      (by simp [historyEvents])
    rw [haAccess] at haEvent
    rw [hbAccess] at hbEvent
    have haValue:=consistent_input_event_value p profile initial q k v alpha pre e consistent complete
      w constraints thread _ ida .q ⟨r.val*p.d.toNat+earlier.length,hia⟩ data.q
      (q r ⟨earlier.length,hlt⟩) (by decide)
      (fun byte=>pre_q_cell_bytes p initial q k v alpha pre r ⟨earlier.length,hlt⟩ byte) haEvent
    have hbValue:=consistent_input_event_value p profile initial q k v alpha pre e consistent complete
      w constraints thread _ idb .k ⟨key.val*p.d.toNat+earlier.length,hib⟩ data.k
      (k key ⟨earlier.length,hlt⟩) (by decide)
      (fun byte=>pre_k_cell_bytes p initial q k v alpha pre key ⟨earlier.length,hlt⟩ byte) hbEvent
    have previousEvents : ∀ event∈historyEvents p thread entry.instruction earlier,
        ∃ id : Nat,e.events[id]?=some event := by
      intro event hmem
      apply hEvents event
      exact List.mem_append_left _ hmem
    rw [historyAccumulator,haValue,hbValue,ih previousValid previousEvents]
    exact (partial_dot_step p q k r key earlier.length hlt).symm

theorem actual_history_events_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (entryStep : Nat) (entry : MachineState)
    (dimension : BitVec 32) (q0 k0 : BitVec 64)
    (base : LoopInvariant entry dimension 0 0 q0 k0)
    (runEntry : runState (initial:=initial) p profile thread (e.execution.oracle thread) entryStep=entry)
    (history : List IterationData)
    (valid : HistoryValid (initial:=initial) p thread (e.execution.oracle thread) entry dimension q0 k0 history) :
    ∀ event∈historyEvents p thread entry.instruction history,∃ id : Nat,e.events[id]?=some event := by
  have hrun:=run_history_of_valid (initial:=initial) p profile thread (e.execution.oracle thread) entryStep entry
    dimension q0 k0 base runEntry history valid
  have invariant:=history_invariant (initial:=initial) p thread (e.execution.oracle thread) entry dimension q0 k0 base history valid
  have running : (runState (initial:=initial) p profile thread (e.execution.oracle thread) (entryStep+9*history.length)).status=.running := by
    rw [hrun];exact invariant.running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) (e.execution.steps thread) (entryStep+9*history.length) (complete thread) running
  intro event hmem
  have hp : event∈(runState (initial:=initial) p profile thread (e.execution.oracle thread) (entryStep+9*history.length)).events := by
    rw [hrun,history_events p thread (e.execution.oracle thread) entry dimension q0 k0 history valid]
    exact List.mem_append_right _ hmem
  have ht:=MachineState.run_event_mem_of_le program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) consistent.1.instructions (entryStep+9*history.length)
    (e.execution.steps thread) (by omega) event hp
  exact List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial e event
    ((e.execution.event_mem event).mpr ⟨thread,ht⟩))

/-- Any actual dynamic D-loop entry with the matrix row pointers yields the
specified real dot product. No restriction is placed on the oracle up front. -/
theorem consistent_complete_dot (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (entryStep : Nat) (entry : MachineState)
    (r : Fin p.m.toNat) (key : Fin p.n.toNat)
    (runEntry : runState (initial:=initial) p profile thread (e.execution.oracle thread) entryStep=entry)
    (base : LoopInvariant entry p.d 0 0
      (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))) :
    ∃ history : List IterationData,
      history.length=p.d.toNat ∧
      HistoryValid (initial:=initial) p thread (e.execution.oracle thread) entry p.d
        (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history ∧
      runState (initial:=initial) p profile thread (e.execution.oracle thread) (entryStep+9*p.d.toNat+2)=
        loopGuarded (historyState p thread entry p.d
          (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history) p.d p.d.toNat ∧
      (loopGuarded (historyState p thread entry p.d
          (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history) p.d p.d.toNat).pc=50 ∧
      (loopGuarded (historyState p thread entry p.d
          (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history) p.d p.d.toNat).registers 27=
        some (.real .f32 (dot p q k r key)) := by
  obtain ⟨history,hlen,hvalid,hrun,hpc,hacc⟩:=complete_dot_to_score (initial:=initial) p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) entryStep entry p.d
    (elementAddress p .q (r.val*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))
    (complete thread) runEntry base
  have hev:=actual_history_events_in_observed p profile initial e consistent complete thread entryStep
    entry p.d _ _ base runEntry history hvalid
  have hvalue:=consistent_history_dot p profile initial q k v alpha pre e consistent complete
    w constraints thread entry r key history hvalid hev
  rw [hlen,partial_dot_final] at hvalue
  exact ⟨history,hlen,hvalid,hrun,hpc,by simpa only [hvalue] using hacc⟩

#print axioms pointer_after_closed
#print axioms pointer_after_cell
#print axioms partial_dot_zero
#print axioms partial_dot_step
#print axioms partial_dot_final
#print axioms consistent_input_event_value
#print axioms consistent_history_dot
#print axioms actual_history_events_in_observed
#print axioms consistent_complete_dot

end FlashAttention.Dot
