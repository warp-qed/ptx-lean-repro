import Common.Proof.Values.CodecSizeRules
import Kernels.FlashAttention.OnlineProof
import Common.Proof.Execution.State.ScalarRegisterRules
namespace FlashAttention
open PTX.Model

def scalarSuffixPC : ScalarOpcode → Bool
  | .branch target=>decide (35≤target) | _=>true

def scalarSuffixForm (opcode : ScalarOpcode) : Bool :=
  decide (21∉opcode.registerFootprint.writes) && scalarSuffixPC opcode

def suffixForm : Opcode → Bool
  | .scalar opcode=>scalarSuffixForm opcode
  | .load spec=>decide (spec.dst≠21)
  | .store spec=>match spec.address.base with
    | .register reg=>reg==21 && spec.address.offset==0 && spec.space==.global && spec.type==.float .f32
    | _=>false
  | _=>false

theorem program_suffix_form : (program.drop 35).all (fun instruction=>suffixForm instruction.opcode)=true := rfl

def OutputWriteFootprint (p : Params) (expected : BitVec 64) (operation : MemoryOperation SymbolicByte) : Prop :=
  ∀ access,operation.write=some access → access.footprint.space=.global p.launch.device ∧
    access.footprint.base=expected ∧ access.footprint.size=4

def StateOutputWrites (p : Params) (expected : BitVec 64) (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → OutputWriteFootprint p expected operation

def OutputSuffixInvariant (p : Params) (expected : BitVec 64) (s : MachineState) : Prop :=
  35≤s.pc ∧ s.registers 21=some (.bits 64 expected) ∧ StateOutputWrites p expected s

theorem store_suffix_shape (spec : ScalarStore) (h : suffixForm (.store spec)=true) :
    spec.address=⟨.register 21,0⟩ ∧ spec.space=.global ∧ spec.type=.float .f32 := by
  cases hb : spec.address.base with
  | register reg=>
    have facts : reg=21 ∧ spec.address.offset=0 ∧ spec.space=.global ∧ spec.type=.float .f32 := by
      simpa [suffixForm,hb,and_assoc] using h
    obtain ⟨hr,hoff,hs,ht⟩:=facts
    refine ⟨?_,hs,ht⟩
    cases ha : spec.address with
    | mk base offset=>simp_all
  | _=>simp [suffixForm,hb] at h

theorem suffix_store_output {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (spec : ScalarStore) (expected : BitVec 64)
    (supported : suffixForm (.store spec)=true) (hp : s.registers 21=some (.bits 64 expected))
    (h : s.evalStore (geometry p) thread (memory (initial:=initial) p) spec=.ok next) :
    ∃ access,next.events=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,spec.attributes,none,some access⟩⟩] ∧
      access.footprint.space=.global p.launch.device ∧ access.footprint.base=expected ∧ access.footprint.size=4 := by
  obtain ⟨haddr,hspace,htype⟩:=store_suffix_shape spec supported
  obtain ⟨raw,value,encoded,access,hraw,_,ht,he,_,_,_,_,haccess,_,_,_,hn⟩:=
    MachineState.evalStore_data_provenance s next (geometry p) thread (memory (initial:=initial) p) spec h
  have hpointer : s.memoryPointer (geometry p) thread spec.address=.ok expected := by
    rw [haddr]
    simp [MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,hp,
      pure,Except.pure,bind,Except.bind]
  have hr : raw=expected:=Except.ok.inj (hraw.symm.trans hpointer)
  subst raw
  rw [htype] at ht he
  have hfour : encoded.size=4:=encoded_size_of_memoryBytes (.float .f32) value encoded he 4 rfl
  rw [hspace] at haccess
  obtain ⟨address,hresolve,hs,hbase,hsize,_,_,_,_,_,_⟩:=
    MachineState.makeMemoryAccess_sound (memory (initial:=initial) p) ((geometry p).threadId thread)
      .global expected encoded encoded.size access haccess
  have htarget : (memory (initial:=initial) p).addressing.resolve ((geometry p).threadId thread) .global expected=
      some ⟨.global p.launch.device,expected⟩ := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  have ha : address=⟨.global p.launch.device,expected⟩:=Option.some.inj (hresolve.symm.trans htarget)
  subst address
  exact ⟨access,by rw [hn];rfl,hs,hbase,hsize.trans hfour⟩

theorem evalOpcode_preserves_output_suffix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState)
    (opcode : Opcode) (expected : BitVec 64) (supported : suffixForm opcode=true)
    (before : OutputSuffixInvariant p expected s)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    OutputSuffixInvariant p expected next := by
  obtain ⟨hpc,hreg,hevents⟩:=before
  cases opcode with
  | scalar opcode=>
    change (decide (21∉opcode.registerFootprint.writes) &&
      scalarSuffixPC opcode)=true at supported
    have both : decide (21∉opcode.registerFootprint.writes)=true ∧
        (scalarSuffixPC opcode=true) := by
      simpa only [Bool.and_eq_true] using supported
    have outside : 21∉opcode.registerFootprint.writes:=of_decide_eq_true both.1
    have frame:=MachineState.evalScalar_control_frame s next (geometry p) thread profile O opcode h
    have hp : 35≤MachineState.scalarNextPC opcode s.pc := by
      cases opcode with
      | branch target=>exact of_decide_eq_true both.2
      | _=>change 35≤s.pc+1;omega
    refine ⟨by rw [frame.1];exact hp,
      (MachineState.evalScalar_register_frame s next (geometry p) thread profile O opcode 21 outside h).trans hreg,?_⟩
    have old:=MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
    intro event operation he hm
    exact hevents event operation (old event operation he hm) hm
  | load spec=>
    have outside : 21≠spec.dst:=by simpa [suffixForm,ne_comm] using supported
    obtain ⟨value,_,hp,_,_,_,_,hother⟩:=
      MachineState.evalLoad_state_frame s next (geometry p) thread (memory (initial:=initial) p) O spec h
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,hn⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O spec h
    refine ⟨by rw [hp];omega,(hother 21 outside).trans hreg,?_⟩
    intro event operation he hm access' hw
    rw [hn] at he
    rw [MachineState.writeMemoryValue_events] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact hevents event operation prior hm access' hw
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      cases hw
  | store spec=>
    obtain ⟨hp,_,_,_,hr⟩:=MachineState.evalStore_state_frame s next (geometry p) thread (memory (initial:=initial) p) spec h
    obtain ⟨access,hn,hshape⟩:=suffix_store_output (initial:=initial) p thread s next spec expected supported hreg h
    refine ⟨by rw [hp];omega,(congrArg (fun regs=>regs 21) hr).trans hreg,?_⟩
    intro event operation he hm access' hw
    rw [hn] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact hevents event operation prior hm access' hw
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      have heq:=Option.some.inj hw
      subst access'
      exact hshape
  | _=>simp [suffixForm] at supported
#print axioms program_suffix_form
#print axioms store_suffix_shape
#print axioms suffix_store_output
#print axioms evalOpcode_preserves_output_suffix

theorem step_preserves_output_suffix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (expected : BitVec 64) (supported : suffixForm instruction.opcode=true)
    (before : OutputSuffixInvariant p expected s) :
    OutputSuffixInvariant p expected (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : OutputSuffixInvariant p expected
      (match s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_output_suffix (initial:=initial) p profile thread O s next opcode expected supported before he
  have skipped : OutputSuffixInvariant p expected s.advance :=
    ⟨by change 35≤s.pc+1;have hb:=before.1;omega,before.2.1,before.2.2⟩
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>simpa only [hg,OutputSuffixInvariant,StateOutputWrites] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg] using skipped
        | true=>
          simp only [hg]
          cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
          | error fault=>exact before
          | ok next=>exact evalOpcode_preserves_output_suffix (initial:=initial) p profile thread O s next opcode expected supported before he
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_output_suffix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (expected : BitVec 64)
    (before : OutputSuffixInvariant p expected s) :
    OutputSuffixInvariant p expected (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have hindex : 35+(s.pc-35)=s.pc:=by have hb:=before.1;omega
      have member : instruction∈program.drop 35 := by
        apply List.mem_iff_getElem?.mpr
        refine ⟨s.pc-35,?_⟩
        simpa only [List.getElem?_drop,hindex] using hf
      have supported:=List.all_eq_true.mp program_suffix_form instruction member
      exact step_preserves_output_suffix (initial:=initial) p profile thread O s instruction expected supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

theorem run_suffix_output_writes {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entryStep : Nat) (expected : BitVec 64)
    (base : OutputSuffixInvariant p expected (runState (initial:=initial) p profile thread O entryStep)) (extra : Nat) :
    OutputSuffixInvariant p expected (runState (initial:=initial) p profile thread O (entryStep+extra)) := by
  induction extra with
  | zero=>simpa only [Nat.add_zero] using base
  | succ extra ih=>
    rw [Nat.add_succ]
    change OutputSuffixInvariant p expected
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
        (runState (initial:=initial) p profile thread O (entryStep+extra)))
    exact tick_preserves_output_suffix (initial:=initial) p profile thread O _ expected ih
#print axioms step_preserves_output_suffix
#print axioms tick_preserves_output_suffix
#print axioms run_suffix_output_writes

def expectedOutputAddress (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  p.o+(rowElements p thread*4+colBytes p thread)

theorem parameter_prefix_output_writes (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) (expected : BitVec 64) :
    ∀ count,count≤8 → StateOutputWrites p expected (parameterPrefix p thread answers count) := by
  intro count hc
  induction count with
  | zero=>
    intro event operation he hm access hw
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ count ih=>
    have hlt : count<8:=by omega
    intro event operation he hm access hw
    simp only [parameterPrefix,hlt,reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact ih (by omega) event operation prior hm access hw
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      cases hw

theorem initial_events_eq (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false)
    (hkey : keyZero p.n=false) : (initialPrefix p thread s 13).events=s.events := by
  rw [(initial_prefix_frame p thread s 13 (by omega)).2.2.2.2]
  simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
    afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
    MachineState.write,MachineState.advance] using
    (coordinate_prefix_frame p thread s 8 (by omega)).2.2.2.2

theorem initial_output_suffix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    (runState (initial:=initial) p profile thread (e.execution.oracle thread) 35).status=.running ∧
      OutputSuffixInvariant p (expectedOutputAddress p thread)
        (runState (initial:=initial) p profile thread (e.execution.oracle thread) 35) := by
  let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 8
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  obtain ⟨hp,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hstate:=consistent_initial_prefix p profile initial q k v alpha pre e consistent complete thread hrow hcol 13 (by omega)
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) 35=initialPrefix p thread start 13 at hstate
  have initFrame:=initial_prefix_frame p thread start 13 (by omega)
  have coordinates:=coordinate_prefix_frame p thread start 8 (by omega)
  have initPC : (initialPrefix p thread start 13).pc=35 := by
    rw [initFrame.1]
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.1,hp]
  have initStatus : (initialPrefix p thread start 13).status=.running := by
    rw [initFrame.2.1]
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans hs
  have indices:=initial_loop_registers p thread start hrow hcol hkey
  rw [hstate]
  refine ⟨initStatus,by rw [initPC],indices.2.2.2.2.2.1,?_⟩
  intro event operation he hm access hw
  rw [initial_events_eq p thread start hrow hcol hkey] at he
  obtain ⟨answers,ho,hstates⟩:=complete_parameter_normal_form (initial:=initial) p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  have hstart : start=parameterPrefix p thread answers 8:=hstates 8 (by omega)
  rw [hstart] at he
  exact parameter_prefix_output_writes p thread answers _ 8 (by omega) event operation he hm access hw

theorem complete_active_output_writes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    StateOutputWrites p (expectedOutputAddress p thread) (e.execution.finalState thread) := by
  obtain ⟨running,base⟩:=initial_output_suffix p profile initial q k v alpha pre e consistent complete thread hrow hcol
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) (e.execution.steps thread) 35 (complete thread) running
  have hindex : 35+(e.execution.steps thread-35)=e.execution.steps thread:=by omega
  have all:=run_suffix_output_writes (initial:=initial) p profile thread (e.execution.oracle thread) 35 _ base (e.execution.steps thread-35)
  rw [hindex] at all
  exact all.2.2
#print axioms parameter_prefix_output_writes
#print axioms initial_events_eq
#print axioms initial_output_suffix
#print axioms complete_active_output_writes

def NoMemoryWrites (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → operation.write=none

theorem parameter_prefix_no_writes (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤8 → NoMemoryWrites (parameterPrefix p thread answers count) := by
  intro count hc
  induction count with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ count ih=>
    have hlt : count<8:=by omega
    intro event operation he hm
    simp only [parameterPrefix,hlt,reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory] at he
    rcases List.mem_append.mp he with prior | fresh
    · exact ih (by omega) event operation prior hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq:=Option.some.inj hm
      subst operation
      rfl

theorem actual_parameter_prefix_no_writes {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    NoMemoryWrites (runState (initial:=initial) p profile thread O 8) := by
  obtain ⟨answers,ho,hstates⟩:=complete_parameter_normal_form (initial:=initial) p profile thread O steps complete
  rw [hstates 8 (by omega)]
  exact parameter_prefix_no_writes p thread answers 8 (by omega)

theorem no_writes_of_events_eq (s next : MachineState) (h : next.events=s.events)
    (before : NoMemoryWrites s) : NoMemoryWrites next := by
  intro event operation he hm
  rw [h] at he
  exact before event operation he hm

theorem exit_result_no_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : NoMemoryWrites s) : NoMemoryWrites (exitResult p thread s) := by
  have frame:=MachineState.evalScalar_no_new_memory s (exitResult p thread s)
    (geometry p) thread profile O .exit rfl
  intro event operation he hm
  exact before event operation (frame event operation he hm) hm
theorem row_out_of_range_exits {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m : BitVec 32)
    (hs : s.status=.running) (hout : rowInactive p thread m=true)
    (h16 : runState (initial:=initial) p profile thread O 18=afterRowGuard p thread s m) :
    runState (initial:=initial) p profile thread O 19=exitResult p thread (afterRowGuard p thread s m) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 18
    (afterRowGuard p thread s m) (exitResult p thread (afterRowGuard p thread s m))
    (.scalar .exit) h16
  · simp [afterRowGuard,afterRowCompare,hout,MachineState.advance,MachineState.write,hstatus]
  · simp [afterRowGuard,hout,program]
  · rfl

theorem col_out_of_range_exits {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : BitVec 32)
    (hs : s.status=.running) (hrow : rowInactive p thread m=false)
    (hout : colInactive p thread n=true)
    (h18 : runState (initial:=initial) p profile thread O 20=afterColGuard p thread s m n) :
    runState (initial:=initial) p profile thread O 21=exitResult p thread (afterColGuard p thread s m n) := by
  have hstatus := (coordinate_prefix_frame p thread s 8 (by decide)).2.1.trans hs
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 20
    (afterColGuard p thread s m n) (exitResult p thread (afterColGuard p thread s m n))
    (.scalar .exit) h18
  · simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,hrow,hout,
      MachineState.advance,MachineState.write,hstatus]
  · simp [afterColGuard,hout,program]
  · rfl

#print axioms parameter_prefix_no_writes
#print axioms actual_parameter_prefix_no_writes
#print axioms no_writes_of_events_eq
#print axioms exit_result_no_writes
#print axioms row_out_of_range_exits
#print axioms col_out_of_range_exits

theorem row_guard_events_eq (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (m : BitVec 32) :
    (afterRowGuard p thread s m).events=s.events := by
  cases hrow : rowInactive p thread m <;>
    simpa only [afterRowGuard,hrow,Bool.false_eq_true,reduceIte,afterRowCompare,
      MachineState.write,MachineState.advance] using
      (coordinate_prefix_frame p thread s 8 (by omega)).2.2.2.2

theorem col_guard_events_eq (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) (m d : BitVec 32) :
    (afterColGuard p thread s m d).events=s.events := by
  cases hrow : rowInactive p thread m <;> cases hcol : colInactive p thread d
  all_goals simpa only [afterColGuard,hcol,Bool.false_eq_true,reduceIte,afterColCompare,
    afterRowGuard,hrow,afterRowCompare,MachineState.write,MachineState.advance] using
    (coordinate_prefix_frame p thread s 8 (by omega)).2.2.2.2

theorem complete_row_out_no_writes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hout : rowInactive p thread p.m=true) : NoMemoryWrites (e.execution.finalState thread) := by
  let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 8
  obtain ⟨_,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hguard:=consistent_row_guard p profile initial q k v alpha pre e consistent complete thread
  have hstatus : (runState (initial:=initial) p profile thread (e.execution.oracle thread) 18).status=.running := by
    rw [hguard]
    simpa only [afterRowGuard,hout,afterRowCompare,Bool.false_eq_true,reduceIte,
      MachineState.write,MachineState.advance] using
      (coordinate_prefix_frame p thread start 8 (by omega)).2.1.trans hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) (e.execution.steps thread) 18 (complete thread) hstatus
  have hexit:=row_out_of_range_exits (initial:=initial) p profile thread (e.execution.oracle thread) start p.m hs hout hguard
  have exited : (runState (initial:=initial) p profile thread (e.execution.oracle thread) 19).status=.exited := by rw [hexit];rfl
  have hafter:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) 19 (e.execution.steps thread-19) exited
  have hindex : 19+(e.execution.steps thread-19)=e.execution.steps thread:=by omega
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) (19+(e.execution.steps thread-19))=
    runState (initial:=initial) p profile thread (e.execution.oracle thread) 19 at hafter
  rw [hindex,hexit] at hafter
  change NoMemoryWrites (runState (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread))
  rw [hafter]
  apply exit_result_no_writes p profile thread (e.execution.oracle thread)
  exact no_writes_of_events_eq start (afterRowGuard p thread start p.m) (row_guard_events_eq p thread start p.m)
    (actual_parameter_prefix_no_writes (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread) (complete thread))

theorem complete_col_out_no_writes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false)
    (hout : colInactive p thread p.d=true) : NoMemoryWrites (e.execution.finalState thread) := by
  let start:=runState (initial:=initial) p profile thread (e.execution.oracle thread) 8
  obtain ⟨_,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hguard:=consistent_col_guard p profile initial q k v alpha pre e consistent complete thread hrow
  have hstatus : (runState (initial:=initial) p profile thread (e.execution.oracle thread) 20).status=.running := by
    rw [hguard]
    simpa only [afterColGuard,hout,afterColCompare,afterRowGuard,hrow,afterRowCompare,Bool.false_eq_true,reduceIte,
      MachineState.write,MachineState.advance] using
      (coordinate_prefix_frame p thread start 8 (by omega)).2.1.trans hs
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) (e.execution.steps thread) 20 (complete thread) hstatus
  have hexit:=col_out_of_range_exits (initial:=initial) p profile thread (e.execution.oracle thread) start p.m p.d hs hrow hout hguard
  have exited : (runState (initial:=initial) p profile thread (e.execution.oracle thread) 21).status=.exited := by rw [hexit];rfl
  have hafter:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) 21 (e.execution.steps thread-21) exited
  have hindex : 21+(e.execution.steps thread-21)=e.execution.steps thread:=by omega
  change runState (initial:=initial) p profile thread (e.execution.oracle thread) (21+(e.execution.steps thread-21))=
    runState (initial:=initial) p profile thread (e.execution.oracle thread) 21 at hafter
  rw [hindex,hexit] at hafter
  change NoMemoryWrites (runState (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread))
  rw [hafter]
  apply exit_result_no_writes p profile thread (e.execution.oracle thread)
  exact no_writes_of_events_eq start (afterColGuard p thread start p.m p.d) (col_guard_events_eq p thread start p.m p.d)
    (actual_parameter_prefix_no_writes (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread) (complete thread))
#print axioms row_guard_events_eq
#print axioms col_guard_events_eq
#print axioms complete_row_out_no_writes
#print axioms complete_col_out_no_writes

theorem complete_thread_write_shape (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (ht : event∈e.execution.threadEvents thread) (hm : event.memory?=some operation) (hw : operation.write=some access) :
    rowInactive p thread p.m=false ∧ colInactive p thread p.d=false ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=expectedOutputAddress p thread ∧ access.footprint.size=4 := by
  cases hrow : rowInactive p thread p.m with
  | true=>
    have hnone:=complete_row_out_no_writes p profile initial q k v alpha pre e consistent complete thread hrow
      event operation ht hm
    rw [hnone] at hw
    cases hw
  | false=>
    cases hcol : colInactive p thread p.d with
    | true=>
      have hnone:=complete_col_out_no_writes p profile initial q k v alpha pre e consistent complete thread hrow hcol
        event operation ht hm
      rw [hnone] at hw
      cases hw
    | false=>
      exact ⟨rfl,rfl,complete_active_output_writes p profile initial q k v alpha pre e consistent complete thread hrow hcol
        event operation ht hm access hw⟩

theorem complete_graph_write_shape (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hm : (e.toGraph rf co sc).memory? id=some operation) (hw : operation.write=some access) :
    ∃ thread : ThreadCoord (geometry p),rowInactive p thread p.m=false ∧ colInactive p thread p.d=false ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=expectedOutputAddress p thread ∧ access.footprint.size=4 := by
  rcases graph_memory_cases p profile initial e rf co sc id operation hm with
    ⟨thread,event,ht,he,hmem⟩ | ⟨site,hs,rfl,he⟩
  · exact ⟨thread,complete_thread_write_shape p profile initial q k v alpha pre e consistent complete
      thread event operation access ht hmem hw⟩
  · cases hw
#print axioms complete_thread_write_shape
#print axioms complete_graph_write_shape
end FlashAttention
