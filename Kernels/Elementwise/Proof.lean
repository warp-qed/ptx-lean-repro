import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Kernels.Elementwise.DirectParameterProof

namespace Elementwise
open PTX.Model

theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem complete_parameter_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤5) :
    (runState (initial:=initial) p profile thread O count).pc=count ∧
    (runState (initial:=initial) p profile thread O count).status=.running ∧
    (runState (initial:=initial) p profile thread O count).query=0 ∧
    (runState (initial:=initial) p profile thread O count).instruction=count+1 ∧
    ∀ slot : ParameterSlot,slot.val<count →
      ∃ next,
        (runState (initial:=initial) p profile thread O slot.val).evalLoad (geometry p) thread (memory (initial:=initial) p)
          O (parameterLoad slot)=.ok next ∧
        runState (initial:=initial) p profile thread O (slot.val+1)=next := by
  induction count with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro slot h;omega
  | succ count ih =>
    obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ := ih (by omega)
    let slot : ParameterSlot:=⟨count,by omega⟩
    have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
      (memory (initial:=initial) p) O steps count hexit hrunning
    obtain ⟨next,heval,hnext⟩ :=
      MachineState.run_unconditional_load_success_of_exit program (geometry p) thread profile
        (memory (initial:=initial) p) O steps count (parameterLoad slot) hexit hbefore hrunning
        (by rw [hpc];exact source_parameter_fetch slot)
    change runState (initial:=initial) p profile thread O (count+1)=next at hnext
    obtain ⟨value,ho,hpcnext,hinext,hqnext,hsnext,hreg,hframe⟩ :=
      MachineState.evalLoad_state_frame (runState (initial:=initial) p profile thread O count) next
        (geometry p) thread (memory (initial:=initial) p) O (parameterLoad slot) heval
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [hnext,hpcnext,hpc]
    · rw [hnext,hsnext,hrunning]
    · rw [hnext,hqnext]
      simpa only [parameterLoad,MachineState.loadNextQuery,↓reduceIte] using hquery
    · rw [hnext,hinext,hinstruction]
    · intro earlier hlt
      by_cases hearlier : earlier.val<count
      · exact hprefix earlier hearlier
      · have heq : earlier=slot := Fin.ext (by dsimp [slot];omega)
        subst earlier
        exact ⟨next,heval,hnext⟩

theorem complete_actual_parameter {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      EntryParameters.readValue (memory (initial:=initial) p).entryParameters
        (slotAddress p slot) (slotType slot)=some (value,encoded) ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      runState (initial:=initial) p profile thread O (slot.val+1)=
        parameterResult p thread (runState (initial:=initial) p profile thread O slot.val) slot value encoded hsize := by
  obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ :=
    complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  obtain ⟨next,heval,hnext⟩ := hprefix slot slot.isLt
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    successful_parameter_load (initial:=initial) p thread (runState (initial:=initial) p profile thread O slot.val) next slot O heval
  obtain ⟨_,_,hq,_⟩ :=
    complete_parameter_prefix (initial:=initial) p profile thread O steps hexit slot.val (by omega)
  exact ⟨value,encoded,hsize,ho,ht,he,hnext.trans hn⟩

theorem complete_parameter_read_in_graph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) (id : Nat),
      EntryParameters.readValue (memory (initial:=initial) p).entryParameters
        (slotAddress p slot) (slotType slot)=some (value,encoded) ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      (e.toGraph rf co sc).event? id=some (parameterEvent p thread slot encoded hsize) ∧
      ∀ i : Fin encoded.size,
        (e.toGraph rf co sc).toByteGraph.reads id ⟨2,slotOffset slot+i.val⟩ (encoded.bytes i) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    complete_actual_parameter (initial:=initial) p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) slot
  obtain ⟨_,_,_,hi,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) slot.val (by omega)
  have hprefixEvent : parameterEvent p thread slot encoded hsize ∈
      (runState (initial:=initial) p profile thread (e.execution.oracle thread) (slot.val+1)).events := by
    rw [hn]
    simp [parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
      parameterEvent,hi]
  obtain ⟨_,hrunning,_,_,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 5 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) (e.execution.oracle thread) (e.execution.steps thread) 5 (complete thread) hrunning
  have hthread := MachineState.run_event_mem_of_le program (geometry p) thread profile (memory (initial:=initial) p)
    (e.execution.oracle thread) admission.instructions (slot.val+1) (e.execution.steps thread)
    (by omega) (parameterEvent p thread slot encoded hsize) hprefixEvent
  have hraw : parameterEvent p thread slot encoded hsize ∈ e.execution.events :=
    (e.execution.event_mem _).mpr ⟨thread,hthread⟩
  have hglobal : parameterEvent p thread slot encoded hsize ∈ e.events := by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hraw))
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hglobal
  refine ⟨value,encoded,hsize,id,ho,ht,he,hid,?_⟩
  intro i
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩,?_,
    parameterAccess p slot encoded hsize,rfl,
    (parameterAccess p slot encoded hsize).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (parameterAccess p slot encoded hsize) i,
    parameter_byte_resolves (initial:=initial) p slot encoded hsize i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl

theorem complete_parameter_normal_form {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    ∃ answers : ∀ slot,ParameterArgument slot,
      (∀ slot,argumentSource (initial:=initial) p slot (answers slot)) ∧
      ∀ count,count≤5 → runState (initial:=initial) p profile thread O count=parameterPrefix p thread answers count := by
  classical
  have existence : ∀ slot : ParameterSlot,
      ∃ answer : ParameterArgument slot,
        argumentSource (initial:=initial) p slot answer ∧
        runState (initial:=initial) p profile thread O (slot.val+1)=
          parameterResult p thread (runState (initial:=initial) p profile thread O slot.val) slot
            answer.value answer.encoded answer.size := by
    intro slot
    obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
      complete_actual_parameter (initial:=initial) p profile thread O steps hexit slot
    exact ⟨⟨value,encoded,hsize,ht,he⟩,ho,hn⟩
  let answers : ∀ slot,ParameterArgument slot:=fun slot=>Classical.choose (existence slot)
  have selected (slot : ParameterSlot) := Classical.choose_spec (existence slot)
  refine ⟨answers,fun slot=>(selected slot).1,?_⟩
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    have hlt : count<5 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState (initial:=initial) p profile thread O (count+1)=
      parameterResult p thread (runState (initial:=initial) p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) (count : Nat) (hc : count≤5) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=0 ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<5 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) (slot : ParameterSlot) :
    (parameterPrefix p thread answers 5).registers (slotDst slot)=some (answers slot).value := by
  fin_cases slot <;> simp [parameterPrefix,parameterResult,MachineState.write,
    MachineState.advance,MachineState.emitMemory,MachineState.initial,slotDst,PTX.put]

theorem unsigned64_shape (value : Scalar) (ht : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=64 at ht
    cases ht
    exact ⟨bits,rfl⟩

theorem unsigned32_shape (value : Scalar) (ht : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : BitVec 32,value=.bits 32 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=32 at ht
    cases ht
    exact ⟨bits,rfl⟩

theorem real32_shape (value : Scalar) (ht : (ScalarType.float .f32).accepts value) :
    ∃ x : ℝ,value=.real .f32 x := by
  cases value with
  | predicate _=>cases ht
  | bits _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | real format x=>
    change FloatFormat.f32=format at ht
    cases ht
    exact ⟨x,rfl⟩

theorem complete_parameter_registers {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    ∃ (xptr yptr : BitVec 64) (n : BitVec 32) (alpha beta : ℝ),
      parameterValueSource (initial:=initial) p 0 (.bits 64 xptr) ∧ parameterValueSource (initial:=initial) p 1 (.bits 64 yptr) ∧
      parameterValueSource (initial:=initial) p 2 (.bits 32 n) ∧ parameterValueSource (initial:=initial) p 3 (.real .f32 alpha) ∧ parameterValueSource (initial:=initial) p 4 (.real .f32 beta) ∧
      (runState (initial:=initial) p profile thread O 5).registers 6=some (.bits 64 xptr) ∧
      (runState (initial:=initial) p profile thread O 5).registers 7=some (.bits 64 yptr) ∧
      (runState (initial:=initial) p profile thread O 5).registers 1=some (.bits 32 n) ∧
      (runState (initial:=initial) p profile thread O 5).registers 11=some (.real .f32 alpha) ∧
      (runState (initial:=initial) p profile thread O 5).registers 12=some (.real .f32 beta) := by
  obtain ⟨answers,ho,hstates⟩ := complete_parameter_normal_form (initial:=initial) p profile thread O steps hexit
  obtain ⟨xptr,hx⟩ := unsigned64_shape (answers 0).value (answers 0).typed
  obtain ⟨yptr,hy⟩ := unsigned64_shape (answers 1).value (answers 1).typed
  obtain ⟨n,hn⟩ := unsigned32_shape (answers 2).value (answers 2).typed
  obtain ⟨alpha,ha⟩ := real32_shape (answers 3).value (answers 3).typed
  obtain ⟨beta,hb⟩ := real32_shape (answers 4).value (answers 4).typed
  refine ⟨xptr,yptr,n,alpha,beta,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨(answers 0).encoded,by simpa [argumentSource,hx] using ho 0⟩
  · exact ⟨(answers 1).encoded,by simpa [argumentSource,hy] using ho 1⟩
  · exact ⟨(answers 2).encoded,by simpa [argumentSource,hn] using ho 2⟩
  · exact ⟨(answers 3).encoded,by simpa [argumentSource,ha] using ho 3⟩
  · exact ⟨(answers 4).encoded,by simpa [argumentSource,hb] using ho 4⟩
  · rw [hstates 5 (by omega)];exact (parameter_prefix_register p thread answers 0).trans (congrArg some hx)
  · rw [hstates 5 (by omega)];exact (parameter_prefix_register p thread answers 1).trans (congrArg some hy)
  · rw [hstates 5 (by omega)];exact (parameter_prefix_register p thread answers 2).trans (congrArg some hn)
  · rw [hstates 5 (by omega)];exact (parameter_prefix_register p thread answers 3).trans (congrArg some ha)
  · rw [hstates 5 (by omega)];exact (parameter_prefix_register p thread answers 4).trans (congrArg some hb)

theorem index_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    index p thread<p.grid*p.block := by
  have ht : thread.localThread.x.val<p.block:=thread.localThread.x.isLt
  have hb : thread.block.x.val<p.grid:=thread.block.x.isLt
  calc
    index p thread=thread.block.x.val*p.block+thread.localThread.x.val:=rfl
    _<thread.block.x.val*p.block+p.block:=Nat.add_lt_add_left ht _
    _=(thread.block.x.val+1)*p.block:=(Nat.succ_mul _ _).symm
    _≤p.grid*p.block:=Nat.mul_le_mul_right p.block hb

theorem index_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid*p.block≤2^32) :
    ((BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block)+
      BitVec.ofNat 32 thread.localThread.x.val).toNat=index p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (index_lt_launch p thread) hbound

theorem index_injective (p : Params) :
    Function.Injective (index p) := by
  intro a b h
  have ha : a.localThread.x.val<p.block:=a.localThread.x.isLt
  have hb : b.localThread.x.val<p.block:=b.localThread.x.isLt
  have hlocal : a.localThread.x.val=b.localThread.x.val := by
    have hm:=congrArg (fun n=>n%p.block) h
    simpa [index,Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hm
  have hproduct : a.block.x.val*p.block=b.block.x.val*p.block := by
    unfold index at h
    omega
  have hblock : a.block.x.val=b.block.x.val :=
    Nat.mul_right_cancel (Nat.zero_lt_of_lt ha) hproduct
  have coord_eq {d : Nat} (a b : Coord3 ⟨d,1,1⟩) (hx : a.x=b.x) : a=b := by
    cases a with
    | mk ax ay az =>
      cases b with
      | mk bx byCoord bz =>
        cases hx
        have hy : ay=byCoord:=Subsingleton.elim _ _
        have hz : az=bz:=Subsingleton.elim _ _
        cases hy;cases hz;rfl
  have hbloc : a.block=b.block := coord_eq _ _ (Fin.ext hblock)
  have hloc : a.localThread=b.localThread := coord_eq _ _ (Fin.ext hlocal)
  cases a;cases b;cases hbloc;cases hloc;rfl

theorem output_thread_index (p : Params) (hpositive : 0<p.block)
    (hcoverage : p.n.toNat≤p.grid*p.block) (i : Fin p.n.toNat) :
    index p (outputThread p hpositive hcoverage i)=i.val := by
  change (i.val/p.block)*p.block+i.val%p.block=i.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i.val p.block

theorem actual_move_block {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX)))=.ok (afterBlock p thread s) := rfl

theorem actual_move_block_size {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterBlock p thread s).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.move (.unsigned .w32) 3 (.special .ntidX)))=.ok (afterBlockSize p thread s) := rfl

theorem actual_move_local {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterBlockSize p thread s).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.move (.unsigned .w32) 4 (.special .tidX)))=.ok (afterLocal p thread s) := rfl

theorem actual_index_mad {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (s : MachineState) :
    (afterLocal p thread s).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4)))=
      .ok (afterIndex p thread s) := by
  simp [afterLocal,afterBlockSize,afterBlock,afterIndex,MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,
    MachineState.operand,MachineState.bits,MachineState.write,MachineState.advance,PTX.put,
    MachineState.productBits,MachineState.productWidth,IntegerWidth.bits,pure,bind,Except.bind,Except.pure]
  rfl

theorem complete_index_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    runState (initial:=initial) p profile thread O 9=afterIndex p thread (runState (initial:=initial) p profile thread O 5) := by
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  have h6 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 5
    (runState (initial:=initial) p profile thread O 5) (afterBlock p thread (runState (initial:=initial) p profile thread O 5))
    (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))) rfl hs
    (by rw [hpc];rfl) (actual_move_block (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 6=_ at h6
  have h7 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 6
    (afterBlock p thread (runState (initial:=initial) p profile thread O 5))
    (afterBlockSize p thread (runState (initial:=initial) p profile thread O 5))
    (.scalar (.move (.unsigned .w32) 3 (.special .ntidX))) h6
    (by simpa only [afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_block_size (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 7=_ at h7
  have h8 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 7
    (afterBlockSize p thread (runState (initial:=initial) p profile thread O 5))
    (afterLocal p thread (runState (initial:=initial) p profile thread O 5))
    (.scalar (.move (.unsigned .w32) 4 (.special .tidX))) h7
    (by simpa only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_local (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 8=_ at h8
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 8
    (afterLocal p thread (runState (initial:=initial) p profile thread O 5))
    (afterIndex p thread (runState (initial:=initial) p profile thread O 5))
    (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))) h8
    (by simpa only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_mad (initial:=initial) p profile thread O _)

theorem actual_index_compare {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hn : s.registers 1=some (.bits 32 n)) :
    (afterIndex p thread s).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none))=
      .ok (afterCompare p thread s n) := by
  simp [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,hn,IntegerWidth.bits,
    combinePredicates,indexWord,inactive,pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_index_branch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hs : s.status=.running) :
    (afterCompare p thread s n).step (geometry p) thread profile (memory (initial:=initial) p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 17)⟩=afterGuard p thread s n := by
  cases h : inactive p thread n <;>
    simp [afterCompare,afterGuard,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,
      MachineState.write,MachineState.advance,PTX.put,hs,h,pure,Except.pure]

theorem complete_guard_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    ∃ n : BitVec 32,parameterValueSource (initial:=initial) p 2 (.bits 32 n) ∧
      runState (initial:=initial) p profile thread O 11=afterGuard p thread (runState (initial:=initial) p profile thread O 5) n := by
  obtain ⟨xptr,yptr,n,alpha,beta,hx,hy,hn,ha,hb,hrx,hry,hrn,hra,hrb⟩ :=
    complete_parameter_registers (initial:=initial) p profile thread O steps hexit
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  have h9:=complete_index_prefix (initial:=initial) p profile thread O steps hexit
  have h10 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 9
    (afterIndex p thread (runState (initial:=initial) p profile thread O 5))
    (afterCompare p thread (runState (initial:=initial) p profile thread O 5) n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)) h9
    (by simpa only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_compare (initial:=initial) p profile thread O _ n hrn)
  change runState (initial:=initial) p profile thread O 10=_ at h10
  refine ⟨n,hn,?_⟩
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O (runState (initial:=initial) p profile thread O 10)=_
  rw [h10]
  have hcs : (afterCompare p thread (runState (initial:=initial) p profile thread O 5) n).status=.running := by
    simpa only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance] using hs
  have hcpc : (afterCompare p thread (runState (initial:=initial) p profile thread O 5) n).pc=10 := by
    simp only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc]
  simp only [MachineState.tick,hcs,hcpc]
  change (afterCompare p thread (runState (initial:=initial) p profile thread O 5) n).step (geometry p) thread
    profile (memory (initial:=initial) p) O ⟨some ⟨0,false⟩,.scalar (.branch 17)⟩=_
  exact actual_index_branch (initial:=initial) p profile thread O _ n hs

theorem inactive_run_exits {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hs : s.status=.running) (hinactive : inactive p thread n=true)
    (h11 : runState (initial:=initial) p profile thread O 11=afterGuard p thread s n) :
    runState (initial:=initial) p profile thread O 12=exitResult p thread (afterGuard p thread s n) := by
  apply MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 11
    (afterGuard p thread s n) (exitResult p thread (afterGuard p thread s n)) (.scalar .exit) h11
  · simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs]
  · simp [afterGuard,hinactive,program]
  · rfl

theorem complete_inactive_run_normal_form {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (n : BitVec 32)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (h11 : runState (initial:=initial) p profile thread O 11=afterGuard p thread (runState (initial:=initial) p profile thread O 5) n)
    (hinactive : inactive p thread n=true) :
    12≤steps ∧ runState (initial:=initial) p profile thread O steps=
      exitResult p thread (afterGuard p thread (runState (initial:=initial) p profile thread O 5) n) := by
  obtain ⟨_,hs,_,_,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  have h11running : (runState (initial:=initial) p profile thread O 11).status=.running := by
    rw [h11]
    simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs]
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps 11 hexit h11running
  have h12 := inactive_run_exits (initial:=initial) p profile thread O _ n hs hinactive h11
  have h12exit : (runState (initial:=initial) p profile thread O 12).status=.exited := by rw [h12];rfl
  have hfreeze:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p) O
    12 (steps-12) h12exit
  have hsum : 12+(steps-12)=steps := by omega
  rw [hsum] at hfreeze
  exact ⟨by omega,hfreeze.trans h12⟩

theorem actual_affine_fma {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (alpha x beta : ℝ)
    (ha : s.registers 11=some (.real .f32 alpha))
    (hx : s.registers 13=some (.real .f32 x))
    (hb : s.registers 12=some (.real .f32 beta)) :
    s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 14
        (.register 11) (.register 13) (.register 12)))=
      .ok (s.advance.write 14 (.real .f32 (alpha*x+beta))) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,ha,hx,hb,
    MachineState.real,MachineState.saturateReal,realFma,pure,bind,Except.bind,Except.pure]

theorem actual_wide_offset {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hinactive : inactive p thread n=false) :
    (afterGuard p thread s n).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.product .wide false .w32 8 (.register 5) (.immediate (.bits 32 4))))=
      .ok (afterOffset p thread s n) := by
  simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,
    MachineState.productBits,MachineState.productWidth,integerWideProduct,indexWord,
    pure,bind,Except.bind,Except.pure]
  simp [BitVec.cast,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]

theorem actual_input_pointer {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (xptr : BitVec 64) (hx : s.registers 6=some (.bits 64 xptr)) :
    (afterOffset p thread s n).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.integerBinary .add false .w64 9 (.register 6) (.register 8)))=
      .ok (afterInputPointer p thread s n xptr) := by
  cases h : inactive p thread n <;>
    simp [afterInputPointer,afterOffset,afterGuard,h,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,hx,
      MachineState.chooseInteger,integerBinary,
      pure,bind,Except.bind,Except.pure] <;> rfl

theorem active_run_input_pointer {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (n : BitVec 32) (xptr : BitVec 64)
    (hpc : s.pc=5) (hs : s.status=.running) (hx : s.registers 6=some (.bits 64 xptr))
    (hinactive : inactive p thread n=false)
    (h11 : runState (initial:=initial) p profile thread O 11=afterGuard p thread s n) :
    runState (initial:=initial) p profile thread O 13=afterInputPointer p thread s n xptr := by
  have h12 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 11
    (afterGuard p thread s n) (afterOffset p thread s n)
    (.scalar (.product .wide false .w32 8 (.register 5) (.immediate (.bits 32 4)))) h11
    (by simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs])
    (by simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc,program])
    (actual_wide_offset (initial:=initial) p profile thread O s n hinactive)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 12
    (afterOffset p thread s n) (afterInputPointer p thread s n xptr)
    (.scalar (.integerBinary .add false .w64 9 (.register 6) (.register 8))) h12
    (by simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs])
    (by simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc,program])
    (actual_input_pointer (initial:=initial) p profile thread O s n xptr hx)

theorem successful_input_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory (initial:=initial) p) O inputLoad=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread inputLoad.address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=inputResult p thread s x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O inputLoad h
  obtain ⟨x,rfl⟩ := real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have oracleSource:=MachineState.readLoadValue_oracle_of_nonparam
    (memory (initial:=initial) p) ((geometry p).threadId thread) O s.query .global raw
    (.float .f32) (.real .f32 x) (by decide) (by first | rfl | cases input <;> rfl) ho
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory (initial:=initial) p)
    inputLoad raw (by decide) hr (by rfl)
  rw [cursor] at hn
  exact ⟨raw,x,access,hr,oracleSource,haccess,hn⟩

theorem complete_active_input {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (n : BitVec 32) (xptr : BitVec 64)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (hx : (runState (initial:=initial) p profile thread O 5).registers 6=some (.bits 64 xptr))
    (hinactive : inactive p thread n=false)
    (h11 : runState (initial:=initial) p profile thread O 11=afterGuard p thread (runState (initial:=initial) p profile thread O 5) n) :
    ∃ (x : ℝ) (access : MemoryAccess SymbolicByte),
      O 0=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      runState (initial:=initial) p profile thread O 14=
        inputResult p thread (afterInputPointer p thread (runState (initial:=initial) p profile thread O 5) n xptr) x access := by
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  have h13 := active_run_input_pointer (initial:=initial) p profile thread O _ n xptr hpc hs hx hinactive h11
  have h13s : (runState (initial:=initial) p profile thread O 13).status=.running := by
    rw [h13]
    simp [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
      afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hs]
  have h13pc : (runState (initial:=initial) p profile thread O 13).pc=13 := by
    rw [h13]
    simp [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
      afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc]
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps 13 hexit h13s
  obtain ⟨next,heval,h14⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) O steps 13 inputLoad hexit hbefore h13s
    (by rw [h13pc];rfl)
  change (runState (initial:=initial) p profile thread O 13).evalLoad (geometry p) thread (memory (initial:=initial) p) O inputLoad=.ok next at heval
  change runState (initial:=initial) p profile thread O 14=next at h14
  rw [h13] at heval
  obtain ⟨raw,x,access,hr,ho,haccess,hn⟩ := successful_input_load (initial:=initial) p thread _ next O heval
  have hraw : raw=xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4) := by
    have hptr : (afterInputPointer p thread (runState (initial:=initial) p profile thread O 5) n xptr).memoryPointer
      (geometry p) thread inputLoad.address=
        .ok (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) := by
      change Except.ok ((xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_
      simp
    exact Except.ok.inj (hr.symm.trans hptr)
  subst raw
  refine ⟨x,access,?_,haccess,h14.trans hn⟩
  simpa [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
    afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hq] using ho

theorem actual_output_pointer {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (n : BitVec 32) (xptr yptr : BitVec 64) (alpha x beta : ℝ) (read : MemoryAccess SymbolicByte)
    (hy : s.registers 7=some (.bits 64 yptr)) :
    (afterFma p thread s n xptr alpha x beta read).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (.integerBinary .add false .w64 10 (.register 7) (.register 8)))=
      .ok (afterOutputPointer p thread s n xptr yptr alpha x beta read) := by
  cases h : inactive p thread n <;>
    simp [afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,h,
      afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put,IntegerWidth.bits,hy,
      MachineState.chooseInteger,integerBinary,pure,bind,Except.bind,Except.pure] <;> rfl

theorem active_run_before_store {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (n : BitVec 32) (xptr yptr : BitVec 64) (alpha x beta : ℝ) (read : MemoryAccess SymbolicByte)
    (hpc : s.pc=5) (hs : s.status=.running)
    (ha : s.registers 11=some (.real .f32 alpha)) (hb : s.registers 12=some (.real .f32 beta))
    (hy : s.registers 7=some (.bits 64 yptr))
    (hinactive : inactive p thread n=false)
    (h14 : runState (initial:=initial) p profile thread O 14=
      inputResult p thread (afterInputPointer p thread s n xptr) x read) :
    runState (initial:=initial) p profile thread O 16=afterOutputPointer p thread s n xptr yptr alpha x beta read := by
  have h15 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 14
    (inputResult p thread (afterInputPointer p thread s n xptr) x read)
    (afterFma p thread s n xptr alpha x beta read)
    (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 14
      (.register 11) (.register 13) (.register 12))) h14
    (by simp [inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
      MachineState.emitMemory,hs])
    (by simp [inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
      MachineState.emitMemory,hpc,program])
    (actual_affine_fma (initial:=initial) p profile thread O _ alpha x beta
      (by simp [inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
        afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
        MachineState.emitMemory,PTX.put,ha])
      (by simp [inputResult,MachineState.write,PTX.put])
      (by simp [inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
        afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
        MachineState.emitMemory,PTX.put,hb]))
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 15
    (afterFma p thread s n xptr alpha x beta read)
    (afterOutputPointer p thread s n xptr yptr alpha x beta read)
    (.scalar (.integerBinary .add false .w64 10 (.register 7) (.register 8))) h15
    (by simp [afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
      MachineState.emitMemory,hs])
    (by simp [afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,
      afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
      MachineState.emitMemory,hpc,program])
    (actual_output_pointer (initial:=initial) p profile thread O s n xptr yptr alpha x beta read hy)

theorem successful_output_store {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (value : ℝ)
    (hv : s.registers 14=some (.real .f32 value))
    (h : s.evalStore (geometry p) thread (memory (initial:=initial) p) outputStore=.ok next) :
    ∃ (raw : BitVec 64) (write : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread outputStore.address=.ok raw ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok write ∧
      next=outputResult p thread s write := by
  obtain ⟨raw,actual,encoded,write,hr,hactual,ht,he,hwide,hproxy,hglobal,hparam,haccess,
    hwritable,hsem,hwf,hn⟩ :=
      MachineState.evalStore_data_provenance s next (geometry p) thread (memory (initial:=initial) p) outputStore h
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.real .f32 value) := by
    simp [outputStore,MachineState.operand,hv]
  have hvalue : actual=.real .f32 value := Except.ok.inj (hactual.symm.trans hop)
  subst actual
  change some (⟨4,by decide,realBytes .f32 value⟩ : EncodedScalar)=some encoded at he
  cases he
  exact ⟨raw,write,hr,haccess,hn⟩

theorem complete_active_run_normal_form {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (n : BitVec 32) (xptr yptr : BitVec 64) (alpha x beta : ℝ) (read : MemoryAccess SymbolicByte)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (ha : (runState (initial:=initial) p profile thread O 5).registers 11=some (.real .f32 alpha))
    (hb : (runState (initial:=initial) p profile thread O 5).registers 12=some (.real .f32 beta))
    (hy : (runState (initial:=initial) p profile thread O 5).registers 7=some (.bits 64 yptr))
    (hinactive : inactive p thread n=false)
    (h14 : runState (initial:=initial) p profile thread O 14=
      inputResult p thread (afterInputPointer p thread (runState (initial:=initial) p profile thread O 5) n xptr) x read) :
    ∃ write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 (alpha*x+beta)⟩ 4=.ok write ∧
      18≤steps ∧ runState (initial:=initial) p profile thread O steps=
        exitResult p thread (outputResult p thread
          (afterOutputPointer p thread (runState (initial:=initial) p profile thread O 5) n xptr yptr alpha x beta read) write) := by
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 5 (by omega)
  have h16:=active_run_before_store (initial:=initial) p profile thread O _ n xptr yptr alpha x beta read hpc hs ha hb hy hinactive h14
  let beforeStore:=afterOutputPointer p thread (runState (initial:=initial) p profile thread O 5) n xptr yptr alpha x beta read
  have h16s : (runState (initial:=initial) p profile thread O 16).status=.running := by
    rw [h16]
    simp [afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,
      afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,MachineState.emitMemory,hs]
  have h16pc : (runState (initial:=initial) p profile thread O 16).pc=16 := by
    rw [h16]
    simp [afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hinactive,
      afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,MachineState.emitMemory,hpc]
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps 16 hexit h16s
  obtain ⟨next,heval,h17⟩ := MachineState.run_unconditional_opcode_success_of_exit program
    (geometry p) thread profile (memory (initial:=initial) p) O steps 16 (.store outputStore) hexit hbefore h16s
    (by rw [h16pc];rfl)
  change (runState (initial:=initial) p profile thread O 16).evalStore (geometry p) thread (memory (initial:=initial) p) outputStore=.ok next at heval
  rw [h16] at heval
  have hvalue : beforeStore.registers 14=some (.real .f32 (alpha*x+beta)) := by
    simp [beforeStore,afterOutputPointer,afterFma,MachineState.advance,MachineState.write,PTX.put]
  obtain ⟨raw,write,hr,haccess,hn⟩ := successful_output_store (initial:=initial) p thread beforeStore next (alpha*x+beta) hvalue heval
  have hraw : raw=yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4) := by
    have hp : beforeStore.memoryPointer (geometry p) thread outputStore.address=
        .ok (yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) := by
      change Except.ok ((yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_
      simp
    exact Except.ok.inj (hr.symm.trans hp)
  subst raw
  change runState (initial:=initial) p profile thread O 17=next at h17
  have h17result : runState (initial:=initial) p profile thread O 17=outputResult p thread beforeStore write := h17.trans hn
  have h17s : (outputResult p thread beforeStore write).status=.running := by
    change beforeStore.status=.running
    simpa only [h16] using h16s
  have h17pc : (outputResult p thread beforeStore write).pc=17 := by
    change beforeStore.pc+1=17
    have he : beforeStore.pc=16 := by simpa only [h16] using h16pc
    omega
  have h18:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 17
    (outputResult p thread beforeStore write) (exitResult p thread (outputResult p thread beforeStore write))
    (.scalar .exit) h17result h17s (by rw [h17pc];rfl) rfl
  have hbound := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) O steps 17 hexit (by change (runState (initial:=initial) p profile thread O 17).status=.running;rw [h17result];exact h17s)
  have h18exit : (runState (initial:=initial) p profile thread O 18).status=.exited := by
    change runState (initial:=initial) p profile thread O 18=_ at h18
    rw [h18];rfl
  have hfreeze:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p) O
    18 (steps-18) h18exit
  have hsum : 18+(steps-18)=steps := by omega
  rw [hsum] at hfreeze
  exact ⟨write,haccess,by omega,hfreeze.trans h18⟩

theorem complete_run_normal_form {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    ∃ (xptr yptr : BitVec 64) (n : BitVec 32) (alpha beta : ℝ),
      parameterValueSource (initial:=initial) p 0 (.bits 64 xptr) ∧ parameterValueSource (initial:=initial) p 1 (.bits 64 yptr) ∧
      parameterValueSource (initial:=initial) p 2 (.bits 32 n) ∧ parameterValueSource (initial:=initial) p 3 (.real .f32 alpha) ∧ parameterValueSource (initial:=initial) p 4 (.real .f32 beta) ∧
      ((inactive p thread n=true ∧ 12≤steps ∧ runState (initial:=initial) p profile thread O steps=
        exitResult p thread (afterGuard p thread (runState (initial:=initial) p profile thread O 5) n)) ∨
       (inactive p thread n=false ∧
        ∃ (x : ℝ) (read write : MemoryAccess SymbolicByte),
          O 0=.scalar (.real .f32 x) ∧
          MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
            (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
            ⟨4,by decide,realBytes .f32 x⟩ 4=.ok read ∧
          MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
            (yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
            ⟨4,by decide,realBytes .f32 (alpha*x+beta)⟩ 4=.ok write ∧
          18≤steps ∧ runState (initial:=initial) p profile thread O steps=
            exitResult p thread (outputResult p thread
              (afterOutputPointer p thread (runState (initial:=initial) p profile thread O 5) n
                xptr yptr alpha x beta read) write))) := by
  obtain ⟨xptr,yptr,n,alpha,beta,hx,hy,hn,ha,hb,hrx,hry,hrn,hra,hrb⟩ :=
    complete_parameter_registers (initial:=initial) p profile thread O steps hexit
  obtain ⟨actualN,hactualN,h11⟩ := complete_guard_prefix (initial:=initial) p profile thread O steps hexit
  have hword : actualN=n := by
    have same:=parameter_value_source_unique (initial:=initial) p 2
      (.bits 32 actualN) (.bits 32 n) hactualN hn
    have heq := congrArg (fun answer : Scalar=>match answer with
      | .bits _ value=>value.toNat | _=>0) same
    exact BitVec.eq_of_toNat_eq heq
  subst actualN
  refine ⟨xptr,yptr,n,alpha,beta,hx,hy,hn,ha,hb,?_⟩
  cases hinactive : inactive p thread n with
  | true =>
    exact Or.inl ⟨rfl,complete_inactive_run_normal_form (initial:=initial) p profile thread O steps n hexit h11 hinactive⟩
  | false =>
    obtain ⟨x,read,hinput,hread,h14⟩ :=
      complete_active_input (initial:=initial) p profile thread O steps n xptr hexit hrx hinactive h11
    obtain ⟨write,hwrite,hsteps,hfinal⟩ :=
      complete_active_run_normal_form (initial:=initial) p profile thread O steps n xptr yptr alpha x beta read
        hexit hra hrb hry hinactive h14
    exact Or.inr ⟨rfl,x,read,write,hinput,hread,hwrite,hsteps,hfinal⟩

#print axioms parameter_byte_resolves
#print axioms truncate64
#print axioms parameter_access_valid
#print axioms actual_parameter_load
#print axioms parameter_encoding_size
#print axioms successful_parameter_load
#print axioms source_parameter_fetch
#print axioms complete_parameter_prefix
#print axioms complete_actual_parameter
#print axioms complete_parameter_read_in_graph
#print axioms complete_parameter_normal_form
#print axioms parameter_prefix_frame
#print axioms parameter_prefix_register
#print axioms unsigned64_shape
#print axioms unsigned32_shape
#print axioms real32_shape
#print axioms complete_parameter_registers
#print axioms index_lt_launch
#print axioms index_word_no_wrap
#print axioms index_injective
#print axioms output_thread_index
#print axioms actual_move_block
#print axioms actual_move_block_size
#print axioms actual_move_local
#print axioms actual_index_mad
#print axioms complete_index_prefix
#print axioms actual_index_compare
#print axioms actual_index_branch
#print axioms complete_guard_prefix
#print axioms inactive_run_exits
#print axioms complete_inactive_run_normal_form
#print axioms actual_affine_fma
#print axioms actual_wide_offset
#print axioms actual_input_pointer
#print axioms active_run_input_pointer
#print axioms successful_input_load
#print axioms complete_active_input
#print axioms actual_output_pointer
#print axioms active_run_before_store
#print axioms successful_output_store
#print axioms complete_active_run_normal_form
#print axioms complete_run_normal_form

end Elementwise
