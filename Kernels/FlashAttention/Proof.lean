import Kernels.FlashAttention.DirectParameterProof
namespace FlashAttention
open PTX.Model
set_option maxHeartbeats 4000000
theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem complete_parameter_prefix {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤8) :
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
    · rw [hnext,hqnext];simpa only [parameterLoad,MachineState.loadNextQuery,↓reduceIte] using hquery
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
    complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 8 (by omega)
  obtain ⟨next,heval,hnext⟩ := hprefix slot slot.isLt
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    successful_parameter_load p thread (runState (initial:=initial) p profile thread O slot.val) next slot O heval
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
        (e.toGraph rf co sc).toByteGraph.reads id ⟨4,slotOffset slot+i.val⟩ (encoded.bytes i) := by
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
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory (initial:=initial) p) (e.execution.oracle thread) (e.execution.steps thread) 8 (complete thread) hrunning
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
      ∀ count,count≤8 → runState (initial:=initial) p profile thread O count=parameterPrefix p thread answers count := by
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
    have hlt : count<8 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState (initial:=initial) p profile thread O (count+1)=
      parameterResult p thread (runState (initial:=initial) p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) (count : Nat) (hc : count≤8) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=0 ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<8 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) (slot : ParameterSlot) :
    (parameterPrefix p thread answers 8).registers (slotDst slot)=some (answers slot).value := by
  fin_cases slot <;> simp [parameterPrefix,parameterResult,MachineState.write,
    MachineState.advance,MachineState.emitMemory,MachineState.initial,slotDst,PTX.put]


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

end FlashAttention
