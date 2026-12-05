import Kernels.MoERouting.ParameterProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def parameterEvent (p : Params) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,slot.val+1,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩⟩

theorem complete_actual_parameter (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (_hexit : (runState p profile thread O steps).status=.exited)
    (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      value=(parameterArguments p slot).value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      runState p profile thread O (slot.val+1)=
        parameterResult p thread (runState p profile thread O slot.val) slot value encoded hsize := by
  let arg:=parameterArguments p slot
  refine ⟨arg.value,arg.encoded,arg.size,rfl,arg.typed,arg.encoding,?_⟩
  rw [actual_parameter_prefix p profile thread O (slot.val+1) (by omega),
    actual_parameter_prefix p profile thread O slot.val (by omega)]
  simp only [parameterPrefix,slot.isLt,↓reduceDIte]
  rfl

theorem complete_parameter_read_in_graph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) (id : Nat),
      value=(parameterArguments p slot).value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      (e.toGraph rf co sc).event? id=some (parameterEvent p thread slot encoded hsize) ∧
      ∀ i : Fin encoded.size,
        (e.toGraph rf co sc).toByteGraph.reads id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    complete_actual_parameter p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) slot
  obtain ⟨_,_,_,hi,_⟩ := complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) slot.val (by omega)
  have hprefixEvent : parameterEvent p thread slot encoded hsize ∈
      (runState p profile thread (e.execution.oracle thread) (slot.val+1)).events := by
    rw [hn]
    simp [parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
      parameterEvent,hi]
  obtain ⟨_,hrunning,_,_,_⟩ := complete_parameter_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 4 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) (e.execution.oracle thread) (e.execution.steps thread) 4 (complete thread) hrunning
  have hthread := MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p)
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
    parameter_byte_resolves p slot encoded hsize i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl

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


theorem complete_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ (left right output : BitVec 64) (n : BitVec 32),
      (parameterArguments p 0).value=.bits 64 left ∧ (parameterArguments p 1).value=.bits 64 right ∧
      (parameterArguments p 2).value=.bits 64 output ∧ (parameterArguments p 3).value=.bits 32 n ∧
      (runState p profile thread O 4).registers 7=some (.bits 64 left) ∧
      (runState p profile thread O 4).registers 8=some (.bits 64 right) ∧
      (runState p profile thread O 4).registers 9=some (.bits 64 output) ∧
      (runState p profile thread O 4).registers 1=some (.bits 32 n) := by
  refine ⟨p.score0,p.score1,p.route,p.n,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · exact actual_parameter_register p profile thread O 0
  · exact actual_parameter_register p profile thread O 1
  · exact actual_parameter_register p profile thread O 2
  · exact actual_parameter_register p profile thread O 3


#print axioms complete_actual_parameter
#print axioms complete_parameter_read_in_graph
#print axioms complete_parameter_normal_form
#print axioms parameter_prefix_frame
#print axioms parameter_prefix_register
#print axioms unsigned64_shape
#print axioms unsigned32_shape
#print axioms real32_shape
#print axioms complete_parameter_registers
end MoERouting
