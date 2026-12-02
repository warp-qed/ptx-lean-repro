import Kernels.AmpereTiledMatmul.Kernel
import Frontend.Parameters
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem source_program : decodedProgram=.ok program := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList,0,1⟩,⟨"%r".toList,24,32⟩,
      ⟨"%rd".toList,18,64⟩,⟨"%a".toList,4,32⟩,
      ⟨"%b".toList,2,32⟩,⟨"%c".toList,4,32⟩],parameterSymbols⟩
  have zero : Source.hexadecimalRealLiteral .f32 "0f00000000"=.ok (0:ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 0=.ok (0:ℚ)
    norm_num [Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have operand : Source.realSourceOperand env .f32 (.literal "0f00000000")=
      .ok (.immediate (.real .f32 0)) := by
    simp [Source.realSourceOperand,zero,pure,Except.pure,bind,Except.bind]
  change ((match Source.realSourceOperand env .f32 (.literal "0f00000000") with
    | .error reason=>Except.error reason
    | .ok v0=>match Source.realSourceOperand env .f32 (.literal "0f00000000") with
      | .error reason=>Except.error reason
      | .ok v1=>match Source.realSourceOperand env .f32 (.literal "0f00000000") with
        | .error reason=>Except.error reason
        | .ok v2=>match Source.realSourceOperand env .f32 (.literal "0f00000000") with
          | .error reason=>Except.error reason
          | .ok v3=>Except.ok ((((program.set 70
              ⟨none,.scalar (.move (.float .f32) 49 v0)⟩).set 71
              ⟨none,.scalar (.move (.float .f32) 50 v1)⟩).set 72
              ⟨none,.scalar (.move (.float .f32) 51 v2)⟩).set 73
              ⟨none,.scalar (.move (.float .f32) 52 v3)⟩)) :
      Source.M (List Instruction))=Except.ok program
  simp only [operand] <;> rfl


theorem source_instruction_count : program.length=109 := by rfl

theorem program_admitted : checkFoundationProgram program=.ok () := by rfl

theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) : KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address first second ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha

theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← Source.parameterDeclarations
        Kernels.AmpereTiledMatmul.Source.sourceFunction0.header
      let layout ← Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=
      .ok (parameterSymbols.take 6) := by rfl

theorem initialFor_parameter (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) (i : Fin 36) :
    initialFor p a b other ⟨3,i.val⟩=parameterByte p i := by
  simp [initialFor,i.isLt] <;> rfl

theorem initialFor_inputA (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) (i : Fin (2*(p.m.toNat*p.k.toNat))) :
    initialFor p a b other ⟨0,i.val⟩=matrixByte .f16 false p.m.toNat p.k.toNat a i := by
  simp [initialFor,i.isLt] <;> rfl

theorem initialFor_inputB (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) (i : Fin (2*(p.k.toNat*p.n.toNat))) :
    initialFor p a b other ⟨1,i.val⟩=matrixByte .f16 true p.k.toNat p.n.toNat b i := by
  simp [initialFor,i.isLt] <;> rfl

theorem initialFor_pre (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory)
    (hg : (geometry p).structuralValidity) (hw : 0<p.warps ∧ p.warps≤32)
    (hm : 16∣p.m.toNat) (hn : 8∣p.n.toNat) (hk : 16∣p.k.toNat)
    (hc : tileCount p≤p.grid.toNat*p.warps)
    (ha : ∀ buffer,0<p.elements buffer →
      (p.pointer buffer).toNat%(if buffer=.c then 4 else 16)=0)
    (hwrap : ∀ buffer,(p.pointer buffer).toNat+buffer.bytes*p.elements buffer≤2^64)
    (hd : ∀ first second,first≠second →
      p.elements first=0 ∨ p.elements second=0 ∨
      (p.pointer first).toNat+first.bytes*p.elements first≤(p.pointer second).toNat ∨
      (p.pointer second).toNat+second.bytes*p.elements second≤(p.pointer first).toNat) :
    Pre p (initialFor p a b other) a b :=
  ⟨hg,hw,hm,hn,hk,hc,ha,hwrap,hd,
    initialFor_parameter p a b other,initialFor_inputA p a b other,initialFor_inputB p a b other⟩

theorem pre_satisfiable (a : Matrix 32 32) (b : Matrix 32 16) :
    ∃ initial,Pre demoParams initial a b := by
  refine ⟨initialFor demoParams a b (fun _=>.bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro buffer positive;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;> first | exact False.elim (distinct rfl) | decide

theorem zero_inner_pre_satisfiable (a : Matrix 32 0) (b : Matrix 0 16) :
    ∃ initial,Pre zeroInnerParams initial a b := by
  refine ⟨initialFor zeroInnerParams a b (fun _=>.bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,zeroInnerParams,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro buffer positive;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;> first | exact False.elim (distinct rfl) | decide

#print axioms source_program
#print axioms source_instruction_count
#print axioms program_admitted
#print axioms kernel_admitted
#print axioms parameter_symbols_from_source_layout
#print axioms initialFor_parameter
#print axioms initialFor_inputA
#print axioms initialFor_inputB
#print axioms initialFor_pre
#print axioms pre_satisfiable
#print axioms zero_inner_pre_satisfiable

/-- Half-element offsets within a warp's row-major 16x16 A tile. -/
def aRowOffset (supplier : Fin 32) : Nat :=
  16*(supplier.val%8+8*((supplier.val/8)%2))+8*(supplier.val/16)
/-- Half-element offsets within a warp's column-major 16x8 B tile.
Only lanes 0..15 supply x2 rows on sm80+. -/
def bRowOffset (supplier : Fin 32) : Nat :=
  16*(supplier.val%8)+8*(supplier.val/8)

theorem a_ldmatrix_matches_mma :
    ∀ (lane : Fin 32) (matrix : Fin 4) (half : Fin 2),
    let selection:=ldMatrixSelection .four false lane matrix half
    let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
    aRowOffset selection.addressLane+selection.column.val=
      16*(mma16816A lane element).row.val+(mma16816A lane element).column.val := by decide

theorem b_ldmatrix_matches_mma :
    ∀ (lane : Fin 32) (matrix : Fin 2) (half : Fin 2),
    let selection:=ldMatrixSelection .two false lane matrix half
    let element : Fin 4:=⟨2*matrix.val+half.val,by omega⟩
    bRowOffset selection.addressLane+selection.column.val=
      16*(mma16816B lane element).column.val+(mma16816B lane element).row.val := by decide

theorem a_copy_covers :
    ∀ (row column : Fin 16),
    let linear:=16*row.val+column.val
    let lane : Fin 32:=⟨linear/8,by omega⟩
    let half:=linear%8
    8*lane.val+half=linear := by decide

theorem b_copy_covers :
    ∀ (row : Fin 16) (column : Fin 8),
    let linear:=16*column.val+row.val
    let lane : Fin 32:=⟨linear/4,by omega⟩
    let half:=linear%4
    4*lane.val+half=linear := by decide

#print axioms a_ldmatrix_matches_mma
#print axioms b_ldmatrix_matches_mma
#print axioms a_copy_covers
#print axioms b_copy_covers

theorem parameter_byte_resolves (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨3,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<40 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
  have hm : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val :=
    Nat.mod_eq_of_lt (by omega)
  have hoff : (BitVec.ofNat 64 (slotOffset slot)).toNat=slotOffset slot := by fin_cases slot <;> decide
  simp [memory,parameterAccess,Footprint.byteAt,BitVec.add_def,hoff,BitVec.toNat_ofNat,hm,ho]

theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

theorem parameter_access_valid (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size=
      .ok (parameterAccess p slot encoded hsize) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .param
    (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size
    ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  · exact encoded.positive
  · rw [hsize];fin_cases slot <;> decide
  · change (BitVec.ofNat 64 (slotOffset slot)).toNat%encoded.size=0
    rw [hsize];fin_cases slot <;> decide
  · intro i
    have hm : ((slotOffset slot)+i.val)%18446744073709551616=(slotOffset slot)+i.val := by
      apply Nat.mod_eq_of_lt
      have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
      fin_cases slot <;> simp [slotOffset,slotSize] at * <;> omega
    have hi64 : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hm,hi64]
  · intro i
    change ((memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot encoded hsize i];rfl

theorem actual_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) (htype : (slotType slot).accepts value)
    (he : encodeMemoryValue (slotType slot) value=some encoded)
    (O : Oracle) (ho : O s.query=.scalar value) :
    s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=
      .ok (parameterResult p thread s slot value encoded hsize) := by
  have ha := parameter_access_valid p thread slot encoded hsize
  have hwide : encoded.size≤8 := by rw [hsize];fin_cases slot <;> decide
  have hpointer : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  simp only [MachineState.evalLoad]
  rw [hpointer]
  simp [parameterLoad,MachineState.readOracle,MachineState.requireType,
    he,hwide,ha,htype,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,parameterResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem parameter_encoding_size (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (ht : (slotType slot).accepts value) (he : encodeMemoryValue (slotType slot) value=some encoded) :
    encoded.size=slotSize slot := by
  fin_cases slot <;> cases value <;>
    simp_all [slotType,slotSize,ScalarType.accepts,encodeMemoryValue,encodeBitScalar,encodeInteger]
  all_goals rw [←he];simp_all [IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes]
  all_goals cases ht;rfl

theorem successful_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (slot : ParameterSlot) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=.ok next) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      O s.query=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      next=parameterResult p thread s slot value encoded hsize := by
  obtain ⟨raw,value,encoded,access,hraw,ho,ht,he,rest⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O (parameterLoad slot) h
  have hs := parameter_encoding_size slot value encoded ht he
  exact ⟨value,encoded,hs,ho,ht,he,
    Except.ok.inj (h.symm.trans (actual_parameter_load p thread s slot value encoded hs ht he O ho))⟩

theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem complete_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤6) :
    (runState p profile thread O count).pc=count ∧
    (runState p profile thread O count).status=.running ∧
    (runState p profile thread O count).query=count ∧
    (runState p profile thread O count).instruction=count+1 ∧
    ∀ slot : ParameterSlot,slot.val<count →
      ∃ next,
        (runState p profile thread O slot.val).evalLoad (geometry p) thread (memory p)
          O (parameterLoad slot)=.ok next ∧
        runState p profile thread O (slot.val+1)=next := by
  induction count with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro slot h;omega
  | succ count ih =>
    obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ := ih (by omega)
    let slot : ParameterSlot:=⟨count,by omega⟩
    have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O steps count hexit hrunning
    obtain ⟨next,heval,hnext⟩ :=
      MachineState.run_unconditional_load_success_of_exit program (geometry p) thread profile
        (memory p) O steps count (parameterLoad slot) hexit hbefore hrunning
        (by rw [hpc];exact source_parameter_fetch slot)
    change runState p profile thread O (count+1)=next at hnext
    obtain ⟨value,ho,hpcnext,hinext,hqnext,hsnext,hreg,hframe⟩ :=
      MachineState.evalLoad_state_frame (runState p profile thread O count) next
        (geometry p) thread (memory p) O (parameterLoad slot) heval
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [hnext,hpcnext,hpc]
    · rw [hnext,hsnext,hrunning]
    · rw [hnext,hqnext,hquery]
    · rw [hnext,hinext,hinstruction]
    · intro earlier hlt
      by_cases hearlier : earlier.val<count
      · exact hprefix earlier hearlier
      · have heq : earlier=slot := Fin.ext (by dsimp [slot];omega)
        subst earlier
        exact ⟨next,heval,hnext⟩

theorem complete_actual_parameter (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      O slot.val=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      runState p profile thread O (slot.val+1)=
        parameterResult p thread (runState p profile thread O slot.val) slot value encoded hsize := by
  obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ :=
    complete_parameter_prefix p profile thread O steps hexit 6 (by omega)
  obtain ⟨next,heval,hnext⟩ := hprefix slot slot.isLt
  obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
    successful_parameter_load p thread (runState p profile thread O slot.val) next slot O heval
  obtain ⟨_,_,hq,_⟩ :=
    complete_parameter_prefix p profile thread O steps hexit slot.val (by omega)
  exact ⟨value,encoded,hsize,by simpa only [hq] using ho,ht,he,hnext.trans hn⟩

theorem complete_parameter_read_in_graph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) (id : Nat),
      e.execution.oracle thread slot.val=.scalar value ∧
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
    (e.execution.steps thread) (complete thread) 6 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) (e.execution.oracle thread) (e.execution.steps thread) 6 (complete thread) hrunning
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

theorem complete_parameter_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ answers : ∀ slot,ParameterAnswer slot,
      (∀ slot,O slot.val=.scalar (answers slot).value) ∧
      ∀ count,count≤6 → runState p profile thread O count=parameterPrefix p thread answers count := by
  classical
  have existence : ∀ slot : ParameterSlot,
      ∃ answer : ParameterAnswer slot,
        O slot.val=.scalar answer.value ∧
        runState p profile thread O (slot.val+1)=
          parameterResult p thread (runState p profile thread O slot.val) slot
            answer.value answer.encoded answer.size := by
    intro slot
    obtain ⟨value,encoded,hsize,ho,ht,he,hn⟩ :=
      complete_actual_parameter p profile thread O steps hexit slot
    exact ⟨⟨value,encoded,hsize,ht,he⟩,ho,hn⟩
  let answers : ∀ slot,ParameterAnswer slot:=fun slot=>Classical.choose (existence slot)
  have selected (slot : ParameterSlot) := Classical.choose_spec (existence slot)
  refine ⟨answers,fun slot=>(selected slot).1,?_⟩
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    have hlt : count<6 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState p profile thread O (count+1)=
      parameterResult p thread (runState p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (count : Nat) (hc : count≤6) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=count ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<6 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,congrArg (·+1) hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (slot : ParameterSlot) :
    (parameterPrefix p thread answers 6).registers (slotDst slot)=some (answers slot).value := by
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

end AmpereTiledMatmul
