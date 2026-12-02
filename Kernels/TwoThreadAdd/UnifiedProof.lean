import Kernels.TwoThreadAdd.UnifiedKernel

namespace TwoThreadAdd.Unified
open PTX.Model

theorem source_decodes_to_same_program :
    PTX.Model.Source.decodeFlatEntryBody Kernels.TwoThreadAdd.Source.sourceFunction0 parameterSymbols=.ok program := rfl


theorem admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (kernel p profile initial) := by
  constructor
  · change geometry.structuralValidity
    unfold LaunchGeometry.structuralValidity
    decide
  · change checkFoundationProgram program=.ok ()
    decide
  · intro t space address first last ha
    simp [kernel,memory,AddressModel.matchingWindows] at ha




theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations Kernels.TwoThreadAdd.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : PTX.Model.Source.M (List PTX.Model.Source.AddressSymbol))=
      .ok parameterSymbols := rfl


theorem source_launch_declaration :
    Kernels.TwoThreadAdd.Source.sourceFunction0.header.dropWhile (· != ".reqntid")=
      [".reqntid","2",",","1",",","1"] := rfl


theorem inputByte_at (a : Tid → Word) (t : Tid) (i : Fin 4) (fallback : SymbolicByte) :
    inputByte a (4*t.val+i.val) fallback=integerBytes 4 (a t) i := by
  have ht:=t.isLt
  have hi:=i.isLt
  have hbound : 4*t.val+i.val<8 := by omega
  have hquot : (4*t.val+i.val)/4=t.val := by omega
  have hrem : (4*t.val+i.val)%4=i.val := by omega
  simp only [inputByte,dite_eq_left hbound]
  congr 1
  · congr 1
    exact Fin.ext hquot
  · exact Fin.ext hrem


theorem pre_initialFor (p : Params) (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8 ≤ 2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8 ≤ p.base last ∨ p.base last+8 ≤ p.base first) :
    Pre p (initialFor p a b other) a b := by
  refine ⟨noWrap,aligned,disjoint,?_,?_,?_⟩
  · intro buffer i
    have hi:=i.isLt
    cases buffer
    · have hbound : i.val<24 := by omega
      have hq : i.val/8=0 := by omega
      have hm : i.val%8=i.val := by omega
      simp [initialFor,parameterIndex,parameterPointer,Params.base,hbound,hq,hm]
    · have hbound : 8+i.val<24 := by omega
      have hq : (8+i.val)/8=1 := by omega
      have hm : (8+i.val)%8=i.val := by omega
      simp [initialFor,parameterIndex,parameterPointer,Params.base,hbound,hq,hm]
    · have hbound : 16+i.val<24 := by omega
      have hq : (16+i.val)/8=2 := by omega
      have hm : (16+i.val)%8=i.val := by omega
      simp [initialFor,parameterIndex,parameterPointer,Params.base,hbound,hq,hm]
  · intro t i
    simpa [initialFor] using inputByte_at a t i (other ⟨0,4*t.val+i.val⟩)
  · intro t i
    simpa [initialFor] using
      inputByte_at b t i (other ⟨1,4*t.val+i.val⟩)


theorem demo_pre (a b : Tid → Word) (other : InitialMemory) :
    Pre demoParams (initialFor demoParams a b other) a b := by
  apply pre_initialFor
  · intro buffer
    cases buffer <;> decide
  · intro buffer
    cases buffer <;> decide
  · intro first last hne
    cases first <;> cases last <;> simp_all [Params.base,demoParams]


theorem pre_satisfiable (a b : Tid → Word) :
    ∃ p initial,Pre p initial a b :=
  ⟨demoParams,initialFor demoParams a b (fun _ => .bits 0),demo_pre a b _⟩




theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]


theorem parameter_byte_resolves (p : Params) (slot : Fin 3) (value : BitVec 64) (i : Fin 8) :
    (memory p).layout ((parameterAccess slot value).footprint.byteAt i)=some ⟨3,8*slot.val+i.val⟩ := by
  have hs:=slot.isLt
  have hi:=i.isLt
  have hbound : 8*slot.val+i.val<24 := by omega
  have hm : (8*slot.val+i.val)%18446744073709551616=8*slot.val+i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,parameterAccess,Footprint.byteAt,parameterOffset_nat,BitVec.toNat_ofNat,hm,hbound]


theorem parameter_access_valid (p : Params) (t : Tid) (slot : Fin 3) (value : BitVec 64) :
    MachineState.makeMemoryAccess (memory p) (thread t) .param (parameterOffset slot)
      ⟨8,by decide,integerBytes 8 value⟩ 8=.ok (parameterAccess slot value) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) (thread t) .param
    (parameterOffset slot) _ 8 ⟨.kernelParam 0 0,parameterOffset slot⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      thread,geometry,coord,LaunchGeometry.threadId]
  · decide
  · rw [parameterOffset_nat]
    omega
  · rw [parameterOffset_nat]
    omega
  · intro i
    have hi : i.val<8 := i.isLt
    have hm : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,parameterAccess,Footprint.byteAt,
      thread,geometry,coord,parameterOffset,BitVec.add_def,hm,LaunchGeometry.threadId]
  · intro i
    change ((memory p).layout ((parameterAccess slot value).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot value i]
    rfl


theorem actual_parameter_load (p : Params) (s : MachineState) (t : Tid)
    (slot : Fin 3) (dst : Register) (value : BitVec 64) (O : Oracle)
    (ho : O s.query=.scalar (.bits 64 value)) :
    s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst)=
      .ok (parameterResult s t slot dst value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value)=some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := parameter_access_valid p t slot value
  dsimp [thread] at ha
  simp [MachineState.evalLoad,parameterLoad,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    ha,parameterResult,ho,MachineState.emitMemory,MachineState.write,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  all_goals simp [thread,MachineState.advance]




theorem unsigned64_shape (value : Scalar) (h : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate p => cases h
  | real format value => cases h
  | packedReal format lanes values => cases h
  | bits width bits =>
    change width=64 at h
    cases h
    exact ⟨bits,rfl⟩


theorem successful_parameter_load (p : Params) (s next : MachineState) (t : Tid)
    (slot : Fin 3) (dst : Register) (O : Oracle)
    (h : s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst)=.ok next) :
    ∃ value : BitVec 64,O s.query=.scalar (.bits 64 value) ∧
      next=parameterResult s t slot dst value := by
  obtain ⟨_,value,_,_,_,ho,htype,_⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O (parameterLoad slot dst) h
  have ht : (ScalarType.unsigned .w64).accepts value := htype
  obtain ⟨bits,rfl⟩ := unsigned64_shape value ht
  exact ⟨bits,ho,Except.ok.inj (h.symm.trans (actual_parameter_load p s t slot dst bits O ho))⟩


theorem run_parameter_a (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) :
    MachineState.run program geometry (coord t) profile (memory p) O 1=afterA t a := by
  change (state t).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 0 5)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (state t).evalLoad geometry (coord t) (memory p) O (parameterLoad 0 5) with
    | .ok next => next | .error fault => {(state t) with status := .fault fault})=_
  rw [actual_parameter_load p (state t) t 0 5 a O ha]
  rfl


theorem run_parameter_b (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b)) :
    MachineState.run program geometry (coord t) profile (memory p) O 2=afterB t a b := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 1)=_
  rw [run_parameter_a p profile t O a ha]
  change (afterA t a).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 1 6)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (afterA t a).evalLoad geometry (coord t) (memory p) O (parameterLoad 1 6) with
    | .ok next => next | .error fault => {(afterA t a) with status := .fault fault})=_
  rw [actual_parameter_load p (afterA t a) t 1 6 b O hb]
  rfl


theorem run_parameter_c (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 3=afterC t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 2)=_
  rw [run_parameter_b p profile t O a b ha hb]
  change (afterB t a b).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 2 7)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (afterB t a b).evalLoad geometry (coord t) (memory p) O (parameterLoad 2 7) with
    | .ok next => next | .error fault => {(afterB t a b) with status := .fault fault})=_
  rw [actual_parameter_load p (afterB t a b) t 2 7 c O hc]
  rfl


theorem complete_run_has_parameter_prefix (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps : Nat)
    (hexit : (MachineState.run program geometry (coord t) profile (memory p) O steps).status=.exited) :
    ∃ a b c : BitVec 64,O 0=.scalar (.bits 64 a) ∧ O 1=.scalar (.bits 64 b) ∧
      O 2=.scalar (.bits 64 c) ∧ 3 ≤ steps ∧
      MachineState.run program geometry (coord t) profile (memory p) O 3=afterC t a b c := by
  have hzero : 0<steps := by
    by_contra hn
    have hz : steps=0 := by omega
    subst steps
    cases hexit
  obtain ⟨next,he,_⟩ := MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 0 (parameterLoad 0 5) hexit hzero rfl rfl
  obtain ⟨a,ha,_⟩ := successful_parameter_load p (state t) next t 0 5 O he
  have hone : 1<steps := by
    by_contra hn
    have heq : steps=1 := by omega
    subst steps
    rw [run_parameter_a p profile t O a ha] at hexit
    cases hexit
  obtain ⟨next,he,_⟩ := MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 1 (parameterLoad 1 6) hexit hone
    (by rw [run_parameter_a p profile t O a ha];rfl)
    (by rw [run_parameter_a p profile t O a ha];rfl)
  rw [run_parameter_a p profile t O a ha] at he
  obtain ⟨b,hb,_⟩ := successful_parameter_load p (afterA t a) next t 1 6 O he
  have htwo : 2<steps := by
    by_contra hn
    have heq : steps=2 := by omega
    subst steps
    rw [run_parameter_b p profile t O a b ha hb] at hexit
    cases hexit
  obtain ⟨next,he,_⟩ := MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 2 (parameterLoad 2 7) hexit htwo
    (by rw [run_parameter_b p profile t O a b ha hb];rfl)
    (by rw [run_parameter_b p profile t O a b ha hb];rfl)
  rw [run_parameter_b p profile t O a b ha hb] at he
  obtain ⟨c,hc,_⟩ := successful_parameter_load p (afterB t a b) next t 2 7 O he
  exact ⟨a,b,c,ha,hb,hc,by omega,run_parameter_c p profile t O a b c ha hb hc⟩




theorem parameter_event_in_prefix (t : Tid) (a b c : BitVec 64) (slot : Fin 3) :
    parameterEvent t slot (prefixPointer a b c slot) ∈ (afterC t a b c).events := by
  rcases slot with ⟨n,hn⟩
  have hcases : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals simp [afterC,afterB,afterA,state,parameterResult,MachineState.initial,
    MachineState.emitMemory,MachineState.advance,MachineState.write,parameterEvent,prefixPointer,thread]


theorem prefix_oracle_answer (O : Oracle) (a b c : BitVec 64)
    (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b)) (hc : O 2=.scalar (.bits 64 c))
    (slot : Fin 3) : O slot.val=.scalar (.bits 64 (prefixPointer a b c slot)) := by
  rcases slot with ⟨n,hn⟩
  have hcases : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc


theorem complete_parameter_read_in_graph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop) (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat) (t : Tid) (slot : Fin 3) :
    ∃ (value : BitVec 64) (id : Nat),
      e.execution.oracle (coord t) slot.val=.scalar (.bits 64 value) ∧
      (e.toGraph rf co sc).event? id=some (parameterEvent t slot value) ∧
      ∀ i : Fin 8,(e.toGraph rf co sc).toByteGraph.reads id ⟨3,8*slot.val+i.val⟩ (integerBytes 8 value i) := by
  obtain ⟨a,b,c,ha,hb,hc,hsteps,hprefix⟩ :=
    complete_run_has_parameter_prefix p profile t (e.execution.oracle (coord t)) (e.execution.steps (coord t))
      (complete (coord t))
  let value := prefixPointer a b c slot
  have hpref : parameterEvent t slot value ∈
      (MachineState.run program geometry (coord t) profile (memory p) (e.execution.oracle (coord t)) 3).events := by
    rw [hprefix]
    exact parameter_event_in_prefix t a b c slot
  have hthread := MachineState.run_event_mem_of_le program geometry (coord t) profile (memory p)
    (e.execution.oracle (coord t)) (admitted p profile initial).instructions 3 (e.execution.steps (coord t))
    hsteps (parameterEvent t slot value) hpref
  have hraw : parameterEvent t slot value ∈ e.execution.events :=
    (e.execution.event_mem _).mpr ⟨coord t,hthread⟩
  have hglobal : parameterEvent t slot value ∈ e.events := by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hraw))
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hglobal
  refine ⟨value,id,prefix_oracle_answer _ a b c ha hb hc slot,hid,?_⟩
  intro i
  refine ⟨⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩,?_,
    parameterAccess slot value,rfl,(parameterAccess slot value).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (parameterAccess slot value) i,parameter_byte_resolves p slot value i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl




theorem actual_tid (t : Tid) (a b c : BitVec 64) (profile : MachineProfile) (O : Oracle) :
    (afterC t a b c).evalScalar geometry (coord t) profile O
      (.move (.unsigned .w32) 0 (.special .tidX))=.ok (afterTid t a b c) := by
  rfl


theorem actual_offset (t : Tid) (a b c : BitVec 64) (profile : MachineProfile) (O : Oracle) :
    (afterTid t a b c).evalScalar geometry (coord t) profile O
      (.product .wide false .w32 8 (.register 0) (.immediate (.bits 32 4)))=.ok (afterOffset t a b c) := by
  rcases t with ⟨n,hn⟩
  have hc : n=0 ∨ n=1 := by omega
  rcases hc with rfl | rfl <;> rfl


theorem actual_address_a (t : Tid) (a b c : BitVec 64) (profile : MachineProfile) (O : Oracle) :
    (afterOffset t a b c).evalScalar geometry (coord t) profile O
      (.integerBinary .add false .w64 9 (.register 5) (.register 8))=.ok (afterAddressA t a b c) := by rfl


theorem actual_address_b (t : Tid) (a b c : BitVec 64) (profile : MachineProfile) (O : Oracle) :
    (afterAddressA t a b c).evalScalar geometry (coord t) profile O
      (.integerBinary .add false .w64 10 (.register 6) (.register 8))=.ok (afterAddressB t a b c) := by rfl


theorem actual_address_c (t : Tid) (a b c : BitVec 64) (profile : MachineProfile) (O : Oracle) :
    (afterAddressB t a b c).evalScalar geometry (coord t) profile O
      (.integerBinary .add false .w64 11 (.register 7) (.register 8))=.ok (afterAddressC t a b c) := by rfl



theorem run_tid (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 4=afterTid t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 3)=_
  rw [run_parameter_c p profile t O a b c ha hb hc]
  change (afterC t a b c).step geometry (coord t) profile (memory p) O
    ⟨none,.scalar (.move (.unsigned .w32) 0 (.special .tidX))⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_tid]
  rfl


theorem run_offset (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 5=afterOffset t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 4)=_
  rw [run_tid p profile t O a b c ha hb hc]
  change (afterTid t a b c).step geometry (coord t) profile (memory p) O
    ⟨none,.scalar (.product .wide false .w32 8 (.register 0) (.immediate (.bits 32 4)))⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_offset]
  rfl


theorem run_address_a (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 6=afterAddressA t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 5)=_
  rw [run_offset p profile t O a b c ha hb hc]
  change (afterOffset t a b c).step geometry (coord t) profile (memory p) O
    ⟨none,.scalar (.integerBinary .add false .w64 9 (.register 5) (.register 8))⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_address_a]
  rfl


theorem run_address_b (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 7=afterAddressB t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 6)=_
  rw [run_address_a p profile t O a b c ha hb hc]
  change (afterAddressA t a b c).step geometry (coord t) profile (memory p) O
    ⟨none,.scalar (.integerBinary .add false .w64 10 (.register 6) (.register 8))⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_address_b]
  rfl


theorem run_address_c (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 8=afterAddressC t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 7)=_
  rw [run_address_b p profile t O a b c ha hb hc]
  change (afterAddressB t a b c).step geometry (coord t) profile (memory p) O
    ⟨none,.scalar (.integerBinary .add false .w64 11 (.register 7) (.register 8))⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_address_c]
  rfl


#print axioms source_decodes_to_same_program
#print axioms pre_satisfiable
#print axioms complete_parameter_read_in_graph
#print axioms run_address_c


theorem unsigned32_shape (value : Scalar) (h : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : BitVec 32,value=.bits 32 bits := by
  cases value with
  | predicate p => cases h
  | real format value => cases h
  | packedReal format lanes values => cases h
  | bits width bits =>
    change width=32 at h
    cases h
    exact ⟨bits,rfl⟩


theorem actual_data_load (p : Params) (s : MachineState) (t : Tid) (O : Oracle)
    (dst ptr : Register) (raw : BitVec 64) (value : Word) (access : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry (coord t) (dataLoad dst ptr).address=.ok raw)
    (ho : O s.query=.scalar (.bits 32 value))
    (haccess : MachineState.makeMemoryAccess (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 value⟩ 4=.ok access) :
    s.evalLoad geometry (coord t) (memory p) O (dataLoad dst ptr)=.ok (loadResult s t dst value access) := by
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 value)=some ⟨4,by decide,integerBytes 4 value⟩ := rfl
  have ha:=haccess
  dsimp [thread] at ha
  dsimp [dataLoad] at hraw
  simp only [MachineState.evalLoad,dataLoad]
  simp [hraw,IntegerWidth.bits,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,ho,
    he,ha,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    loadResult,MachineState.emitMemory,MachineState.advance,MachineState.write,thread,
    Except.mapError,pure,bind,Except.bind,Except.pure]


theorem successful_data_load (p : Params) (s next : MachineState) (t : Tid) (O : Oracle)
    (dst ptr : Register)
    (h : s.evalLoad geometry (coord t) (memory p) O (dataLoad dst ptr)=.ok next) :
    ∃ (raw : BitVec 64) (value : Word) (access : MemoryAccess SymbolicByte),
      O s.query=.scalar (.bits 32 value) ∧
      s.memoryPointer geometry (coord t) (dataLoad dst ptr).address=.ok raw ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw
        ⟨4,by decide,integerBytes 4 value⟩ 4=.ok access ∧
      next=loadResult s t dst value access := by
  obtain ⟨raw,value,encoded,access,hraw,ho,htype,hencode,_,_,haccess,_,_,hn⟩ :=
    MachineState.evalLoad_data_provenance s next geometry (coord t) (memory p) O (dataLoad dst ptr) h
  have ht : (ScalarType.unsigned .w32).accepts value := htype
  obtain ⟨bits,rfl⟩ := unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at hencode
  cases hencode
  exact ⟨raw,bits,access,ho,hraw,haccess,hn⟩


theorem input_a_pointer (t : Tid) (a b c : BitVec 64) :
    (afterAddressC t a b c).memoryPointer geometry (coord t) (dataLoad 1 9).address=.ok (a+offset t) := by
  change Except.ok ((a+offset t).setWidth 64+0)=_
  simp


theorem input_b_pointer (t : Tid) (a b c : BitVec 64) (left : Word) (readA : MemoryAccess SymbolicByte) :
    (afterInputA t a b c left readA).memoryPointer geometry (coord t) (dataLoad 2 10).address=.ok (b+offset t) := by
  change Except.ok ((b+offset t).setWidth 64+0)=_
  simp


theorem actual_sum (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB : MemoryAccess SymbolicByte) (profile : MachineProfile) (O : Oracle) :
    (afterInputB t a b c left right readA readB).evalScalar geometry (coord t) profile O
      (.integerBinary .add false .w32 3 (.register 1) (.register 2))=
      .ok (afterSum t a b c left right readA readB) := rfl


theorem actual_output (p : Params) (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB writeC : MemoryAccess SymbolicByte)
    (hc : MachineState.makeMemoryAccess (memory p) (thread t) .global (c+offset t)
      ⟨4,by decide,integerBytes 4 (left+right)⟩ 4=.ok writeC) :
    (afterSum t a b c left right readA readB).evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 11,0⟩⟩=
      .ok (afterOutput t a b c left right readA readB writeC) := by
  let s:=afterSum t a b c left right readA readB
  have hraw : s.memoryPointer geometry (coord t) ⟨.register 11,0⟩=.ok (c+offset t) := by
    change Except.ok ((c+offset t).setWidth 64+0)=_
    simp
  have hv : s.operand geometry (coord t) (.register 3)=.ok (.bits 32 (left+right)) := rfl
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 (left+right))=
      some ⟨4,by decide,integerBytes 4 (left+right)⟩ := rfl
  have ha:=hc
  dsimp [thread] at ha
  obtain ⟨address,hr,hs,_⟩ := MachineState.makeMemoryAccess_sound (memory p) (thread t) .global
    (c+offset t) ⟨4,by decide,integerBytes 4 (left+right)⟩ 4 writeC hc
  have hspace : writeC.footprint.space=.global 0 := by
    have hm := congrArg (Option.map ByteAddress.space) hr
    change some (MemorySpace.global 0)=some address.space at hm
    exact hs.trans (Option.some.inj hm).symm
  change s.evalStore geometry (coord t) (memory p) _=_
  simp only [MachineState.evalStore]
  rw [hraw]
  simp only [bind,Except.bind]
  rw [hv]
  simp [MachineState.requireType,ScalarType.accepts,IntegerWidth.bits,he,ha,
    ordinaryStoreWritable,hspace,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    afterOutput,storeResult,thread,MachineState.emitMemory,MachineState.advance,
    pure,bind,Except.bind,Except.pure]
  all_goals simp [s]


theorem successful_output (p : Params) (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB : MemoryAccess SymbolicByte) (next : MachineState)
    (h : (afterSum t a b c left right readA readB).evalStore geometry (coord t) (memory p)
      ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 11,0⟩⟩=.ok next) :
    ∃ writeC : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) (thread t) .global (c+offset t)
        ⟨4,by decide,integerBytes 4 (left+right)⟩ 4=.ok writeC ∧
      next=afterOutput t a b c left right readA readB writeC := by
  obtain ⟨raw,value,encoded,access,hraw,hvalue,htype,hencode,_,_,_,_,haccess,_,_,_,hn⟩ :=
    MachineState.evalStore_data_provenance _ next geometry (coord t) (memory p) _ h
  have hv : (afterSum t a b c left right readA readB).operand geometry (coord t) (.register 3)=
      .ok (.bits 32 (left+right)) := rfl
  have heq:=Except.ok.inj (hvalue.symm.trans hv)
  subst value
  have hr : (afterSum t a b c left right readA readB).memoryPointer geometry (coord t)
      ⟨.register 11,0⟩=.ok (c+offset t) := by
    change Except.ok ((c+offset t).setWidth 64+0)=_
    simp
  have hreq:=Except.ok.inj (hraw.symm.trans hr)
  subst raw
  change some (⟨4,by decide,integerBytes 4 (left+right)⟩ : EncodedScalar)=some encoded at hencode
  cases hencode
  exact ⟨access,haccess,hn⟩


theorem actual_exit (t : Tid) (d : ThreadData) (profile : MachineProfile) (O : Oracle) :
    (afterOutput t d.a d.b d.c d.left d.right d.readA d.readB d.writeC).evalScalar
      geometry (coord t) profile O .exit=.ok (d.final t) := rfl


theorem complete_run_normal_form (p : Params) (profile : MachineProfile) (t : Tid)
    (O : Oracle) (steps : Nat)
    (hexit : (MachineState.run program geometry (coord t) profile (memory p) O steps).status=.exited) :
    ∃ d : ThreadData,d.valid p t ∧ d.answers O ∧ 13≤steps ∧
      MachineState.run program geometry (coord t) profile (memory p) O 13=d.final t ∧
      MachineState.run program geometry (coord t) profile (memory p) O steps=d.final t := by
  obtain ⟨a,b,c,ha,hb,hc,_,_⟩:=complete_run_has_parameter_prefix p profile t O steps hexit
  have h8:=run_address_c p profile t O a b c ha hb hc
  have b8:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 8 hexit
    (by rw [h8];rfl)
  obtain ⟨next,he,hr9⟩:=MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 8 (dataLoad 1 9) hexit b8
    (by rw [h8];rfl) (by rw [h8];rfl)
  rw [h8] at he
  obtain ⟨raw,left,readA,hl,hraw,haccessA,hn⟩:=successful_data_load p _ next t O 1 9 he
  have hrawEq:=Except.ok.inj (hraw.symm.trans (input_a_pointer t a b c))
  subst raw
  have h9 : MachineState.run program geometry (coord t) profile (memory p) O 9=
      afterInputA t a b c left readA := hr9.trans hn
  have b9:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 9 hexit
    (by rw [h9];rfl)
  obtain ⟨next,he,hr10⟩:=MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 9 (dataLoad 2 10) hexit b9
    (by rw [h9];rfl) (by rw [h9];rfl)
  rw [h9] at he
  obtain ⟨raw,right,readB,hr,hraw,haccessB,hn⟩:=successful_data_load p _ next t O 2 10 he
  have hrawEq:=Except.ok.inj (hraw.symm.trans (input_b_pointer t a b c left readA))
  subst raw
  have h10 : MachineState.run program geometry (coord t) profile (memory p) O 10=
      afterInputB t a b c left right readA readB := hr10.trans hn
  have h11:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 10 _ _
    (.scalar (.integerBinary .add false .w32 3 (.register 1) (.register 2)))
    h10 rfl rfl (actual_sum t a b c left right readA readB profile O)
  have b11:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 11 hexit
    (by rw [h11];rfl)
  obtain ⟨next,he,hr12⟩:=MachineState.run_unconditional_opcode_success_of_exit program geometry (coord t)
    profile (memory p) O steps 11
    (.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 11,0⟩⟩)
    hexit b11 (by rw [h11];rfl) (by rw [h11];rfl)
  rw [h11] at he
  obtain ⟨writeC,haccessC,hn⟩:=successful_output p t a b c left right readA readB next he
  have h12 : MachineState.run program geometry (coord t) profile (memory p) O 12=
      afterOutput t a b c left right readA readB writeC := hr12.trans hn
  have b12:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 12 hexit
    (by rw [h12];rfl)
  let d : ThreadData:=⟨a,b,c,left,right,readA,readB,writeC⟩
  have h13 : MachineState.run program geometry (coord t) profile (memory p) O 13=d.final t :=
    MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 12 _ _
      (.scalar .exit) h12 rfl rfl (actual_exit t d profile O)
  refine ⟨d,⟨haccessA,haccessB,haccessC⟩,⟨ha,hb,hc,hl,hr⟩,by omega,h13,?_⟩
  have hx : (MachineState.run program geometry (coord t) profile (memory p) O 13).status=.exited := by
    rw [h13];rfl
  have hf:=MachineState.run_after_exit program geometry (coord t) profile (memory p) O 13 (steps-13) hx
  have hsum : 13+(steps-13)=steps := by omega
  rw [hsum] at hf
  exact hf.trans h13


theorem final_events (d : ThreadData) (t : Tid) : (d.final t).events=d.events t := rfl


theorem coord_normal_form (t : ThreadCoord geometry) : t=coord t.localThread.x := by
  change ThreadCoord ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩ at t
  rcases t with ⟨⟨bx,byy,bz⟩,⟨tx,ty,tz⟩⟩
  have hbx : bx=0 := Subsingleton.elim _ _
  have hby : byy=0 := Subsingleton.elim _ _
  have hbz : bz=0 := Subsingleton.elim _ _
  have hty : ty=0 := Subsingleton.elim _ _
  have htz : tz=0 := Subsingleton.elim _ _
  subst bx;subst byy;subst bz;subst ty;subst tz
  rfl


theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3) (value : BitVec 64),
      op=dataOperation t .load (some (parameterAccess slot value)) none) ∨
    (∃ (t : Tid) (d : ThreadData),d.valid p t ∧
      ((op=dataOperation t .load (some d.readA) none ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 9 .load (some d.readA) none)) ∨
       (op=dataOperation t .load (some d.readB) none ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 10 .load (some d.readB) none)) ∨
       (op=dataOperation t .store none (some d.writeC) ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC))))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.memory?,he] at h
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event
      cases hm
    · obtain ⟨tc,htc⟩:=(e.execution.event_mem event).mp hraw
      change ThreadCoord geometry at tc
      rw [coord_normal_form tc] at htc
      obtain ⟨d,hd,_,_,_,hfinal⟩:=complete_run_normal_form p profile tc.localThread.x
        (e.execution.oracle (coord tc.localThread.x)) (e.execution.steps (coord tc.localThread.x))
        (complete (coord tc.localThread.x))
      change event ∈ (MachineState.run program geometry (coord tc.localThread.x) profile (memory p)
        (e.execution.oracle (coord tc.localThread.x)) (e.execution.steps (coord tc.localThread.x))).events at htc
      rw [hfinal] at htc
      change event ∈ d.events (show Tid from tc.localThread.x) at htc
      simp only [ThreadData.events,List.mem_cons,List.not_mem_nil,or_false] at htc
      rcases htc with hstart | ha | hb | hc | hA | hB | hC | hexit
      · subst event;cases hm
      · subst event;exact Or.inl ⟨tc.localThread.x,0,d.a,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inl ⟨tc.localThread.x,1,d.b,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inl ⟨tc.localThread.x,2,d.c,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inr (Or.inl ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inr (Or.inr ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,heq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)


theorem actual_global4_shape (p : Params) (t : Tid) (raw : BitVec 64) (value : Word)
    (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 value⟩ 4=.ok access) : AlignedGlobal4 access := by
  obtain ⟨address,hr,hs,hbase,hsize,_,_,_,halign,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 value⟩ 4 access h
  have hm:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global 0)=some address.space at hm
  exact ⟨hs.trans (Option.some.inj hm).symm,hsize,by simpa [hbase] using halign⟩


theorem complete_write_provenance (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧
      (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC)) ∧
      d.writeC.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hop,access,haccess,hphysical⟩:=h
  have hc:=complete_event_memory_cases p profile initial e complete rf co sc id op hop
  rcases hc with ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases haccess
  · rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,hevent⟩
    · cases haccess
    · cases haccess
    · have heq:=Option.some.inj haccess
      subst access
      exact ⟨t,d,hd,hevent,hphysical⟩
  · cases haccess


theorem global_byte_not_parameter (p : Params) (address : ByteAddress) (byte : PhysicalByte)
    (hspace : address.space=.global 0) (h : (memory p).layout address=some byte) :
    byte.allocation≠3 := by
  simp only [memory,hspace] at h
  split at h
  · cases h;simp
  · split at h
    · cases h;simp
    · split at h
      · cases h;simp
      · cases h


theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨t,d,hd,_,address,hvalue,hlayout⟩:=complete_write_provenance p profile initial e complete rf co sc
    id ⟨3,offset⟩ value hw
  have hshape:=actual_global4_shape p t (d.c+TwoThreadAdd.Unified.offset t) (d.left+d.right) d.writeC hd.2.2
  have hc : d.writeC.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  exact global_byte_not_parameter p address ⟨3,offset⟩ (hc.1.trans hshape.1) hlayout rfl


theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial e complete rf co sc offset w v hw


theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))


theorem complete_exit_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩ := by
  obtain ⟨d,_,_,_,_,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  have ht : (⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩ : Event SymbolicByte) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  exact List.mem_iff_getElem?.mp he


theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary geometry.launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,kernel]
  exact List.mem_iff_getElem?.mp hmem


theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨t,d,hd,hewrite,address,hvalue,hlayout⟩:=
    complete_write_provenance p profile initial e complete rf co sc write site.physical written hw
  have hc : d.writeC.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hm : g.memory? write=some (dataOperation t .store none (some d.writeC)) := by
    simp [g,ExecutionGraph.memory?,hewrite,dataEvent,Event.memory?]
  have hr : g.memory? read=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
       some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event p profile initial e complete rf co sc t
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial e rf co sc
  have hwaddress : g.accessesAddress write address site.physical :=
    ⟨hlayout,_,d.writeC,hm,Or.inr rfl,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨thread t,12,0,0⟩,⟨thread t,13,0,0⟩,?_,?_,rfl,by change 12<13 ∨ 12=13 ∧ 0<0;decide⟩
    · simp [g,ExecutionGraph.programPoint,hewrite,dataEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,ExecutionGraph.programPoint,hexit,Event.programPoint,EventOrigin.programPoint]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨thread t,13,0,0⟩,geometry.launch,hexit,hfinish,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch geometry (coord t)⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨_,hm,rfl⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)


theorem parameter_access_allocation (p : Params) (slot : Fin 3) (value : BitVec 64)
    (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (parameterAccess slot value).atPhysical (memory p).layout byte readValue) : byte.allocation=3 := by
  obtain ⟨address,hvalue,hlayout⟩:=h
  have hc : (parameterAccess slot value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hs : address.space=.kernelParam 0 0 := hc.1
  simp only [memory,hs] at hlayout
  split at hlayout
  · cases hlayout;rfl
  · cases hlayout


section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include complete


theorem parameter_operation_no_race (id : Nat) (t : Tid) (slot : Fin 3) (value : BitVec 64)
    (hm : (g).memory? id=some (dataOperation t .load (some (parameterAccess slot value)) none)) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=parameter_access_allocation p slot value byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=3 at hb
    subst allocation
    exact complete_parameter_unwritten p profile initial e complete rf co sc offset write written hw


theorem observer_operation_no_race (id : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  have hm : (g).memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
       some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=observer_access_physical_unique (memory p).layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial e complete rf co sc barriers mbarriers
      id write site hs he written hw


theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨t,slot,value,rfl⟩ | ⟨t,d,hd,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id t slot value hm)
  · right
    have hA:=actual_global4_shape p t (d.a+offset t) d.left d.readA hd.1
    have hB:=actual_global4_shape p t (d.b+offset t) d.right d.readB hd.2.1
    have hC:=actual_global4_shape p t (d.c+offset t) (d.left+d.right) d.writeC hd.2.2
    rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    all_goals constructor
    all_goals try { simp [dataOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed] }
    all_goals intro access ha
    all_goals simp only [dataOperation] at ha
    all_goals rcases ha with ha | ha
    all_goals cases ha
    all_goals first
      | exact ⟨hA.2.1,hA.2.2⟩
      | exact ⟨hB.2.1,hB.2.2⟩
      | exact ⟨hC.2.1,hC.2.2⟩
  · exact Or.inl (observer_operation_no_race p profile initial e complete rf co sc barriers mbarriers id site hs he)


theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,a,b,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1


end MemoryRegime


theorem pre_parameter_slot (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (slot : Fin 3) (i : Fin 8) :
    initial ⟨3,8*slot.val+i.val⟩=integerBytes 8 (parameterPointer p slot.val) i := by
  fin_cases slot
  · simpa [parameterPointer,Params.base,parameterIndex] using pre.parameterBytes .a i
  · simpa [parameterPointer,Params.base,parameterIndex] using pre.parameterBytes .b i
  · simpa [parameterPointer,Params.base,parameterIndex] using pre.parameterBytes .c i


theorem consistent_parameter_oracle (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (slot : Fin 3) :
    e.execution.oracle (coord t) slot.val=.scalar (.bits 64 (parameterPointer p slot.val)) := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨value,id,ho,_,hreads⟩:=complete_parameter_read_in_graph p profile initial e complete w.rf w.co w.sc t slot
  have hvalue : value=parameterPointer p slot.val := by
    apply integerBytes_injective 8
    intro i
    have huntainted:=complete_parameter_untainted p profile initial e complete w.rf w.co w.sc (w.cause e)
      (8*slot.val+i.val) id
    have hv:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨3,8*slot.val+i.val⟩ (integerBytes 8 value i) (hreads i) huntainted
      (fun write written=>complete_parameter_unwritten p profile initial e complete w.rf w.co w.sc
        (8*slot.val+i.val) write written)
    exact hv.trans (pre_parameter_slot p initial a b pre slot i)
  simpa [hvalue] using ho


#print axioms complete_run_normal_form
#print axioms complete_parameter_untainted
#print axioms complete_no_mixed_size_race
#print axioms consistent_parameter_oracle


theorem buffer_byte_address (p : Params) (buffer : Buffer) (t : Tid) (value : Word)
    (bound : p.base buffer+8≤2^64) (i : Fin 4) :
    (bufferAccess p buffer t value bound).footprint.byteAt i=
      ⟨.global 0,BitVec.ofNat 64 (p.base buffer+4*t.val+i.val)⟩ := by
  simp only [bufferAccess,Footprint.byteAt,bufferAddress_nat p buffer t bound]


theorem pre_buffer_layout (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (buffer : Buffer) (delta : Nat) (hdelta : delta<8) :
    (memory p).layout ⟨.global 0,BitVec.ofNat 64 (p.base buffer+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : (p.base buffer+delta)%18446744073709551616=p.base buffer+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : p.base buffer≤p.base buffer+delta ∧ p.base buffer+delta<p.base buffer+8 := by omega
  have hother : ∀ other,other≠buffer →
      ¬(p.base other≤p.base buffer+delta ∧ p.base buffer+delta<p.base other+8) := by
    intro other hne hbad
    have hd:=pre.disjoint other buffer hne
    rcases hd with hd | hd <;> omega
  cases buffer with
  | a =>
    simp only [Params.base] at hmod hmem
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | b =>
    have hnot:=hother .a (by decide)
    simp only [Params.base] at hmod hmem hnot
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem,hnot]
  | c =>
    have hnota:=hother .a (by decide)
    have hnotb:=hother .b (by decide)
    simp only [Params.base] at hmod hmem hnota hnotb
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem,hnota,hnotb]


theorem buffer_byte_resolves (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (buffer : Buffer) (t : Tid) (value : Word) (i : Fin 4) :
    (memory p).layout ((bufferAccess p buffer t value (pre.noWrap buffer)).footprint.byteAt i)=
      some ⟨allocation buffer,4*t.val+i.val⟩ := by
  rw [buffer_byte_address]
  simpa [Nat.add_assoc] using pre_buffer_layout p initial a b pre buffer (4*t.val+i.val) (by have ht:=t.isLt;have hi:=i.isLt;omega)


theorem bufferAddress_eq_add (p : Params) (buffer : Buffer) (t : Tid) :
    bufferAddress p buffer t=BitVec.ofNat 64 (p.base buffer)+offset t :=
  BitVec.ofNat_add (p.base buffer) (4*t.val)


theorem buffer_access_valid (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (buffer : Buffer) (t : Tid) (value : Word) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global
      (BitVec.ofNat 64 (p.base buffer)+offset t) ⟨4,by decide,integerBytes 4 value⟩ 4=
      .ok (bufferAccess p buffer t value (pre.noWrap buffer)) := by
  rw [←bufferAddress_eq_add]
  apply MachineState.makeMemoryAccess_of_valid (memory p) (thread t) .global
    (bufferAddress p buffer t) _ 4 ⟨.global 0,bufferAddress p buffer t⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      thread,geometry,coord,LaunchGeometry.threadId]
  · decide
  · rw [bufferAddress_nat p buffer t (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer]
  · rw [bufferAddress_nat p buffer t (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer]
  · intro i
    have hi : i.val<4 := i.isLt
    have ht:=t.isLt
    have hp:=pre.noWrap buffer
    have hmod : (p.base buffer+4*t.val+i.val)%18446744073709551616=p.base buffer+4*t.val+i.val :=
      Nat.mod_eq_of_lt (by omega)
    have himod : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,Footprint.byteAt,bufferAddress_nat p buffer t (pre.noWrap buffer),
      thread,geometry,coord,LaunchGeometry.threadId,BitVec.add_def,hmod,himod]
  · intro i
    change ((memory p).layout ((bufferAccess p buffer t value (pre.noWrap buffer)).footprint.byteAt i)).isSome=true
    rw [buffer_byte_resolves p initial a b pre buffer t value i]
    rfl


theorem consistent_thread_pointers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData)
    (answers : d.answers (e.execution.oracle (coord t))) :
    d.a=BitVec.ofNat 64 p.a ∧ d.b=BitVec.ofNat 64 p.b ∧ d.c=BitVec.ofNat 64 p.c := by
  have ha:=consistent_parameter_oracle p profile initial a b pre e consistent complete t 0
  have hb:=consistent_parameter_oracle p profile initial a b pre e consistent complete t 1
  have hc:=consistent_parameter_oracle p profile initial a b pre e consistent complete t 2
  refine ⟨?_,?_,?_⟩
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.1.symm.trans ha
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.2.1.symm.trans hb
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.2.2.1.symm.trans hc


theorem consistent_thread_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.answers (e.execution.oracle (coord t))) :
    d.readA=bufferAccess p .a t d.left (pre.noWrap .a) ∧
    d.readB=bufferAccess p .b t d.right (pre.noWrap .b) ∧
    d.writeC=bufferAccess p .c t (d.left+d.right) (pre.noWrap .c) := by
  obtain ⟨ha,hb,hc⟩:=consistent_thread_pointers p profile initial a b pre e consistent complete t d answers
  obtain ⟨hA,hB,hC⟩:=valid
  rw [ha] at hA
  rw [hb] at hB
  rw [hc] at hC
  exact ⟨Except.ok.inj (hA.symm.trans (buffer_access_valid p initial a b pre .a t d.left)),
    Except.ok.inj (hB.symm.trans (buffer_access_valid p initial a b pre .b t d.right)),
    Except.ok.inj (hC.symm.trans (buffer_access_valid p initial a b pre .c t (d.left+d.right)))⟩


theorem complete_execution_event_normal_form (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) :
    ∃ d : Tid → ThreadData,
      (∀ t,(d t).valid p t ∧ (d t).answers (e.execution.oracle (coord t)) ∧
        e.execution.finalState (coord t)=(d t).final t) ∧
      e.execution.events=(d 0).events 0++(d 1).events 1 := by
  classical
  have h:=fun t : Tid=>complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  choose d hvalid hanswers hbound hr13 hrfinal using h
  refine ⟨d,fun t=>⟨hvalid t,hanswers t,hrfinal t⟩,?_⟩
  change (MachineState.run program geometry (coord 0) profile (memory p)
      (e.execution.oracle (coord 0)) (e.execution.steps (coord 0))).events++
    ((MachineState.run program geometry (coord 1) profile (memory p)
      (e.execution.oracle (coord 1)) (e.execution.steps (coord 1))).events++[])=_
  rw [List.append_nil,hrfinal 0,hrfinal 1]
  rfl


theorem thread_store_only (d : ThreadData) (t : Tid) (event : Event SymbolicByte)
    (op : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hmem : event ∈ d.events t) (hm : event.memory?=some op) (hw : op.write=some access) :
    event=dataEvent t 12 .store none (some d.writeC) ∧ access=d.writeC := by
  simp only [ThreadData.events,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  all_goals subst event
  all_goals simp only [parameterEvent,dataEvent,Event.memory?] at hm
  all_goals cases hm
  all_goals cases hw
  exact ⟨rfl,rfl⟩


theorem complete_actual_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.answers (e.execution.oracle (coord t)) ∧
      (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC)) ∧
      d.writeC.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hop,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hop
  cases he : (e.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.memory?,he] at hop
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using hop
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨d,hd,hevents⟩:=complete_execution_event_normal_form p profile initial e complete
      rw [hevents,List.mem_append] at hraw
      rcases hraw with h0 | h1
      · obtain ⟨rfl,rfl⟩:=thread_store_only (d 0) 0 event op access h0 hm hw
        exact ⟨0,d 0,(hd 0).1,(hd 0).2.1,rfl,hphysical⟩
      · obtain ⟨rfl,rfl⟩:=thread_store_only (d 1) 1 event op access h1 hm hw
        exact ⟨1,d 1,(hd 1).1,(hd 1).2.1,rfl,hphysical⟩
    · subst event;cases hm
    · obtain ⟨site,_,rfl⟩:=List.mem_map.mp hobs
      cases hm
      cases hw


theorem buffer_physical_index (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (buffer : Buffer) (t : Tid) (word : Word)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer t word (pre.noWrap buffer)).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 4,byte=⟨allocation buffer,4*t.val+i.val⟩ ∧ value=integerBytes 4 word i := by
  obtain ⟨i,hlayout,hvalue⟩:=MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mp h
  rw [buffer_byte_resolves p initial a b pre buffer t word i] at hlayout
  exact ⟨i,(Option.some.inj hlayout).symm,hvalue.symm⟩


theorem consistent_write_output_only (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨t,d,hd,ha,_,hphysical⟩:=complete_actual_write p profile initial e complete rf co sc id byte value h
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre e consistent complete t d hd ha
  rw [hc] at hphysical
  obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre .c t (d.left+d.right) byte value hphysical
  exact congrArg PhysicalByte.allocation heq


theorem consistent_untouched_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (id : Nat) (byte : PhysicalByte) (halloc : byte.allocation≠2) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id byte := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  all_goals exact halloc (consistent_write_output_only p profile initial a b pre e consistent complete rf co sc w byte v hw)


theorem consistent_initial_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (halloc : byte.allocation≠2)
    (hr : (w.graph e).toByteGraph.reads id byte value) : value=initial byte := by
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id byte value hr
    (consistent_untouched_untainted p profile initial a b pre e consistent complete w.rf w.co w.sc (w.cause e) id byte halloc)
    (fun write written h=>halloc (consistent_write_output_only p profile initial a b pre e consistent complete
      w.rf w.co w.sc write byte written h))


theorem actual_buffer_read_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (t : Tid) (index : Nat) (buffer : Buffer) (word : Word)
    (hmem : dataEvent t index .load (some (bufferAccess p buffer t word (pre.noWrap buffer))) none ∈
      e.execution.threadEvents (coord t)) :
    ∃ id,∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.reads id
      ⟨allocation buffer,4*t.val+i.val⟩ (integerBytes 4 word i) := by
  have hevent:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨id,?_⟩
  intro i
  refine ⟨dataOperation t .load (some (bufferAccess p buffer t word (pre.noWrap buffer))) none,?_,
    bufferAccess p buffer t word (pre.noWrap buffer),rfl,
    (bufferAccess p buffer t word (pre.noWrap buffer)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p buffer t word (pre.noWrap buffer)) i,buffer_byte_resolves p initial a b pre buffer t word i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl


theorem consistent_input_values (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.answers (e.execution.oracle (coord t)))
    (hfinal : e.execution.finalState (coord t)=d.final t) : d.left=a t ∧ d.right=b t := by
  obtain ⟨ha,hb,_⟩:=consistent_thread_accesses p profile initial a b pre e consistent complete t d valid answers
  obtain ⟨w,hw⟩:=consistent.witness
  have hA : dataEvent t 9 .load (some (bufferAccess p .a t d.left (pre.noWrap .a))) none ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    rw [←ha]
    simp [ThreadData.events]
  have hB : dataEvent t 10 .load (some (bufferAccess p .b t d.right (pre.noWrap .b))) none ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    rw [←hb]
    simp [ThreadData.events]
  obtain ⟨ia,hreadsA⟩:=actual_buffer_read_bytes p profile initial a b pre e w.rf w.co w.sc t 9 .a d.left hA
  obtain ⟨ib,hreadsB⟩:=actual_buffer_read_bytes p profile initial a b pre e w.rf w.co w.sc t 10 .b d.right hB
  constructor
  · apply integerBytes_injective 4
    intro i
    have hv:=consistent_initial_read p profile initial a b pre e consistent complete w hw ia
      ⟨0,4*t.val+i.val⟩ (integerBytes 4 d.left i) (by change 0≠2;decide) (hreadsA i)
    exact hv.trans (pre.inputA t i)
  · apply integerBytes_injective 4
    intro i
    have hv:=consistent_initial_read p profile initial a b pre e consistent complete w hw ib
      ⟨1,4*t.val+i.val⟩ (integerBytes 4 d.right i) (by change 1≠2;decide) (hreadsB i)
    exact hv.trans (pre.inputB t i)


theorem run_thread_data (p : Params) (profile : MachineProfile) (t : Tid) (d : ThreadData)
    (O : Oracle) (valid : d.valid p t) (answers : d.answers O) :
    MachineState.run program geometry (coord t) profile (memory p) O 13=d.final t := by
  obtain ⟨ha,hb,hc,hl,hr⟩:=answers
  have h8:=run_address_c p profile t O d.a d.b d.c ha hb hc
  have h9:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 8 _ _
    (.load (dataLoad 1 9)) h8 rfl rfl
    (actual_data_load p _ t O 1 9 (d.a+offset t) d.left d.readA
      (input_a_pointer t d.a d.b d.c) hl valid.1)
  have h10:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 9 _ _
    (.load (dataLoad 2 10)) h9 rfl rfl
    (actual_data_load p _ t O 2 10 (d.b+offset t) d.right d.readB
      (input_b_pointer t d.a d.b d.c d.left d.readA) hr valid.2.1)
  have h11:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 10 _ _
    (.scalar (.integerBinary .add false .w32 3 (.register 1) (.register 2))) h10 rfl rfl
    (actual_sum t d.a d.b d.c d.left d.right d.readA d.readB profile O)
  have h12:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 11 _ _
    (.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 11,0⟩⟩) h11 rfl rfl
    (actual_output p t d.a d.b d.c d.left d.right d.readA d.readB d.writeC valid.2.2)
  exact MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 12 _ _
    (.scalar .exit) h12 rfl rfl (actual_exit t d profile O)


theorem complete_final_of_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.answers (e.execution.oracle (coord t))) : e.execution.finalState (coord t)=d.final t := by
  obtain ⟨_,_,_,hbound,_,_⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  have h13:=run_thread_data p profile t d (e.execution.oracle (coord t)) valid answers
  have hs : (MachineState.run program geometry (coord t) profile (memory p) (e.execution.oracle (coord t)) 13).status=.exited := by
    rw [h13];rfl
  have hf:=MachineState.run_after_exit program geometry (coord t) profile (memory p) (e.execution.oracle (coord t))
    13 (e.execution.steps (coord t)-13) hs
  have heq : 13+(e.execution.steps (coord t)-13)=e.execution.steps (coord t) := by omega
  rw [heq] at hf
  exact hf.trans h13


theorem consistent_data_inputs (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.answers (e.execution.oracle (coord t))) : d.left=a t ∧ d.right=b t :=
  consistent_input_values p profile initial a b pre e consistent complete t d valid answers
    (complete_final_of_data p profile initial e complete t d valid answers)


theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ id,(e.toGraph rf co sc).event? id=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) ∧
      ∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨2,4*t.val+i.val⟩ (integerBytes 4 (a t+b t) i) := by
  obtain ⟨d,hd,ha,_,_,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre e consistent complete t d hd ha
  obtain ⟨hl,hr⟩:=consistent_data_inputs p profile initial a b pre e consistent complete t d hd ha
  have ht : dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    rw [←hl,←hr,←hc]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro i
  refine ⟨dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))),?_,
    bufferAccess p .c t (a t+b t) (pre.noWrap .c),rfl,
    (bufferAccess p .c t (a t+b t) (pre.noWrap .c)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p .c t (a t+b t) (pre.noWrap .c)) i,
    buffer_byte_resolves p initial a b pre .c t (a t+b t) i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl


theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (t : Tid) (i : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨2,4*t.val+i.val⟩ value) :
    other=id ∧ value=integerBytes 4 (a t+b t) i := by
  obtain ⟨threadIndex,d,hd,ha,hevent,hphysical⟩:=complete_actual_write p profile initial e complete w.rf w.co w.sc
    other ⟨2,4*t.val+i.val⟩ value hwrite
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre e consistent complete threadIndex d hd ha
  obtain ⟨hl,hr⟩:=consistent_data_inputs p profile initial a b pre e consistent complete threadIndex d hd ha
  rw [hc] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_physical_index p initial a b pre .c threadIndex (d.left+d.right)
    ⟨2,4*t.val+i.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have htx : threadIndex=t := by
    apply Fin.ext
    have hi:=i.isLt
    have hj:=j.isLt
    change 4*t.val+i.val=4*threadIndex.val+j.val at hoff
    omega
  subst threadIndex
  have hij : j=i := by
    apply Fin.ext
    change 4*t.val+i.val=4*t.val+j.val at hoff
    omega
  subst j
  constructor
  · apply hw.programPoints other id ⟨thread t,12,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,dataEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,dataEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hl,hr] using hvalue


theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) (i : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨2,4*t.val+i.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨2,4*t.val+i.val⟩ (e.observed ⟨2,4*t.val+i.val⟩) := by
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*t.val+i.val)
    (by have ht:=t.isLt;have hi:=i.isLt;omega)
  have hcover:=e.domain.covers 0 (BitVec.ofNat 64 (p.c+(4*t.val+i.val))) ⟨2,4*t.val+i.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent geometry.launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hr,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hr,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid]
    exact hm
  · change access.atPhysical (memory p).layout ⟨2,4*t.val+i.val⟩ (e.observed ⟨2,4*t.val+i.val⟩)
    change access.atPhysical (memory p).layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead


theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post a b e.observe := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  intro t i
  let byte : PhysicalByte:=⟨2,4*t.val+i.val⟩
  let value:=integerBytes 4 (a t+b t) i
  obtain ⟨write,hwriteEvent,hwriteBytes⟩:=consistent_output_event p profile initial a b pre e consistent complete w.rf w.co w.sc t
  have hwrite : (w.graph e).toByteGraph.writes write byte value := hwriteBytes i
  have hunique:=consistent_output_write_unique p profile initial a b pre e consistent complete w hw t i write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=output_observer_read p profile initial a b pre e w.rf w.co w.sc t i
  have hfree:=observer_operation_no_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq: other=last := (hunique other written ho).1.trans (hunique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) byte write read := by
    have hws : (w.graph e).toByteGraph.writes write site.physical value := by simpa only [hphysical] using hwrite
    have hv:=write_cause_to_observer p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨2,4*t.val+i.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write) := by
    intro source hsource
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte write value hwrite)
    | event other =>
      obtain ⟨written,hwritten⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (hunique other written hwritten).1)
  have hv:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value hread huntainted hwrite
    (fun written h=>(hunique write written h).2) hvis hlatest
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*t.val+i.val)
    (by have ht:=t.isLt;have hi:=i.isLt;omega)
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.c+(4*t.val+i.val))) byte hlayout).trans hv

#print axioms universal_correctness


def observationSite (p : Params) (pair : Buffer × Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (p.base pair.1+pair.2.val)⟩,⟨allocation pair.1,pair.2.val⟩⟩

def observationPairs : List (Buffer × Fin 8) :=
  ([.a,.b,.c] : List Buffer).product (List.finRange 8)

def observationSites (p : Params) : List GlobalObservationSite := observationPairs.map (observationSite p)

theorem observation_pair_mem (buffer : Buffer) (i : Fin 8) : (buffer,i) ∈ observationPairs := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : Buffer × Fin 8=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hi : xi=yi := Fin.ext ho
  subst yi
  have hb : xb=yb := by
    cases xb <;> cases yb <;> simp_all [observationSite,allocation]
  subst yb
  rfl

theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  have hb : ([Buffer.a,.b,.c] : List Buffer).Nodup := by decide
  have hp:=hb.product (List.nodup_finRange 8)
  simp only [observationSites,List.map_map]
  exact hp.map (observation_physical_injective p)

theorem observation_sites_cover (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory p).layout ⟨.global device,offset⟩=some physical) :
    physical ∈ (observationSites p).map GlobalObservationSite.physical := by
  cases device with
  | succ device => simp [memory] at h
  | zero =>
    simp only [memory] at h
    split at h
    · rename_i ha
      have hi : offset.toNat-p.a<8 := by omega
      let i : Fin 8:=⟨offset.toNat-p.a,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p (.a,i),List.mem_map.mpr ⟨(.a,i),observation_pair_mem .a i,rfl⟩,rfl⟩
    · split at h
      · rename_i hb
        have hi : offset.toNat-p.b<8 := by omega
        let i : Fin 8:=⟨offset.toNat-p.b,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p (.b,i),List.mem_map.mpr ⟨(.b,i),observation_pair_mem .b i,rfl⟩,rfl⟩
      · split at h
        · rename_i hc
          have hi : offset.toNat-p.c<8 := by omega
          let i : Fin 8:=⟨offset.toNat-p.c,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p (.c,i),List.mem_map.mpr ⟨(.c,i),observation_pair_mem .c i,rfl⟩,rfl⟩
        · cases h

def observationDomain (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) : GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨0,rfl⟩
  resolved := by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial a b pre buffer i.val i.isLt
  unique := observation_sites_unique p
  covers := observation_sites_cover p


def witnessOracle (p : Params) (a b : Tid → Word) (t : Tid) : Oracle := fun query=>
  match query with
  | 0 => .scalar (.bits 64 (BitVec.ofNat 64 p.a))
  | 1 => .scalar (.bits 64 (BitVec.ofNat 64 p.b))
  | 2 => .scalar (.bits 64 (BitVec.ofNat 64 p.c))
  | 3 => .scalar (.bits 32 (a t))
  | 4 => .scalar (.bits 32 (b t))
  | _ => .scalar (.bits 32 0)

def witnessData (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (t : Tid) : ThreadData :=
  ⟨BitVec.ofNat 64 p.a,BitVec.ofNat 64 p.b,BitVec.ofNat 64 p.c,a t,b t,
    bufferAccess p .a t (a t) (pre.noWrap .a),bufferAccess p .b t (b t) (pre.noWrap .b),
    bufferAccess p .c t (a t+b t) (pre.noWrap .c)⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (t : Tid) : (witnessData p initial a b pre t).valid p t :=
  ⟨buffer_access_valid p initial a b pre .a t (a t),
   buffer_access_valid p initial a b pre .b t (b t),
   buffer_access_valid p initial a b pre .c t (a t+b t)⟩

theorem witness_data_answers (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (t : Tid) :
    (witnessData p initial a b pre t).answers (witnessOracle p a b t) := ⟨rfl,rfl,rfl,rfl,rfl⟩

def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) : ExecutionCandidate (kernel p profile initial) :=
  ⟨fun tc=>witnessOracle p a b tc.localThread.x,fun _=>13⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) : (witnessExecution p profile initial a b).Complete := by
  intro tc
  change ThreadCoord geometry at tc
  rw [coord_normal_form tc]
  change (MachineState.run program geometry (coord tc.localThread.x) profile (memory p)
    (witnessOracle p a b tc.localThread.x) 13).status=.exited
  rw [run_thread_data p profile tc.localThread.x (witnessData p initial a b pre tc.localThread.x)
    (witnessOracle p a b tc.localThread.x) (witness_data_valid p initial a b pre tc.localThread.x)
    (witness_data_answers p initial a b pre tc.localThread.x)]
  rfl

def resultMemory (initial : InitialMemory) (a b : Tid → Word) : InitialMemory := fun byte=>
  if byte.allocation=2 then inputByte (fun t=>a t+b t) byte.offset (initial byte) else initial byte

def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) : ObservedExecution (kernel p profile initial) :=
  ⟨witnessExecution p profile initial a b,observationDomain p initial a b pre,resultMemory initial a b⟩

theorem witness_raw_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) :
    (witnessExecution p profile initial a b).events=
      (witnessData p initial a b pre 0).events 0++(witnessData p initial a b pre 1).events 1 := by
  change (MachineState.run program geometry (coord 0) profile (memory p) (witnessOracle p a b 0) 13).events++
    ((MachineState.run program geometry (coord 1) profile (memory p) (witnessOracle p a b 1) 13).events++[])=_
  rw [List.append_nil,
    run_thread_data p profile 0 (witnessData p initial a b pre 0) (witnessOracle p a b 0)
      (witness_data_valid p initial a b pre 0) (witness_data_answers p initial a b pre 0),
    run_thread_data p profile 1 (witnessData p initial a b pre 1) (witnessOracle p a b 1)
      (witness_data_valid p initial a b pre 1) (witness_data_answers p initial a b pre 1)]
  rfl


def witnessPrefix (p : Params) (initial : InitialMemory) (a b : Tid → Word) (pre : Pre p initial a b) :
    List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
  (witnessData p initial a b pre 0).events 0++(witnessData p initial a b pre 1).events 1++
  [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

def dynamicAt (slot : Fin 8) : Nat :=
  match slot.val with
  | 0=>0 | 1=>1 | 2=>2 | 3=>3 | 4=>9 | 5=>10 | 6=>12 | _=>13

theorem dynamicAt_lt_iff (i j : Fin 8) : dynamicAt i<dynamicAt j ↔ i.val<j.val := by
  fin_cases i <;> fin_cases j <;> decide

theorem thread_injective : Function.Injective thread := by
  intro t u h
  have hc:=LaunchGeometry.threadId_injective geometry h
  exact congrArg (fun tc=>tc.localThread.x) hc

section WitnessInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial a b pre
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial a b pre) rf co sc

theorem witness_events : (fixture).events=witnessPrefix p initial a b pre++(fixture).observerEvents := by
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    (witnessExecution p profile initial a b).events++[⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    (fixture).observerEvents=_
  rw [witness_raw_events p profile initial a b pre]
  simp only [witnessPrefix,List.append_assoc]

theorem witness_prefix_length : (witnessPrefix p initial a b pre).length=18 := by
  simp [witnessPrefix,ThreadData.events]

theorem witness_prefix_event (id : Nat) (hi : id<18) :
    (g).event? id=(witnessPrefix p initial a b pre)[id]? := by
  change (fixture).events[id]?=_
  rw [witness_events]
  exact List.getElem?_append_left (by rw [witness_prefix_length];exact hi)

theorem witness_event_partition (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    (id<18 ∧ (witnessPrefix p initial a b pre)[id]?=some event) ∨
    (18 ≤ id ∧ ∃ site ∈ observationSites p,event=observerEvent geometry.launch site (resultMemory initial a b site.physical)) := by
  by_cases hi : id<18
  · exact Or.inl ⟨hi,(witness_prefix_event p profile initial a b pre rf co sc id hi).symm.trans he⟩
  · right
    refine ⟨by omega,?_⟩
    change (fixture).events[id]?=some event at he
    rw [witness_events,List.getElem?_append_right (by rw [witness_prefix_length];omega)] at he
    have hm:=List.mem_of_getElem? he
    obtain ⟨site,hs,heq⟩:=List.mem_map.mp hm
    exact ⟨site,hs,heq.symm⟩

def witnessPosition (id : Nat) (event : Event SymbolicByte) : Prop :=
  (match event.kind with
    | .threadStart=>id=1 ∨ id=9
    | .threadExit=>id=8 ∨ id=16
    | .boundary .kernelStart=>id=0
    | .boundary .kernelEnd=>id=17
    | .memory _=>True
    | _=>False) ∧
  (match event.origin with
    | .observer _ _=>18 ≤ id
    | .asynchronous _ _ _ _=>False
    | _=>True)

theorem witness_event_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    witnessPosition id event := by
  rcases witness_event_partition p profile initial a b pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [witnessPosition,parameterEvent,dataEvent]
  · simpa [witnessPosition,observerEvent] using hi

theorem witness_plain_events : (g).PlainEvents := by
  intro id event he
  have h:=witness_event_position p profile initial a b pre rf co sc id event he
  rcases event with ⟨origin,kind⟩
  cases origin <;> cases kind <;> simp_all [witnessPosition,PlainEvent]


theorem witness_program_point_cases (id : Nat) (point : ProgramPoint) (h : (g).programPoint id=some point) :
    ∃ (t : Tid) (slot : Fin 8),id=1+8*t.val+slot.val ∧ point=⟨thread t,dynamicAt slot,0,0⟩ := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.programPoint,he] at h
  | some event =>
    have hp : event.programPoint=some point := by simpa [ExecutionGraph.programPoint,he] using h
    rcases witness_event_partition p profile initial a b pre rf co sc id event he with ⟨hi,hprefix⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
        List.getElem?_cons_succ,List.length_cons,List.length_nil] at hprefix
      all_goals cases hprefix
      all_goals simp only [Event.programPoint,EventOrigin.programPoint,parameterEvent,dataEvent] at hp
      all_goals cases hp
      all_goals first
        | exact ⟨0,0,rfl,rfl⟩
        | exact ⟨0,1,rfl,rfl⟩
        | exact ⟨0,2,rfl,rfl⟩
        | exact ⟨0,3,rfl,rfl⟩
        | exact ⟨0,4,rfl,rfl⟩
        | exact ⟨0,5,rfl,rfl⟩
        | exact ⟨0,6,rfl,rfl⟩
        | exact ⟨0,7,rfl,rfl⟩
        | exact ⟨1,0,rfl,rfl⟩
        | exact ⟨1,1,rfl,rfl⟩
        | exact ⟨1,2,rfl,rfl⟩
        | exact ⟨1,3,rfl,rfl⟩
        | exact ⟨1,4,rfl,rfl⟩
        | exact ⟨1,5,rfl,rfl⟩
        | exact ⟨1,6,rfl,rfl⟩
        | exact ⟨1,7,rfl,rfl⟩
    · cases hp

theorem witness_po_forward (x y : Nat) (h : (g).po x y) : x<y := by
  obtain ⟨px,py,hx,hy,hthread,horder⟩:=h
  obtain ⟨tx,sx,hidx,rfl⟩:=witness_program_point_cases p profile initial a b pre rf co sc x px hx
  obtain ⟨ty,sy,hidy,rfl⟩:=witness_program_point_cases p profile initial a b pre rf co sc y py hy
  have ht : tx=ty := thread_injective hthread
  subst ty
  have hi : dynamicAt sx<dynamicAt sy := by simpa using horder
  have hslot:=(dynamicAt_lt_iff sx sy).mp hi
  omega

theorem witness_program_points_unique : (g).uniqueProgramPoints := by
  intro x y point hx hy
  obtain ⟨tx,sx,hidx,hpx⟩:=witness_program_point_cases p profile initial a b pre rf co sc x point hx
  obtain ⟨ty,sy,hidy,hpy⟩:=witness_program_point_cases p profile initial a b pre rf co sc y point hy
  have hthread : thread tx=thread ty := congrArg ProgramPoint.thread (hpx.symm.trans hpy)
  have ht:=thread_injective hthread
  subst ty
  have hinst : dynamicAt sx=dynamicAt sy := congrArg ProgramPoint.instruction (hpx.symm.trans hpy)
  have hinj : ∀ i j : Fin 8,dynamicAt i=dynamicAt j → i=j := by decide
  have hslot:=hinj sx sy hinst
  subst sy
  omega

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs:=witness_event_position p profile initial a b pre rf co sc x ea hx
    have hys:=witness_event_position p profile initial a b pre rf co sc y eb hy
    simp_all [witnessPosition]
  all_goals omega

theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    event.hasRelease=false := by
  rcases witness_event_partition p profile initial a b pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [Event.hasRelease,parameterEvent,dataEvent,dataOperation]
  · simp [observerEvent,Event.hasRelease]

theorem witness_ownership : (g).eventOwnership := by
  intro id event he
  rcases witness_event_partition p profile initial a b pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
    all_goals cases hp
    all_goals simp [Event.ownershipOK,Event.memory?,parameterEvent,dataEvent,dataOperation,EventOrigin.participant]
  · simp [Event.ownershipOK,Event.memory?,observerEvent,EventOrigin.participant]


theorem witness_memory_cases (id : Nat) (op : MemoryOperation SymbolicByte) (h : (g).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3),id=2+8*t.val+slot.val ∧
      op=dataOperation t .load (some (parameterAccess slot (parameterPointer p slot.val))) none) ∨
    (∃ t : Tid,id=5+8*t.val ∧ op=dataOperation t .load (some (bufferAccess p .a t (a t) (pre.noWrap .a))) none) ∨
    (∃ t : Tid,id=6+8*t.val ∧ op=dataOperation t .load (some (bufferAccess p .b t (b t) (pre.noWrap .b))) none) ∨
    (∃ t : Tid,id=7+8*t.val ∧ op=dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) ∨
    (∃ site ∈ observationSites p,18 ≤ id ∧
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory initial a b site.physical⟩,none⟩) := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.memory?,he] at h
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial a b pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [witnessPrefix,ThreadData.events,List.getElem?_append,List.getElem?_cons_zero,
        List.getElem?_cons_succ,List.length_cons,List.length_nil] at hp
      all_goals cases hp
      all_goals simp only [Event.memory?,parameterEvent,dataEvent] at hm
      all_goals cases hm
      all_goals first
        | exact Or.inl ⟨0,0,rfl,rfl⟩
        | exact Or.inl ⟨0,1,rfl,rfl⟩
        | exact Or.inl ⟨0,2,rfl,rfl⟩
        | exact Or.inl ⟨1,0,rfl,rfl⟩
        | exact Or.inl ⟨1,1,rfl,rfl⟩
        | exact Or.inl ⟨1,2,rfl,rfl⟩
        | exact Or.inr (Or.inl ⟨0,rfl,rfl⟩)
        | exact Or.inr (Or.inl ⟨1,rfl,rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨0,rfl,rfl⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨1,rfl,rfl⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl,rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1,rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,hi,(Option.some.inj hm).symm⟩)))

theorem witness_store_event (t : Tid) :
    (g).event? (7+8*t.val)=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial a b pre rf co sc 7 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial a b pre rf co sc 15 (by decide)).trans rfl

theorem witness_write_bytes (t : Tid) (i : Fin 4) :
    (g).toByteGraph.writes (7+8*t.val) ⟨2,4*t.val+i.val⟩ (integerBytes 4 (a t+b t) i) := by
  refine ⟨dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))),?_,
    bufferAccess p .c t (a t+b t) (pre.noWrap .c),rfl,
    (bufferAccess p .c t (a t+b t) (pre.noWrap .c)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p .c t (a t+b t) (pre.noWrap .c)) i,
    buffer_byte_resolves p initial a b pre .c t (a t+b t) i⟩
  change (g).memory? (7+8*t.val)=_
  simp [ExecutionGraph.memory?,witness_store_event p profile initial a b pre rf co sc t,dataEvent,Event.memory?]

theorem witness_write_cases (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (i : Fin 4),id=7+8*t.val ∧ byte=⟨2,4*t.val+i.val⟩ ∧ value=integerBytes 4 (a t+b t) i := by
  obtain ⟨op,hop,access,hw,hphysical⟩:=h
  rcases witness_memory_cases p profile initial a b pre rf co sc id op hop with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,_,rfl⟩
  · cases hw
  · cases hw
  · cases hw
  · cases hw
    obtain ⟨i,hbyte,hvalue⟩:=buffer_physical_index p initial a b pre .c t (a t+b t) byte value hphysical
    exact ⟨t,i,hid,hbyte,hvalue⟩
  · cases hw

theorem witness_writes_unique (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte vx) (hy : (g).toByteGraph.writes y byte vy) : x=y ∧ vx=vy := by
  obtain ⟨tx,i,hx,hbyteX,hvalueX⟩:=witness_write_cases p profile initial a b pre rf co sc x byte vx hx
  obtain ⟨ty,j,hy,hbyteY,hvalueY⟩:=witness_write_cases p profile initial a b pre rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbyteX.symm.trans hbyteY)
  have ht : tx=ty := by
    apply Fin.ext
    have hi:=i.isLt;have hj:=j.isLt
    change 4*tx.val+i.val=4*ty.val+j.val at hoff
    omega
  subst ty
  have hij : i=j := by apply Fin.ext;change 4*tx.val+i.val=4*tx.val+j.val at hoff;omega
  subst j
  exact ⟨hx.trans hy.symm,hvalueX.trans hvalueY.symm⟩


def selectedSource (byte : PhysicalByte) : WriteSource :=
  if byte.allocation=2 then .event (7+8*(byte.offset/4)) else .initial

theorem witness_parameter_physical_index (slot : Fin 3) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess slot (parameterPointer p slot.val)).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 8,byte=⟨3,8*slot.val+i.val⟩ ∧ value=integerBytes 8 (parameterPointer p slot.val) i := by
  obtain ⟨i,hlayout,hvalue⟩:=MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mp h
  rw [parameter_byte_resolves p slot (parameterPointer p slot.val) i] at hlayout
  exact ⟨i,(Option.some.inj hlayout).symm,hvalue.symm⟩

theorem witness_read_values (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) :
    (selectedSource byte=.initial ∧ initial byte=value) ∨
    (∃ write,selectedSource byte=.event write ∧ (g).toByteGraph.writes write byte value) := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial a b pre rf co sc id op hop with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨site,hs,_,rfl⟩
  · cases hr
    obtain ⟨i,rfl,rfl⟩:=witness_parameter_physical_index p slot byte value hphysical
    exact Or.inl ⟨rfl,pre_parameter_slot p initial a b pre slot i⟩
  · cases hr
    obtain ⟨i,rfl,rfl⟩:=buffer_physical_index p initial a b pre .a t (a t) byte value hphysical
    exact Or.inl ⟨rfl,pre.inputA t i⟩
  · cases hr
    obtain ⟨i,rfl,rfl⟩:=buffer_physical_index p initial a b pre .b t (b t) byte value hphysical
    exact Or.inl ⟨rfl,pre.inputB t i⟩
  · cases hr
  · cases hr
    have hb:=observer_access_physical_unique (memory p).layout site (resultMemory initial a b site.physical)
      byte value (observationDomain p initial a b pre |>.resolved site hs) hphysical
    obtain ⟨pair,hpair,rfl⟩:=List.mem_map.mp hs
    rcases pair with ⟨buffer,j⟩
    obtain ⟨rfl,rfl⟩:=hb
    cases buffer with
    | a => exact Or.inl ⟨rfl,rfl⟩
    | b => exact Or.inl ⟨rfl,rfl⟩
    | c =>
      let t : Tid:=⟨j.val/4,by have hj:=j.isLt;omega⟩
      let i : Fin 4:=⟨j.val%4,by omega⟩
      have hoff : 4*t.val+i.val=j.val := by dsimp [t,i];omega
      have hv : resultMemory initial a b (observationSite p (.c,j)).physical=integerBytes 4 (a t+b t) i := by
        simp [resultMemory,observationSite,allocation,inputByte,j.isLt]
        rfl
      right
      refine ⟨7+8*t.val,rfl,?_⟩
      have hw:=witness_write_bytes p profile initial a b pre rf co sc t i
      rw [hoff] at hw
      rw [hv]
      exact hw

theorem witness_reads_output_observer (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) (hb : byte.allocation=2) : 18 ≤ id := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial a b pre rf co sc id op hop with
    ⟨t,slot,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hr
    have ha:=parameter_access_allocation p slot (parameterPointer p slot.val) byte value hphysical
    omega
  · cases hr
    obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre .a t (a t) byte value hphysical
    have ha:=congrArg PhysicalByte.allocation heq
    change byte.allocation=0 at ha
    omega
  · cases hr
    obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre .b t (b t) byte value hphysical
    have ha:=congrArg PhysicalByte.allocation heq
    change byte.allocation=1 at ha
    omega
  · cases hr
  · exact hid

theorem selected_source_of_write (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) : selectedSource byte=.event id := by
  obtain ⟨t,i,rfl,rfl,_⟩:=witness_write_cases p profile initial a b pre rf co sc id byte value h
  have hd : (4*t.val+i.val)/4=t.val := by have hi:=i.isLt;omega
  simp [selectedSource,hd]

end WitnessInventory

noncomputable def witnessReadsFrom (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource byte ∧
    ((witnessObserved p profile initial a b pre).toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)).toByteGraph.readsByte read byte

noncomputable def witnessCoherence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ write value,target=.event write ∧
    ((witnessObserved p profile initial a b pre).toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)).toByteGraph.writes write byte value

noncomputable def relationWitness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) : ConsistencyWitness :=
  { rf:=witnessReadsFrom p profile initial a b pre
    co:=witnessCoherence p profile initial a b pre
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) : ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial a b pre).graph (witnessObserved p profile initial a b pre)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b)
local notation "rwitness" => relationWitness p profile initial a b pre
local notation "observation" => witnessObserved p profile initial a b pre
local notation "graph" => witnessGraph p profile initial a b pre

theorem witness_rf_characterization (byte : PhysicalByte) (source : WriteSource) (read : Nat) :
    (graph).rf byte source read ↔ source=selectedSource byte ∧ (graph).toByteGraph.readsByte read byte := Iff.rfl

theorem witness_co_characterization (byte : PhysicalByte) (source target : WriteSource) :
    (graph).co byte source target ↔ source=.initial ∧ ∃ write value,target=.event write ∧
      (graph).toByteGraph.writes write byte value := Iff.rfl

theorem witness_selected_exists (read : Nat) (byte : PhysicalByte) (h : (graph).toByteGraph.readsByte read byte) :
    (graph).toByteGraph.sourceExists byte (selectedSource byte) := by
  obtain ⟨value,hr⟩:=h
  rcases witness_read_values p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨hs,hv⟩ | ⟨write,hs,hw⟩
  · rw [hs]
    exact ⟨initial byte,rfl⟩
  · rw [hs]
    exact ⟨value,hw⟩

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource byte,witness_selected_exists p profile initial a b pre read byte hr,⟨rfl,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hr _ hrf
  have hs : source=selectedSource byte := hrf.1
  rw [hs]
  rcases witness_read_values p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨he,hv⟩ | ⟨write,he,hw⟩
  · rw [he];exact hv
  · rw [he];exact hw

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read h
  have hr : (graph).toByteGraph.readsByte read byte := h.2
  refine ⟨hr,?_⟩
  have hs : source=selectedSource byte := h.1
  rw [hs]
  exact witness_selected_exists p profile initial a b pre read byte hr

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨rfl,write,value,rfl,hw⟩
  exact ⟨⟨initial byte,rfl⟩,⟨value,hw⟩⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,witness_co_endpoints p profile initial a b pre,?_⟩
  · rintro byte source ⟨rfl,write,value,hsource,_⟩
    cases hsource
  · rintro byte x y z ⟨rfl,write,value,rfl,_⟩ ⟨h,_⟩
    cases h
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  have hr : (graph).toByteGraph.readsByte read byte := h.2
  obtain ⟨value,hr⟩:=hr
  rcases witness_read_values p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨hs,_⟩ | ⟨actual,hs,hw⟩
  · have heq:=h.1.trans hs
    cases heq
  · have heq:=WriteSource.event.inj (h.1.trans hs)
    subst actual
    obtain ⟨t,i,hid,hbyte,_⟩:=witness_write_cases p profile initial a b pre
      (rwitness).rf (rwitness).co (rwitness).sc write byte value hw
    have hb : byte.allocation=2 := congrArg PhysicalByte.allocation hbyte
    have hread:=witness_reads_output_observer p profile initial a b pre
      (rwitness).rf (rwitness).co (rwitness).sc read byte value hr hb
    have ht:=t.isLt
    omega

theorem witness_from_read_empty (byte : PhysicalByte) (read write : Nat) :
    ¬(graph).toByteGraph.fr byte read write := by
  rintro ⟨source,hrf,rfl,actual,value,heq,hw⟩
  cases heq
  have hs:=selected_source_of_write p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc write byte value hw
  have he : WriteSource.initial=.event write := hrf.1.trans hs
  cases he

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  rintro read write byte other source _ _ ⟨value,hw⟩ _ ⟨rfl,actual,written,heq,_⟩ hrf
  have hs:=selected_source_of_write p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc write other value hw
  have he : WriteSource.initial=.event write := hrf.1.trans hs
  cases he

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  exact False.elim (hne (witness_writes_unique p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y _
  constructor <;> intro h <;> cases h.1

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,h⟩:=h
  rcases h with hr | hc | hf
  · exact witness_rf_event_forward p profile initial a b pre byte x y hr
  · cases hc.1
  · exact False.elim (witness_from_read_empty p profile initial a b pre byte x y hf.2)

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact witness_po_forward p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial a b pre x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_no_release p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc)
    (fun _ _ h=>h)
    (witness_po_forward p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_completion_forward p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial a b pre) (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom :
    (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  have heq:=(witness_writes_unique p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1
  have hlt:=witness_cause_forward p profile initial a b pre byte x y hc
  omega

theorem witness_read_before_write :
    (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial a b pre byte read write hc
  have hb:=witness_rf_event_forward p profile initial a b pre byte write read hrf
  omega

theorem witness_write_before_read :
    (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  rintro write read byte source value hw _ _ ⟨rfl,_,_,_,_⟩ hrf
  have hs:=selected_source_of_write p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc write byte value hw
  have he : WriteSource.initial=.event write := hrf.1.trans hs
  cases he

theorem witness_memory_axioms :
    (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial a b pre _ _,witness_value_agreement p profile initial a b pre _ _,
    witness_coherence_structure p profile initial a b pre,witness_co_comparability p profile initial a b pre,
    witness_co_races p profile initial a b pre _,witness_coherence_axiom p profile initial a b pre,
    witness_single_copy p profile initial a b pre,witness_rmw_atomicity p profile initial a b pre,
    witness_sc_per_location p profile initial a b pre,witness_read_before_write p profile initial a b pre,
    witness_write_before_read p profile initial a b pre⟩


theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc
  have noSC : ∀ id,¬(graph).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have hempty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h => cases h
      | tail _ h _ => cases h
    exact fun id h=>hempty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem all_candidate_constraints : CandidateConstraints (observation) (rwitness) := by
  have plain:=witness_plain_events p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ (witness_execution_complete p profile initial a b pre)
      ownership:=witness_ownership p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc
      programPoints:=witness_program_points_unique p profile initial a b pre (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial a b pre
      coherenceEndpoints:=witness_co_endpoints p profile initial a b pre
      scStructure:=witness_sc_structure p profile initial a b pre
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph) plain geometry (rwitness).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((rwitness).base (observation))
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph) plain geometry (rwitness).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph) plain geometry (rwitness).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph) plain geometry (rwitness).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph) plain (observation).execution
        (rwitness).wgmma (rwitness).wgmmaControls ((rwitness).cause (observation))
      memory:=witness_memory_axioms p profile initial a b pre }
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
theorem joint_nonvacuity : ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨observation,⟨admitted p profile initial,⟨rwitness,all_candidate_constraints p profile initial a b pre⟩⟩,
    witness_execution_complete p profile initial a b pre⟩

include pre in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete → Post a b e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hcons hcomplete=>universal_correctness p profile initial a b pre e hcons hcomplete,
    joint_nonvacuity p profile initial a b pre⟩

end WitnessMemory

#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end TwoThreadAdd.Unified
