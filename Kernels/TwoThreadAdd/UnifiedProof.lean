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
end TwoThreadAdd.Unified
