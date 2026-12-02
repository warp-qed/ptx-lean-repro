import Kernels.SimpleMegakernel.UnifiedKernel
namespace SimpleMegakernel.Unified
open PTX.Model

theorem source_decodes_to_same_program :
    PTX.Model.Source.decodeFlatEntryBody Kernels.SimpleMegakernel.Source.sourceFunction0 parameterSymbols=.ok program := rfl


theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations Kernels.SimpleMegakernel.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : PTX.Model.Source.M (List PTX.Model.Source.AddressSymbol))=
      .ok parameterSymbols := rfl


theorem source_launch_declaration :
    Kernels.SimpleMegakernel.Source.sourceFunction0.header.dropWhile (· != ".reqntid")=
      [".reqntid","1",",","1",",","1"] := rfl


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


theorem pre_initialFor (p : Params) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4 ≤ 2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last → p.base first+4 ≤ p.base last ∨ p.base last+4 ≤ p.base first) :
    Pre p (initialFor p other) := by
  refine ⟨noWrap,aligned,disjoint,?_,?_⟩
  · intro cell i
    have hi:=i.isLt
    cases cell
    · have hb : i.val<24 := by omega
      have hq : i.val/8=0 := by omega
      have hm : i.val%8=i.val := by omega
      simp [initialFor,allocation,parameterPointer,Params.base,hb,hq,hm]
    · have hb : 8+i.val<24 := by omega
      have hq : (8+i.val)/8=1 := by omega
      have hm : (8+i.val)%8=i.val := by omega
      simp [initialFor,allocation,parameterPointer,Params.base,hb,hq,hm]
    · have hb : 16+i.val<24 := by omega
      have hq : (16+i.val)/8=2 := by omega
      have hm : (16+i.val)%8=i.val := by omega
      simp [initialFor,allocation,parameterPointer,Params.base,hb,hq,hm]
  · intro i
    simp [initialFor,i.isLt,integerBytes,bitBytes,BitVec.extractLsb']


theorem demo_pre (other : InitialMemory) : Pre demoParams (initialFor demoParams other) := by
  apply pre_initialFor
  · intro cell;cases cell <;> decide
  · intro cell;cases cell <;> decide
  · intro first last hne
    cases first <;> cases last <;> simp_all [Params.base,demoParams]


theorem pre_satisfiable : ∃ p initial,Pre p initial :=
  ⟨demoParams,initialFor demoParams (fun _=>.bits 0),demo_pre _⟩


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
  change (state t).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 0 3)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (state t).evalLoad geometry (coord t) (memory p) O (parameterLoad 0 3) with
    | .ok next => next | .error fault => {(state t) with status := .fault fault})=_
  rw [actual_parameter_load p (state t) t 0 3 a O ha]
  rfl


theorem run_parameter_b (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b)) :
    MachineState.run program geometry (coord t) profile (memory p) O 2=afterB t a b := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 1)=_
  rw [run_parameter_a p profile t O a ha]
  change (afterA t a).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 1 4)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (afterA t a).evalLoad geometry (coord t) (memory p) O (parameterLoad 1 4) with
    | .ok next => next | .error fault => {(afterA t a) with status := .fault fault})=_
  rw [actual_parameter_load p (afterA t a) t 1 4 b O hb]
  rfl


theorem run_parameter_c (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b))
    (hc : O 2=.scalar (.bits 64 c)) :
    MachineState.run program geometry (coord t) profile (memory p) O 3=afterC t a b c := by
  change MachineState.tick program geometry (coord t) profile (memory p) O
    (MachineState.run program geometry (coord t) profile (memory p) O 2)=_
  rw [run_parameter_b p profile t O a b ha hb]
  change (afterB t a b).step geometry (coord t) profile (memory p) O ⟨none,.load (parameterLoad 2 5)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode]
  change (match (afterB t a b).evalLoad geometry (coord t) (memory p) O (parameterLoad 2 5) with
    | .ok next => next | .error fault => {(afterB t a b) with status := .fault fault})=_
  rw [actual_parameter_load p (afterB t a b) t 2 5 c O hc]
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
    profile (memory p) O steps 0 (parameterLoad 0 3) hexit hzero rfl rfl
  obtain ⟨a,ha,_⟩ := successful_parameter_load p (state t) next t 0 3 O he
  have hone : 1<steps := by
    by_contra hn
    have heq : steps=1 := by omega
    subst steps
    rw [run_parameter_a p profile t O a ha] at hexit
    cases hexit
  obtain ⟨next,he,_⟩ := MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 1 (parameterLoad 1 4) hexit hone
    (by rw [run_parameter_a p profile t O a ha];rfl)
    (by rw [run_parameter_a p profile t O a ha];rfl)
  rw [run_parameter_a p profile t O a ha] at he
  obtain ⟨b,hb,_⟩ := successful_parameter_load p (afterA t a) next t 1 4 O he
  have htwo : 2<steps := by
    by_contra hn
    have heq : steps=2 := by omega
    subst steps
    rw [run_parameter_b p profile t O a b ha hb] at hexit
    cases hexit
  obtain ⟨next,he,_⟩ := MachineState.run_unconditional_load_success_of_exit program geometry (coord t)
    profile (memory p) O steps 2 (parameterLoad 2 5) hexit htwo
    (by rw [run_parameter_b p profile t O a b ha hb];rfl)
    (by rw [run_parameter_b p profile t O a b ha hb];rfl)
  rw [run_parameter_b p profile t O a b ha hb] at he
  obtain ⟨c,hc,_⟩ := successful_parameter_load p (afterB t a b) next t 2 5 O he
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

#print axioms source_decodes_to_same_program
#print axioms pre_satisfiable
#print axioms complete_parameter_read_in_graph


theorem unsigned32_shape (value : Scalar) (h : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : Word,value=.bits 32 bits := by
  cases value with
  | predicate p=>cases h
  | real format value=>cases h
  | packedReal format lanes values=>cases h
  | bits width bits=>
    change width=32 at h
    cases h
    exact ⟨bits,rfl⟩


theorem successful_atomic_add (p : Params) (s next : MachineState) (t : Tid) (O : Oracle)
    (h : s.evalAtomic geometry (coord t) (memory p) O atomicAdd=.ok next) :
    ∃ (raw : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte),
      s.memoryPointer geometry (coord t) atomicAdd.address=.ok raw ∧
      O s.query=.scalar (.bits 32 ticket) ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw
        ⟨4,by decide,integerBytes 4 ticket⟩ 4=.ok read ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw
        ⟨4,by decide,integerBytes 4 (ticket+1)⟩ 4=.ok write ∧
      next=atomicResult s t ticket read write := by
  obtain ⟨⟨raw,old,argument,replacement,newValue,oldBytes,newBytes,read,write⟩,
    hraw,ho,htold,harg,htarg,hreplacement,hnew,hold,hnewBytes,hread,hwrite,_,_,_,hn⟩:=
    MachineState.evalAtomic_data_provenance s next geometry (coord t) (memory p) O atomicAdd h
  dsimp only at hraw ho htold harg htarg hreplacement hnew hold hnewBytes hread hwrite hn
  obtain ⟨ticket,rfl⟩:=unsigned32_shape old htold
  have hargValue : argument=.bits 32 (1 : Word) := Except.ok.inj harg.symm
  subst argument
  have hrep : replacement=none := Except.ok.inj hreplacement.symm
  subst replacement
  have hcomputed : MachineState.atomicNewValue atomicAdd (.bits 32 ticket) (.bits 32 (1 : Word)) none=
      .ok (.bits 32 (ticket+1)) := rfl
  have hnewEq:=Except.ok.inj (hnew.symm.trans hcomputed)
  subst newValue
  change some (⟨4,by decide,integerBytes 4 ticket⟩ : EncodedScalar)=some oldBytes at hold
  cases hold
  change some (⟨4,by decide,integerBytes 4 (ticket+1)⟩ : EncodedScalar)=some newBytes at hnewBytes
  cases hnewBytes
  exact ⟨raw,ticket,read,write,hraw,ho,hread,hwrite,hn⟩


theorem actual_atomic_add (p : Params) (s : MachineState) (t : Tid) (O : Oracle)
    (raw : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry (coord t) atomicAdd.address=.ok raw)
    (ho : O s.query=.scalar (.bits 32 ticket))
    (hread : MachineState.makeMemoryAccess (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 ticket⟩ 4=.ok read)
    (hwrite : MachineState.makeMemoryAccess (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 (ticket+1)⟩ 4=.ok write) :
    s.evalAtomic geometry (coord t) (memory p) O atomicAdd=.ok (atomicResult s t ticket read write) := by
  have hoverlap:=MachineState.makeMemoryAccess_same_interval (memory p) (thread t) .global raw
    ⟨4,by decide,integerBytes 4 ticket⟩ ⟨4,by decide,integerBytes 4 (ticket+1)⟩ 4 read write rfl hread hwrite
  have hwf : (MemoryOperation.mk (.gpuThread (thread t)) .atomic atomicAdd.attributes (some read) (some write)).wellFormed := by
    simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed,MemoryOperation.isRMW,atomicAdd,hoverlap]
  obtain ⟨address,hr,hs,_⟩:=MachineState.makeMemoryAccess_sound (memory p) (thread t) .global raw
    ⟨4,by decide,integerBytes 4 ticket⟩ 4 read hread
  have hm:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global 0)=some address.space at hm
  have hspace : read.footprint.space=.global 0 := hs.trans (Option.some.inj hm).symm
  let d : MachineState.AtomicData:=⟨raw,.bits 32 ticket,.bits 32 (1 : Word),none,.bits 32 (ticket+1),
    ⟨4,by decide,integerBytes 4 ticket⟩,⟨4,by decide,integerBytes 4 (ticket+1)⟩,read,write⟩
  apply MachineState.evalAtomic_of_data s (atomicResult s t ticket read write) geometry (coord t) (memory p) O atomicAdd d
  exact ⟨hraw,ho,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hread,hwrite,Or.inl ⟨0,hspace⟩,rfl,hwf,rfl⟩


theorem atomic_pointer (t : Tid) (a b c : BitVec 64) :
    (afterC t a b c).memoryPointer geometry (coord t) atomicAdd.address=.ok a := by
  change Except.ok (a.setWidth 64+0)=_
  simp


theorem run_atomic_four (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte)
    (ha : O 0=.scalar (.bits 64 a)) (hb : O 1=.scalar (.bits 64 b)) (hc : O 2=.scalar (.bits 64 c))
    (ho : O 3=.scalar (.bits 32 ticket))
    (hread : MachineState.makeMemoryAccess (memory p) (thread t) .global a
      ⟨4,by decide,integerBytes 4 ticket⟩ 4=.ok read)
    (hwrite : MachineState.makeMemoryAccess (memory p) (thread t) .global a
      ⟨4,by decide,integerBytes 4 (ticket+1)⟩ 4=.ok write) :
    MachineState.run program geometry (coord t) profile (memory p) O 4=afterAtomic t a b c ticket read write :=
  MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 3 _ _ (.atomic atomicAdd)
    (run_parameter_c p profile t O a b c ha hb hc) rfl rfl
    (actual_atomic_add p _ t O a ticket read write (atomic_pointer t a b c) ho hread hwrite)


theorem complete_run_has_atomic_prefix (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (steps : Nat) (hexit : (MachineState.run program geometry (coord t) profile (memory p) O steps).status=.exited) :
    ∃ (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte),
      O 0=.scalar (.bits 64 a) ∧ O 1=.scalar (.bits 64 b) ∧ O 2=.scalar (.bits 64 c) ∧
      O 3=.scalar (.bits 32 ticket) ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .global a ⟨4,by decide,integerBytes 4 ticket⟩ 4=.ok read ∧
      MachineState.makeMemoryAccess (memory p) (thread t) .global a ⟨4,by decide,integerBytes 4 (ticket+1)⟩ 4=.ok write ∧
      4 ≤ steps ∧ MachineState.run program geometry (coord t) profile (memory p) O 4=afterAtomic t a b c ticket read write := by
  obtain ⟨a,b,c,ha,hb,hc,_,h3⟩:=complete_run_has_parameter_prefix p profile t O steps hexit
  have hbound:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 3 hexit
    (by rw [h3];rfl)
  obtain ⟨next,he,hr4⟩:=MachineState.run_unconditional_opcode_success_of_exit program geometry (coord t)
    profile (memory p) O steps 3 (.atomic atomicAdd) hexit hbound (by rw [h3];rfl) (by rw [h3];rfl)
  rw [h3] at he
  obtain ⟨raw,ticket,read,write,hraw,ho,hread,hwrite,hn⟩:=successful_atomic_add p _ next t O he
  have hreq:=Except.ok.inj (hraw.symm.trans (atomic_pointer t a b c))
  subst raw
  exact ⟨a,b,c,ticket,read,write,ha,hb,hc,ho,hread,hwrite,by omega,hr4.trans hn⟩


theorem zero_control_steps (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (read write : MemoryAccess SymbolicByte) :
    MachineState.tick program geometry (coord t) profile (memory p) O
      (MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O (afterAtomic t a b c 0 read write)))=
      beforeJobX t a b c 0 read write := rfl


theorem one_control_steps (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (read write : MemoryAccess SymbolicByte) :
    MachineState.tick program geometry (coord t) profile (memory p) O
      (MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.tick program geometry (coord t) profile (memory p) O (afterAtomic t a b c 1 read write)))))=
      beforeJobY t a b c 1 read write := rfl


theorem actual_test_zero (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write : MemoryAccess SymbolicByte) (profile : MachineProfile) (O : Oracle) :
    (afterAtomic t a b c ticket read write).evalScalar geometry (coord t) profile O
      (.compare .eq (.unsigned .w32) 6 none (.register 0) (.immediate (.bits 32 0)) none)=
      .ok (afterZeroTest t a b c ticket read write) := rfl


theorem actual_test_one (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write : MemoryAccess SymbolicByte) (profile : MachineProfile) (O : Oracle) :
    (afterZeroFallthrough t a b c ticket read write).evalScalar geometry (coord t) profile O
      (.compare .eq (.unsigned .w32) 7 none (.register 0) (.immediate (.bits 32 1)) none)=
      .ok (afterOneTest t a b c ticket read write) := rfl


theorem zero_branch_fallthrough (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) (h0 : ticket≠0) :
    (afterZeroTest t a b c ticket read write).step geometry (coord t) profile (memory p) O
      ⟨some ⟨6,false⟩,.scalar (.branch 9)⟩=afterZeroFallthrough t a b c ticket read write := by
  have hp : (afterZeroTest t a b c ticket read write).predicate ⟨6,false⟩=.ok false := by
    change Except.ok (ticket==0)=Except.ok false
    simp only [Except.ok.injEq,beq_eq_false_iff_ne]
    exact h0
  exact MachineState.step_false_guard _ geometry (coord t) profile (memory p) O ⟨6,false⟩ (.scalar (.branch 9)) rfl hp


theorem one_branch_fallthrough (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) (h1 : ticket≠1) :
    (afterOneTest t a b c ticket read write).step geometry (coord t) profile (memory p) O
      ⟨some ⟨7,false⟩,.scalar (.branch 12)⟩=afterOneFallthrough t a b c ticket read write := by
  have hp : (afterOneTest t a b c ticket read write).predicate ⟨7,false⟩=.ok false := by
    change Except.ok (ticket==1)=Except.ok false
    simp only [Except.ok.injEq,beq_eq_false_iff_ne]
    exact h1
  exact MachineState.step_false_guard _ geometry (coord t) profile (memory p) O ⟨7,false⟩ (.scalar (.branch 12)) rfl hp


theorem other_control_steps (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte)
    (h0 : ticket≠0) (h1 : ticket≠1) :
    MachineState.tick program geometry (coord t) profile (memory p) O
      (MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.tick program geometry (coord t) profile (memory p) O (afterAtomic t a b c ticket read write)))))=
      beforeNoJobExit t a b c ticket read write := by
  have h4 : MachineState.tick program geometry (coord t) profile (memory p) O (afterAtomic t a b c ticket read write)=
      afterZeroTest t a b c ticket read write := by
    change (afterAtomic t a b c ticket read write).step geometry (coord t) profile (memory p) O
      ⟨none,.scalar (.compare .eq (.unsigned .w32) 6 none (.register 0) (.immediate (.bits 32 0)) none)⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,actual_test_zero]
    rfl
  have h5 : MachineState.tick program geometry (coord t) profile (memory p) O (afterZeroTest t a b c ticket read write)=
      afterZeroFallthrough t a b c ticket read write := zero_branch_fallthrough p profile t O a b c ticket read write h0
  have h6 : MachineState.tick program geometry (coord t) profile (memory p) O (afterZeroFallthrough t a b c ticket read write)=
      afterOneTest t a b c ticket read write := by
    change (afterZeroFallthrough t a b c ticket read write).step geometry (coord t) profile (memory p) O
      ⟨none,.scalar (.compare .eq (.unsigned .w32) 7 none (.register 0) (.immediate (.bits 32 1)) none)⟩=_
    simp only [MachineState.step,MachineState.evalOpcode,actual_test_one]
    rfl
  have h7 : MachineState.tick program geometry (coord t) profile (memory p) O (afterOneTest t a b c ticket read write)=
      afterOneFallthrough t a b c ticket read write := one_branch_fallthrough p profile t O a b c ticket read write h1
  have h8 : MachineState.tick program geometry (coord t) profile (memory p) O (afterOneFallthrough t a b c ticket read write)=
      beforeNoJobExit t a b c ticket read write := rfl
  rw [h4,h5,h6,h7,h8]


theorem actual_exit (s : MachineState) (t : Tid) (profile : MachineProfile) (O : Oracle) :
    s.evalScalar geometry (coord t) profile O .exit=.ok (exitResult s t) := rfl


theorem successful_store (p : Params) (s next : MachineState) (t : Tid) (src ptr : Register)
    (raw : BitVec 64) (value : Word)
    (hraw : s.memoryPointer geometry (coord t) (jobStore src ptr).address=.ok raw)
    (hv : s.operand geometry (coord t) (.register src)=.ok (.bits 32 value))
    (h : s.evalStore geometry (coord t) (memory p) (jobStore src ptr)=.ok next) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw ⟨4,by decide,integerBytes 4 value⟩ 4=.ok access ∧
      next=storeResult s t access := by
  obtain ⟨actualRaw,actualValue,encoded,access,hr,hvalue,_,hencode,_,_,_,_,haccess,_,_,_,hn⟩:=
    MachineState.evalStore_data_provenance s next geometry (coord t) (memory p) (jobStore src ptr) h
  have heq:=Except.ok.inj (hr.symm.trans hraw)
  subst actualRaw
  have heq:=Except.ok.inj (hvalue.symm.trans hv)
  subst actualValue
  change some (⟨4,by decide,integerBytes 4 value⟩ : EncodedScalar)=some encoded at hencode
  cases hencode
  exact ⟨access,haccess,hn⟩


theorem actual_store (p : Params) (s : MachineState) (t : Tid) (src ptr : Register)
    (raw : BitVec 64) (value : Word) (access : MemoryAccess SymbolicByte)
    (hraw : s.memoryPointer geometry (coord t) (jobStore src ptr).address=.ok raw)
    (hv : s.operand geometry (coord t) (.register src)=.ok (.bits 32 value))
    (haccess : MachineState.makeMemoryAccess (memory p) (thread t) .global raw
      ⟨4,by decide,integerBytes 4 value⟩ 4=.ok access) :
    s.evalStore geometry (coord t) (memory p) (jobStore src ptr)=.ok (storeResult s t access) := by
  obtain ⟨address,hr,hs,_⟩:=MachineState.makeMemoryAccess_sound (memory p) (thread t) .global raw
    ⟨4,by decide,integerBytes 4 value⟩ 4 access haccess
  have hm:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global 0)=some address.space at hm
  have hspace : access.footprint.space=.global 0 := hs.trans (Option.some.inj hm).symm
  have ha:=haccess
  dsimp [thread] at ha
  change s.memoryPointer geometry (coord t) ⟨.register ptr,0⟩=.ok raw at hraw
  have he : encodeMemoryValue (.unsigned .w32) (.bits 32 value)=some ⟨4,by decide,integerBytes 4 value⟩ := rfl
  change s.evalStore geometry (coord t) (memory p)
    ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register src,⟨.register ptr,0⟩⟩=_
  simp only [MachineState.evalStore]
  rw [hraw]
  simp only [bind,Except.bind]
  rw [hv]
  simp [MachineState.requireType,ScalarType.accepts,IntegerWidth.bits,he,
    ha,ordinaryStoreWritable,hspace,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    storeResult,thread,MachineState.emitMemory,MachineState.advance,pure,bind,Except.bind,Except.pure]


theorem complete_run_normal_form (p : Params) (profile : MachineProfile) (t : Tid) (O : Oracle)
    (steps : Nat) (hexit : (MachineState.run program geometry (coord t) profile (memory p) O steps).status=.exited) :
    ∃ d : ThreadData,d.valid p t ∧ d.answers O ∧
      MachineState.run program geometry (coord t) profile (memory p) O steps=d.final t := by
  have finish (n : Nat) (d : ThreadData) (hd : d.valid p t) (ha : d.answers O) (hbound : n ≤ steps)
      (hrun : MachineState.run program geometry (coord t) profile (memory p) O n=d.final t) :
      ∃ d : ThreadData,d.valid p t ∧ d.answers O ∧
        MachineState.run program geometry (coord t) profile (memory p) O steps=d.final t := by
    refine ⟨d,hd,ha,?_⟩
    have hs : (MachineState.run program geometry (coord t) profile (memory p) O n).status=.exited := by
      rw [hrun]
      cases ho : d.outcome <;> simp [ThreadData.final,ho,exitResult]
    have hf:=MachineState.run_after_exit program geometry (coord t) profile (memory p) O n (steps-n) hs
    have hn : n+(steps-n)=steps := by omega
    rw [hn] at hf
    exact hf.trans hrun
  obtain ⟨a,b,c,ticket,read,write,ha,hb,hc,ho,hread,hwrite,_,h4⟩:=
    complete_run_has_atomic_prefix p profile t O steps hexit
  by_cases h0 : ticket=0
  · subst ticket
    have h7 : MachineState.run program geometry (coord t) profile (memory p) O 7=beforeJobX t a b c 0 read write := by
      change MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.run program geometry (coord t) profile (memory p) O 4)))=_
      rw [h4]
      exact zero_control_steps p profile t O a b c read write
    have b7:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 7 hexit
      (by rw [h7];rfl)
    obtain ⟨next,he,hr8⟩:=MachineState.run_unconditional_opcode_success_of_exit program geometry (coord t)
      profile (memory p) O steps 7 (.store (jobStore 1 4)) hexit b7 (by rw [h7];rfl) (by rw [h7];rfl)
    rw [h7] at he
    have hptr : (beforeJobX t a b c 0 read write).memoryPointer geometry (coord t) (jobStore 1 4).address=.ok b := by
      change Except.ok (b.setWidth 64+0)=_
      simp
    obtain ⟨access,haccess,hn⟩:=successful_store p _ next t 1 4 b 1 hptr rfl he
    have h8 : MachineState.run program geometry (coord t) profile (memory p) O 8=afterXStore t a b c 0 read write access :=
      hr8.trans hn
    have h9:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 8 _ _ (.scalar (.branch 14))
      h8 rfl rfl (show (afterXStore t a b c 0 read write access).evalScalar geometry (coord t) profile O (.branch 14)=
        .ok (afterXJump t a b c 0 read write access) from rfl)
    have b9:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 9 hexit
      (by rw [h9];rfl)
    let d : ThreadData:=⟨a,b,c,0,read,write,.x access⟩
    have h10 : MachineState.run program geometry (coord t) profile (memory p) O 10=d.final t :=
      MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 9 _ _ (.scalar .exit)
        h9 rfl rfl (actual_exit _ t profile O)
    exact finish 10 d ⟨hread,hwrite,rfl,haccess⟩ ⟨ha,hb,hc,ho⟩ (by omega) h10
  · by_cases h1 : ticket=1
    · subst ticket
      have h9 : MachineState.run program geometry (coord t) profile (memory p) O 9=beforeJobY t a b c 1 read write := by
        change MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.tick program geometry (coord t) profile (memory p) O
              (MachineState.tick program geometry (coord t) profile (memory p) O
                (MachineState.tick program geometry (coord t) profile (memory p) O
                  (MachineState.run program geometry (coord t) profile (memory p) O 4)))))=_
        rw [h4]
        exact one_control_steps p profile t O a b c read write
      have b9:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 9 hexit
        (by rw [h9];rfl)
      obtain ⟨next,he,hr10⟩:=MachineState.run_unconditional_opcode_success_of_exit program geometry (coord t)
        profile (memory p) O steps 9 (.store (jobStore 2 5)) hexit b9 (by rw [h9];rfl) (by rw [h9];rfl)
      rw [h9] at he
      have hptr : (beforeJobY t a b c 1 read write).memoryPointer geometry (coord t) (jobStore 2 5).address=.ok c := by
        change Except.ok (c.setWidth 64+0)=_
        simp
      obtain ⟨access,haccess,hn⟩:=successful_store p _ next t 2 5 c 2 hptr rfl he
      have h10 : MachineState.run program geometry (coord t) profile (memory p) O 10=afterYStore t a b c 1 read write access :=
        hr10.trans hn
      have b10:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 10 hexit
        (by rw [h10];rfl)
      let d : ThreadData:=⟨a,b,c,1,read,write,.y access⟩
      have h11 : MachineState.run program geometry (coord t) profile (memory p) O 11=d.final t :=
        MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 10 _ _ (.scalar .exit)
          h10 rfl rfl (actual_exit _ t profile O)
      exact finish 11 d ⟨hread,hwrite,rfl,haccess⟩ ⟨ha,hb,hc,ho⟩ (by omega) h11
    · have h9 : MachineState.run program geometry (coord t) profile (memory p) O 9=beforeNoJobExit t a b c ticket read write := by
        change MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.tick program geometry (coord t) profile (memory p) O
              (MachineState.tick program geometry (coord t) profile (memory p) O
                (MachineState.tick program geometry (coord t) profile (memory p) O
                  (MachineState.run program geometry (coord t) profile (memory p) O 4)))))=_
        rw [h4]
        exact other_control_steps p profile t O a b c ticket read write h0 h1
      have b9:=MachineState.running_index_before_exit program geometry (coord t) profile (memory p) O steps 9 hexit
        (by rw [h9];rfl)
      let d : ThreadData:=⟨a,b,c,ticket,read,write,.noJob⟩
      have h10 : MachineState.run program geometry (coord t) profile (memory p) O 10=d.final t :=
        MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 9 _ _ (.scalar .exit)
          h9 rfl rfl (actual_exit _ t profile O)
      exact finish 10 d ⟨hread,hwrite,h0,h1⟩ ⟨ha,hb,hc,ho⟩ (by omega) h10


theorem final_events (d : ThreadData) (t : Tid) : (d.final t).events=d.events t := by
  cases ho : d.outcome <;> simp only [ThreadData.final,ThreadData.events,ThreadData.exitIndex,ho] <;> rfl


theorem coord_normal_form (tc : ThreadCoord geometry) : tc=coord tc.block.x := by
  change ThreadCoord ⟨⟨0,0⟩,⟨2,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩ at tc
  rcases tc with ⟨⟨tx,byy,bz⟩,⟨lx,ly,lz⟩⟩
  have hby : byy=0 := Subsingleton.elim _ _
  have hbz : bz=0 := Subsingleton.elim _ _
  have hlx : lx=0 := Subsingleton.elim _ _
  have hly : ly=0 := Subsingleton.elim _ _
  have hlz : lz=0 := Subsingleton.elim _ _
  subst byy;subst bz;subst lx;subst ly;subst lz
  rfl

#print axioms complete_run_has_atomic_prefix
#print axioms complete_run_normal_form
#print axioms final_events
end SimpleMegakernel.Unified

namespace SimpleMegakernel.Unified
open PTX.Model

theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3) (value : BitVec 64),op=parameterOperation t slot value) ∨
    (∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.answers (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      ((op=atomicOperation t d.read d.write ∧
          (e.toGraph rf co sc).event? id=some (atomicEvent t d.read d.write)) ∨
       (∃ access,d.outcome=.x access ∧ op=storeOperation t access ∧
          (e.toGraph rf co sc).event? id=some (storeEvent t 8 access)) ∨
       (∃ access,d.outcome=.y access ∧ op=storeOperation t access ∧
          (e.toGraph rf co sc).event? id=some (storeEvent t 10 access)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨tc,htc⟩:=(e.execution.event_mem event).mp hraw
      change ThreadCoord geometry at tc
      rw [coord_normal_form tc] at htc
      obtain ⟨d,hd,ha,hfinal⟩:=complete_run_normal_form p profile tc.block.x
        (e.execution.oracle (coord tc.block.x)) (e.execution.steps (coord tc.block.x)) (complete (coord tc.block.x))
      have hf : e.execution.finalState (coord tc.block.x)=d.final tc.block.x := hfinal
      change event ∈ (MachineState.run program geometry (coord tc.block.x) profile (memory p)
        (e.execution.oracle (coord tc.block.x)) (e.execution.steps (coord tc.block.x))).events at htc
      rw [hfinal] at htc
      rw [final_events d (show Tid from tc.block.x)] at htc
      simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at htc
      rcases htc with (hcore | hjob) | hexit
      · rcases hcore with hstart | hA | hB | hC | hatomic
        · subst event;cases hm
        · subst event;exact Or.inl ⟨tc.block.x,0,d.a,(Option.some.inj hm).symm⟩
        · subst event;exact Or.inl ⟨tc.block.x,1,d.b,(Option.some.inj hm).symm⟩
        · subst event;exact Or.inl ⟨tc.block.x,2,d.c,(Option.some.inj hm).symm⟩
        · subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
      · cases ho : d.outcome with
        | x access=>
          simp only [ho,List.mem_singleton] at hjob
          subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inr (Or.inl ⟨access,ho,(Option.some.inj hm).symm,rfl⟩)⟩)
        | y access=>
          simp only [ho,List.mem_singleton] at hjob
          subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inr (Or.inr ⟨access,ho,(Option.some.inj hm).symm,rfl⟩)⟩)
        | noJob=>simp [ho] at hjob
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

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (raw : BitVec 64) (word : Word) (access : MemoryAccess SymbolicByte),
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw ⟨4,by decide,integerBytes 4 word⟩ 4=.ok access ∧
      access.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · rcases hkind with ⟨rfl,_⟩ | ⟨job,ho,rfl,_⟩ | ⟨job,ho,rfl,_⟩
    · cases hw
      exact ⟨t,d.a,d.ticket+1,d.write,hd.2.1,hphysical⟩
    · cases hw
      have hjob:=hd.2.2
      rw [ho] at hjob
      exact ⟨t,d.b,1,access,hjob.2,hphysical⟩
    · cases hw
      have hjob:=hd.2.2
      rw [ho] at hjob
      exact ⟨t,d.c,2,access,hjob.2,hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨t,raw,word,access,hm,address,hvalue,hlayout⟩:=
    complete_write_global_access p profile initial e complete rf co sc id ⟨3,offset⟩ value hw
  have hshape:=actual_global4_shape p t raw word access hm
  have hc : access.footprint.contains address := by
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

theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary geometry.launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,kernel]
  exact List.mem_iff_getElem?.mp hmem

theorem complete_memory_proxy_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    op.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op h with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · rfl
  · rcases hkind with ⟨rfl,_⟩ | ⟨access,_,rfl,_⟩ | ⟨access,_,rfl,_⟩ <;> rfl
  · rfl

theorem complete_write_program_point (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData) (index : Nat),d.valid p t ∧ d.answers (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      (e.toGraph rf co sc).programPoint id=some ⟨thread t,index,0,0⟩ ∧ index<d.exitIndex := by
  obtain ⟨op,hm,access,hw,_⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · refine ⟨t,d,4,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,atomicEvent,Event.programPoint,EventOrigin.programPoint]
      · cases ho : d.outcome <;> simp [ThreadData.exitIndex,ho]
    · refine ⟨t,d,8,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]
      · simp [ThreadData.exitIndex,ho]
    · refine ⟨t,d,10,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]
      · simp [ThreadData.exitIndex,ho]
  · cases hw

theorem complete_exit_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (t : Tid) (d : ThreadData) (hfinal : e.execution.finalState (coord t)=d.final t) :
    ∃ id,(e.toGraph rf co sc).event? id=some (exitEvent t d.exitIndex) := by
  have ht : exitEvent t d.exitIndex ∈ e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte) (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨t,d,index,hd,ha,hfinal,hpoint,hbound⟩:=
    complete_write_program_point p profile initial e complete rf co sc write site.physical written hw
  obtain ⟨op,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  change g.memory? write=some op at hm
  have hproxy:=complete_memory_proxy_generic p profile initial e complete rf co sc write op hm
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hr : g.memory? read=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event_for_data p profile initial e rf co sc t d hfinal
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial e rf co sc
  have hwaddress : g.accessesAddress write address site.physical := ⟨hlayout,op,access,hm,Or.inr hwrite,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨thread t,index,0,0⟩,⟨thread t,d.exitIndex,0,0⟩,hpoint,?_,rfl,Or.inl hbound⟩
    simp [g,ExecutionGraph.programPoint,hexit,exitEvent,Event.programPoint,EventOrigin.programPoint]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨thread t,d.exitIndex,0,0⟩,geometry.launch,hexit,hfinish,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch geometry (coord t)⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨op,hm,hproxy⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)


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
    (hm : (g).memory? id=some (parameterOperation t slot value)) :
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
    ⟨t,slot,value,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial e complete rf co sc barriers mbarriers id t slot value hm)
  · right
    rcases hkind with ⟨rfl,_⟩ | ⟨job,ho,rfl,_⟩ | ⟨job,ho,rfl,_⟩
    · have hR:=actual_global4_shape p t d.a d.ticket d.read hd.1
      have hW:=actual_global4_shape p t d.a (d.ticket+1) d.write hd.2.1
      have hoverlap:=MachineState.makeMemoryAccess_same_interval (memory p) (thread t) .global d.a
        ⟨4,by decide,integerBytes 4 d.ticket⟩ ⟨4,by decide,integerBytes 4 (d.ticket+1)⟩ 4 d.read d.write rfl hd.1 hd.2.1
      constructor
      · simp [atomicOperation,MemoryOperation.wellFormed,MemoryOperation.isRMW,MemoryAttributes.wellFormed,hoverlap]
      · intro access h
        rcases h with hr | hw
        · have heq:=Option.some.inj hr
          subst access
          exact ⟨hR.2.1,hR.2.2⟩
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hW.2.1,hW.2.2⟩
    · have hjob:=hd.2.2
      rw [ho] at hjob
      have hshape:=actual_global4_shape p t d.b 1 job hjob.2
      constructor
      · simp [storeOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hshape.2.1,hshape.2.2⟩
    · have hjob:=hd.2.2
      rw [ho] at hjob
      have hshape:=actual_global4_shape p t d.c 2 job hjob.2
      constructor
      · simp [storeOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hshape.2.1,hshape.2.2⟩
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

theorem pre_parameter_slot (p : Params) (initial : InitialMemory)
    (pre : Pre p initial) (slot : Fin 3) (i : Fin 8) :
    initial ⟨3,8*slot.val+i.val⟩=integerBytes 8 (parameterPointer p slot.val) i := by
  fin_cases slot
  · simpa [parameterPointer,Params.base,allocation] using pre.parameterBytes .counter i
  · simpa [parameterPointer,Params.base,allocation] using pre.parameterBytes .x i
  · simpa [parameterPointer,Params.base,allocation] using pre.parameterBytes .y i

theorem consistent_parameter_oracle (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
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
    exact hv.trans (pre_parameter_slot p initial pre slot i)
  simpa [hvalue] using ho


theorem cell_byte_address (p : Params) (cell : Cell) (value : Word) (bound : p.base cell+4 ≤ 2^64) (i : Fin 4) :
    (cellAccess p cell value bound).footprint.byteAt i=⟨.global 0,BitVec.ofNat 64 (p.base cell+i.val)⟩ := by
  simp only [cellAccess,Footprint.byteAt,cellAddress_nat p cell bound]

theorem pre_cell_layout (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (cell : Cell) (delta : Nat) (hdelta : delta<4) :
    (memory p).layout ⟨.global 0,BitVec.ofNat 64 (p.base cell+delta)⟩=some ⟨allocation cell,delta⟩ := by
  have hn:=pre.noWrap cell
  have hmod : (p.base cell+delta)%18446744073709551616=p.base cell+delta := Nat.mod_eq_of_lt (by omega)
  have hmem : p.base cell ≤ p.base cell+delta ∧ p.base cell+delta<p.base cell+4 := by omega
  have hother : ∀ other,other≠cell → ¬(p.base other ≤ p.base cell+delta ∧ p.base cell+delta<p.base other+4) := by
    intro other hne hbad
    have hd:=pre.disjoint other cell hne
    rcases hd with hd | hd <;> omega
  cases cell with
  | counter=>
    simp only [Params.base] at hmod hmem
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | x=>
    have hnot:=hother .counter (by decide)
    simp only [Params.base] at hmod hmem hnot
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem,hnot]
  | y=>
    have hnota:=hother .counter (by decide)
    have hnotb:=hother .x (by decide)
    simp only [Params.base] at hmod hmem hnota hnotb
    simp [memory,Params.base,allocation,BitVec.toNat_ofNat,hmod,hmem,hnota,hnotb]

theorem cell_byte_resolves (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (cell : Cell) (value : Word) (i : Fin 4) :
    (memory p).layout ((cellAccess p cell value (pre.noWrap cell)).footprint.byteAt i)=some ⟨allocation cell,i.val⟩ := by
  rw [cell_byte_address]
  exact pre_cell_layout p initial pre cell i.val i.isLt

theorem cell_access_valid (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (cell : Cell) (t : Tid) (value : Word) :
    MachineState.makeMemoryAccess (memory p) (thread t) .global (BitVec.ofNat 64 (p.base cell))
      ⟨4,by decide,integerBytes 4 value⟩ 4=.ok (cellAccess p cell value (pre.noWrap cell)) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) (thread t) .global (cellAddress p cell) _ 4
    ⟨.global 0,cellAddress p cell⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      thread,geometry,coord,LaunchGeometry.threadId]
  · decide
  · rw [cellAddress_nat p cell (pre.noWrap cell)]
    exact pre.aligned cell
  · rw [cellAddress_nat p cell (pre.noWrap cell)]
    exact pre.aligned cell
  · intro i
    have hi : i.val<4 := i.isLt
    have hn:=pre.noWrap cell
    have hmod : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,Footprint.byteAt,cellAddress_nat p cell (pre.noWrap cell),
      thread,geometry,coord,LaunchGeometry.threadId,BitVec.add_def,hmod]
  · intro i
    change ((memory p).layout ((cellAccess p cell value (pre.noWrap cell)).footprint.byteAt i)).isSome=true
    rw [cell_byte_resolves p initial pre cell value i]
    rfl

theorem consistent_thread_pointers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (answers : d.answers (e.execution.oracle (coord t))) :
    d.a=BitVec.ofNat 64 p.counter ∧ d.b=BitVec.ofNat 64 p.x ∧ d.c=BitVec.ofNat 64 p.y := by
  have ha:=consistent_parameter_oracle p profile initial pre e consistent complete t 0
  have hb:=consistent_parameter_oracle p profile initial pre e consistent complete t 1
  have hc:=consistent_parameter_oracle p profile initial pre e consistent complete t 2
  refine ⟨?_,?_,?_⟩
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.1.symm.trans ha
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.2.1.symm.trans hb
  · simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq,parameterPointer] using answers.2.2.1.symm.trans hc

theorem consistent_thread_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.answers (e.execution.oracle (coord t))) :
    d.read=cellAccess p .counter d.ticket (pre.noWrap .counter) ∧
    d.write=cellAccess p .counter (d.ticket+1) (pre.noWrap .counter) ∧
    (match d.outcome with
      | .x access=>access=cellAccess p .x 1 (pre.noWrap .x)
      | .y access=>access=cellAccess p .y 2 (pre.noWrap .y)
      | .noJob=>True) := by
  obtain ⟨ha,hb,hc⟩:=consistent_thread_pointers p profile initial pre e consistent complete t d answers
  obtain ⟨hread,hwrite,hjob⟩:=valid
  rw [ha] at hread hwrite
  refine ⟨Except.ok.inj (hread.symm.trans (cell_access_valid p initial pre .counter t d.ticket)),
    Except.ok.inj (hwrite.symm.trans (cell_access_valid p initial pre .counter t (d.ticket+1))),?_⟩
  cases ho : d.outcome with
  | x access=>
    rw [ho] at hjob
    change access=cellAccess p .x 1 (pre.noWrap .x)
    rw [hb] at hjob
    exact Except.ok.inj (hjob.2.symm.trans (cell_access_valid p initial pre .x t 1))
  | y access=>
    rw [ho] at hjob
    change access=cellAccess p .y 2 (pre.noWrap .y)
    rw [hc] at hjob
    exact Except.ok.inj (hjob.2.symm.trans (cell_access_valid p initial pre .y t 2))
  | noJob=>trivial


theorem complete_counter_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ (ticket : Word) (id : Nat),e.execution.oracle (coord t) 3=.scalar (.bits 32 ticket) ∧
      (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t ticket) ∧
      (∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.reads id ⟨0,i.val⟩ (integerBytes 4 ticket i)) ∧
      (∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨0,i.val⟩ (integerBytes 4 (ticket+1) i)) := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  obtain ⟨hr,hw,_⟩:=consistent_thread_accesses p profile initial pre e consistent complete t d hd ha
  have hmem : counterEvent p initial pre t d.ticket ∈ e.execution.threadEvents (coord t) := by
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    unfold counterEvent
    rw [←hr,←hw]
    simp [ThreadData.events]
  have hevent:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨d.ticket,id,ha.2.2.2,hid,?_,?_⟩
  · intro i
    refine ⟨atomicOperation t (cellAccess p .counter d.ticket (pre.noWrap .counter))
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)),?_,
      cellAccess p .counter d.ticket (pre.noWrap .counter),rfl,
      (cellAccess p .counter d.ticket (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter d.ticket (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre .counter d.ticket i⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl
  · intro i
    refine ⟨atomicOperation t (cellAccess p .counter d.ticket (pre.noWrap .counter))
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)),?_,
      cellAccess p .counter (d.ticket+1) (pre.noWrap .counter),rfl,
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre .counter (d.ticket+1) i⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl

theorem counter_events_strong (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (g : ExecutionGraph SymbolicByte) (tx ty : Tid) (vx vy : Word) (x y : Nat)
    (hx : g.event? x=some (counterEvent p initial pre tx vx))
    (hy : g.event? y=some (counterEvent p initial pre ty vy)) : g.toByteGraph.strong g.po x y := by
  let mx:=atomicOperation tx (cellAccess p .counter vx (pre.noWrap .counter))
    (cellAccess p .counter (vx+1) (pre.noWrap .counter))
  let my:=atomicOperation ty (cellAccess p .counter vy (pre.noWrap .counter))
    (cellAccess p .counter (vy+1) (pre.noWrap .counter))
  refine ⟨mx,my,?_,?_,?_,rfl,?_⟩
  · simp [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,hx,counterEvent,atomicEvent,Event.memory?,mx]
  · simp [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,hy,counterEvent,atomicEvent,Event.memory?,my]
  · refine Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,?_,?_⟩)
    · change (thread tx).cta.cluster.device=(thread ty).cta.cluster.device
      rfl
    · change (thread ty).cta.cluster.device=(thread tx).cta.cluster.device
      rfl
  · intro first last hfirst hlast
    rcases hfirst with hr | hw <;> rcases hlast with hr2 | hw2
    all_goals first
      | have ha:=Option.some.inj hr
        have hb:=Option.some.inj hr2
        subst first;subst last
        exact ⟨rfl,rfl,rfl⟩
      | have ha:=Option.some.inj hr
        have hb:=Option.some.inj hw2
        subst first;subst last
        exact ⟨rfl,rfl,rfl⟩
      | have ha:=Option.some.inj hw
        have hb:=Option.some.inj hr2
        subst first;subst last
        exact ⟨rfl,rfl,rfl⟩
      | have ha:=Option.some.inj hw
        have hb:=Option.some.inj hw2
        subst first;subst last
        exact ⟨rfl,rfl,rfl⟩

theorem thread_injective : Function.Injective thread := by
  intro t u h
  have hc:=LaunchGeometry.threadId_injective geometry h
  exact congrArg (fun tc=>tc.block.x) hc

theorem counter_event_ids_distinct (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (g : ExecutionGraph SymbolicByte) (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : g.event? x=some (counterEvent p initial pre tx vx))
    (hy : g.event? y=some (counterEvent p initial pre ty vy)) : x≠y := by
  intro heq
  subst y
  have he:=Option.some.inj (hx.symm.trans hy)
  have ht:=congrArg (fun event : Event SymbolicByte=>event.origin.participant) he
  have hthreads : thread tx=thread ty := Participant.gpuThread.inj ht
  exact hne (thread_injective hthreads)

theorem cell_physical_index (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (cell : Cell) (word : Word) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (cellAccess p cell word (pre.noWrap cell)).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 4,byte=⟨allocation cell,i.val⟩ ∧ value=integerBytes 4 word i := by
  obtain ⟨i,hlayout,hvalue⟩:=MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mp h
  rw [cell_byte_resolves p initial pre cell word i] at hlayout
  exact ⟨i,(Option.some.inj hlayout).symm,hvalue.symm⟩

theorem consistent_counter_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (i : Fin 4) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id ⟨0,i.val⟩ value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.answers (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t d.ticket) ∧
      value=integerBytes 4 (d.ticket+1) i := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout ⟨0,i.val⟩ value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · obtain ⟨hread,hwrite,hjob⟩:=consistent_thread_accesses p profile initial pre e consistent complete t d hd ha
    rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · have heq:=Option.some.inj hw
      rw [←heq,hwrite] at hphysical
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre .counter (d.ticket+1) ⟨0,i.val⟩ value hphysical
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      rw [hread,hwrite] at he
      exact ⟨t,d,hd,ha,hf,he,hvalue⟩
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre .x 1 ⟨0,i.val⟩ value hphysical
      have hbad : (0 : Nat)=1 := congrArg PhysicalByte.allocation hbyte
      cases hbad
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre .y 2 ⟨0,i.val⟩ value hphysical
      have hbad : (0 : Nat)=2 := congrArg PhysicalByte.allocation hbyte
      cases hbad
  · cases hw

theorem consistent_counter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (t : Tid) (ticket : Word) (id : Nat)
    (he : (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t ticket)) (i : Fin 4) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨0,i.val⟩ := by
  rintro (⟨write,value,hw,hrace,_⟩ | ⟨write,last,value,lastValue,hw,hl,hrace,_⟩)
  · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre e consistent complete rf co sc write i value hw
    obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
    exact hnotstrong (counter_events_strong p initial pre _ t tw ticket dw.ticket id write he hew)
  · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre e consistent complete rf co sc write i value hw
    obtain ⟨tl,dl,_,_,_,hel,_⟩:=consistent_counter_write p profile initial pre e consistent complete rf co sc last i lastValue hl
    obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
    exact hnotstrong (counter_events_strong p initial pre _ tw tl dw.ticket dl.ticket write last hew hel)


theorem counter_write_value (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (g : ExecutionGraph SymbolicByte) (layout : g.layout=(memory p).layout)
    (t : Tid) (ticket : Word) (id : Nat) (he : g.event? id=some (counterEvent p initial pre t ticket))
    (i : Fin 4) (value : SymbolicByte) (h : g.toByteGraph.writes id ⟨0,i.val⟩ value) :
    value=integerBytes 4 (ticket+1) i := by
  let op:=atomicOperation t (cellAccess p .counter ticket (pre.noWrap .counter))
    (cellAccess p .counter (ticket+1) (pre.noWrap .counter))
  have hm : g.memory? id=some op := by
    simp [ExecutionGraph.memory?,he,counterEvent,atomicEvent,Event.memory?,op]
  obtain ⟨actual,ha,access,hw,hphysical⟩:=h
  change g.memory? id=some actual at ha
  have heq:=Option.some.inj (ha.symm.trans hm)
  subst actual
  have heq:=Option.some.inj hw
  subst access
  change (cellAccess p .counter (ticket+1) (pre.noWrap .counter)).atPhysical g.layout ⟨0,i.val⟩ value at hphysical
  rw [layout] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre .counter (ticket+1) ⟨0,i.val⟩ value hphysical
  have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
  subst j
  exact hvalue

theorem counter_event_same_thread_id (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (g : ExecutionGraph SymbolicByte) (unique : g.uniqueProgramPoints)
    (t : Tid) (vx vy : Word) (x y : Nat)
    (hx : g.event? x=some (counterEvent p initial pre t vx))
    (hy : g.event? y=some (counterEvent p initial pre t vy)) : x=y := by
  apply unique x y ⟨thread t,4,0,0⟩
  · simp [ExecutionGraph.programPoint,hx,counterEvent,atomicEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,hy,counterEvent,atomicEvent,Event.programPoint,EventOrigin.programPoint]

theorem counter_source_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (i : Fin 4) (source : WriteSource) (hs : (w.graph e).toByteGraph.sourceExists ⟨0,i.val⟩ source) :
    source=.initial ∨ source=.event x ∨ source=.event y := by
  cases source with
  | initial=>exact Or.inl rfl
  | event id=>
    obtain ⟨value,hwrite⟩:=hs
    change (w.graph e).toByteGraph.writes id ⟨0,i.val⟩ value at hwrite
    obtain ⟨t,d,hd,ha,hf,he,_⟩:=consistent_counter_write p profile initial pre e consistent complete w.rf w.co w.sc
      id i value hwrite
    have ht : t=tx ∨ t=ty := by
      fin_cases t <;> fin_cases tx <;> fin_cases ty <;> simp_all
    rcases ht with rfl | rfl
    · exact Or.inr (Or.inl (congrArg WriteSource.event
        (counter_event_same_thread_id p initial pre _ hw.programPoints t d.ticket vx id x he hx)))
    · exact Or.inr (Or.inr (congrArg WriteSource.event
        (counter_event_same_thread_id p initial pre _ hw.programPoints t d.ticket vy id y he hy)))


theorem counter_event_rmw (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (g : ExecutionGraph SymbolicByte) (t : Tid) (ticket : Word) (id : Nat)
    (he : g.event? id=some (counterEvent p initial pre t ticket)) : g.toByteGraph.rmw id := by
  refine ⟨atomicOperation t (cellAccess p .counter ticket (pre.noWrap .counter))
    (cellAccess p .counter (ticket+1) (pre.noWrap .counter)),?_,Or.inl rfl,_,_,rfl,rfl,⟨rfl,rfl,rfl⟩⟩
  simp [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,he,counterEvent,atomicEvent,Event.memory?]

theorem tickets_of_co (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (rx : ∀ i : Fin 4,(w.graph e).toByteGraph.reads x ⟨0,i.val⟩ (integerBytes 4 vx i))
    (ry : ∀ i : Fin 4,(w.graph e).toByteGraph.reads y ⟨0,i.val⟩ (integerBytes 4 vy i))
    (wx : ∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 (vx+1) i))
    (wy : ∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 (vy+1) i))
    (co : (w.graph e).co ⟨0,0⟩ (.event x) (.event y)) : vx=0 ∧ vy=1 := by
  let g:=w.graph e
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  have sxx:=counter_events_strong p initial pre g tx tx vx vx x x hx hx
  have syy:=counter_events_strong p initial pre g ty ty vy vy y y hy hy
  have sxy:=counter_events_strong p initial pre g tx ty vx vy x y hx hy
  have syx:=counter_events_strong p initial pre g ty tx vy vx y x hy hx
  have noSelfX:=ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation x sxx
  have noSelfY:=ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation y syy
  have noBack : ∀ i : Fin 4,¬g.rf ⟨0,i.val⟩ (.event y) x := by
    intro i hrf
    exact ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po laws.scPerLocation x y sxy syx
      ⟨⟨0,0⟩,Or.inr (Or.inl co)⟩ ⟨⟨0,i.val⟩,Or.inl hrf⟩
  have hxzero : vx=0 := by
    apply integerBytes_injective 4
    intro i
    have hu:=consistent_counter_untainted p profile initial pre e consistent complete w.rf w.co w.sc (w.cause e) tx vx x hx i
    obtain ⟨source,hs,hrf,_⟩:=laws.sources x ⟨0,i.val⟩ ⟨_,rx i⟩ hu
    rcases counter_source_cases p profile initial pre e consistent complete w hw tx ty vx vy x y hne hx hy i source hs with
      rfl | rfl | rfl
    · have hv:=laws.values x ⟨0,i.val⟩ .initial (integerBytes 4 vx i) (rx i) hu hrf
      exact hv.symm.trans (pre.counterZero i)
    · exact False.elim (noSelfX ⟨0,i.val⟩ hrf)
    · exact False.elim (noBack i hrf)
  have noInitialY : ∀ i : Fin 4,¬g.rf ⟨0,i.val⟩ .initial y := by
    intro i
    exact laws.rmw y x ⟨0,0⟩ ⟨0,i.val⟩ .initial
      (counter_event_rmw p initial pre g ty vy y hy) syx ⟨_,wy 0⟩ ⟨_,wx 0⟩ co ⟨_,wx i⟩
      (laws.coherenceStructure.2.2.2 ⟨0,i.val⟩ x (integerBytes 4 (vx+1) i) (wx i))
  have hyone : vy=1 := by
    apply integerBytes_injective 4
    intro i
    have hu:=consistent_counter_untainted p profile initial pre e consistent complete w.rf w.co w.sc (w.cause e) ty vy y hy i
    obtain ⟨source,hs,hrf,_⟩:=laws.sources y ⟨0,i.val⟩ ⟨_,ry i⟩ hu
    rcases counter_source_cases p profile initial pre e consistent complete w hw tx ty vx vy x y hne hx hy i source hs with
      rfl | rfl | rfl
    · exact False.elim (noInitialY i hrf)
    · have hv:=laws.values y ⟨0,i.val⟩ (.event x) (integerBytes 4 vy i) (ry i) hu hrf
      have hv:=counter_write_value p initial pre g rfl tx vx x hx i (integerBytes 4 vy i) hv
      rw [hxzero] at hv
      exact hv
    · exact False.elim (noSelfY ⟨0,i.val⟩ hrf)
  exact ⟨hxzero,hyone⟩

#print axioms counter_source_cases
#print axioms tickets_of_co
end SimpleMegakernel.Unified

namespace SimpleMegakernel.Unified
open PTX.Model

/-- Atomic ordering is selected by the common byte graph, never by CTA number. -/
theorem consistent_ticket_pair (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete) :
    (e.execution.oracle (coord 0) 3=.scalar (.bits 32 (0 : Word)) ∧
      e.execution.oracle (coord 1) 3=.scalar (.bits 32 (1 : Word))) ∨
    (e.execution.oracle (coord 0) 3=.scalar (.bits 32 (1 : Word)) ∧
      e.execution.oracle (coord 1) 3=.scalar (.bits 32 (0 : Word))) := by
  obtain ⟨w,hw⟩:=Consistent.witness consistent
  obtain ⟨vx,x,hox,hx,rx,wx⟩:=complete_counter_event p profile initial pre e consistent complete w.rf w.co w.sc 0
  obtain ⟨vy,y,hoy,hy,ry,wy⟩:=complete_counter_event p profile initial pre e consistent complete w.rf w.co w.sc 1
  have hne : (0 : Tid)≠1 := by decide
  have hid:=counter_event_ids_distinct p initial pre (w.graph e) 0 1 vx vy x y hne hx hy
  have strong:=counter_events_strong p initial pre (w.graph e) 0 1 vx vy x y hx hy
  have noMixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  rcases laws.coherenceComparability ⟨0,0⟩ x y (integerBytes 4 (vx+1) 0) (integerBytes 4 (vy+1) 0)
      hid (wx 0) (wy 0) strong with hxy | hyx
  · obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre e consistent complete w hw 0 1 vx vy x y hne hx hy rx ry wx wy hxy
    exact Or.inl ⟨hox,hoy⟩
  · obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre e consistent complete w hw 1 0 vy vx y x
      (Ne.symm hne) hy hx ry rx wy wx hyx
    exact Or.inr ⟨hox,hoy⟩

theorem counter_co_all_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (wx : ∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 (vx+1) i))
    (wy : ∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 (vy+1) i))
    (co : (w.graph e).co ⟨0,0⟩ (.event x) (.event y)) :
    ∀ i : Fin 4,(w.graph e).co ⟨0,i.val⟩ (.event x) (.event y) := by
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers)
  have sxy:=counter_events_strong p initial pre g tx ty vx vy x y hx hy
  have syx:=counter_events_strong p initial pre g ty tx vy vx y x hy hx
  have hid:=counter_event_ids_distinct p initial pre g tx ty vx vy x y hne hx hy
  intro i
  rcases laws.coherenceComparability ⟨0,i.val⟩ x y _ _ hid (wx i) (wy i) sxy with hxy | hyx
  · exact hxy
  · exact False.elim (ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po
      laws.scPerLocation x y sxy syx ⟨⟨0,0⟩,Or.inr (Or.inl co)⟩ ⟨⟨0,i.val⟩,Or.inr (Or.inl hyx)⟩)


theorem consistent_counter_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w) :
    ∃ (first last : Tid) (x y : Nat),first≠last ∧
      (w.graph e).event? x=some (counterEvent p initial pre first 0) ∧
      (w.graph e).event? y=some (counterEvent p initial pre last 1) ∧
      (∀ i : Fin 4,(w.graph e).co ⟨0,i.val⟩ (.event x) (.event y)) ∧
      (∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 1 i)) ∧
      (∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 2 i)) := by
  obtain ⟨vx,x,_,hx,rx,wx⟩:=complete_counter_event p profile initial pre e consistent complete w.rf w.co w.sc 0
  obtain ⟨vy,y,_,hy,ry,wy⟩:=complete_counter_event p profile initial pre e consistent complete w.rf w.co w.sc 1
  have hne : (0 : Tid)≠1 := by decide
  have hid:=counter_event_ids_distinct p initial pre (w.graph e) 0 1 vx vy x y hne hx hy
  have strong:=counter_events_strong p initial pre (w.graph e) 0 1 vx vy x y hx hy
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers)
  rcases laws.coherenceComparability ⟨0,0⟩ x y _ _ hid (wx 0) (wy 0) strong with hxy | hyx
  · have all:=counter_co_all_bytes p profile initial pre e consistent complete w hw 0 1 vx vy x y hne hx hy wx wy hxy
    obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre e consistent complete w hw 0 1 vx vy x y hne hx hy rx ry wx wy hxy
    exact ⟨0,1,x,y,hne,hx,hy,all,wx,wy⟩
  · have all:=counter_co_all_bytes p profile initial pre e consistent complete w hw 1 0 vy vx y x (Ne.symm hne) hy hx wy wx hyx
    obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre e consistent complete w hw 1 0 vy vx y x (Ne.symm hne) hy hx ry rx wy wx hyx
    exact ⟨1,0,y,x,Ne.symm hne,hy,hx,all,wy,wx⟩

theorem cell_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (i : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨allocation cell,i.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩) := by
  have hlayout:=pre_cell_layout p initial pre cell i.val i.isLt
  have hcover:=e.domain.covers 0 (BitVec.ofNat 64 (p.base cell+i.val)) ⟨allocation cell,i.val⟩ hlayout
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
  · change access.atPhysical (memory p).layout ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩)
    change access.atPhysical (memory p).layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_counter_final (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete) (i : Fin 4) :
    e.observe ⟨0,i.val⟩=integerBytes 4 2 i := by
  obtain ⟨w,hw⟩:=consistent.witness
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers)
  obtain ⟨first,last,x,y,hne,hx,hy,hco,wx,wy⟩:=consistent_counter_order p profile initial pre e consistent complete w hw
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=cell_observer_read p profile initial pre e w.rf w.co w.sc .counter i
  have hfree:=observer_operation_no_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬g.toByteGraph.tainted g.po (w.cause e) read ⟨0,i.val⟩ := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,latest,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre e consistent complete w.rf w.co w.sc other i written ho
      obtain ⟨tl,dl,_,_,_,hel,_⟩:=consistent_counter_write p profile initial pre e consistent complete w.rf w.co w.sc latest i lastValue hl
      obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
      exact hnotstrong (counter_events_strong p initial pre g tw tl dw.ticket dl.ticket other latest hew hel)
  have hvis : (w.cause e) ⟨0,i.val⟩ y read := by
    have hws : g.toByteGraph.writes y site.physical (integerBytes 4 2 i) := by simpa only [hphysical,allocation] using wy i
    have hv:=write_cause_to_observer p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
      read y site hs hreadEvent (integerBytes 4 2 i) hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers ⟨0,i.val⟩ y read
    simpa only [hphysical,allocation] using hv
  have hlatest : ∀ source,g.toByteGraph.sourceExists ⟨0,i.val⟩ source →
      source=.event y ∨ g.co ⟨0,i.val⟩ source (.event y) := by
    intro source hsource
    rcases counter_source_cases p profile initial pre e consistent complete w hw first last 0 1 x y hne hx hy i source hsource with
      rfl | rfl | rfl
    · exact Or.inr (laws.coherenceStructure.2.2.2 ⟨0,i.val⟩ y _ (wy i))
    · exact Or.inr (hco i)
    · exact Or.inl rfl
  have hv:=ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read y ⟨0,i.val⟩ (e.observed ⟨0,i.val⟩)
    (integerBytes 4 2 i) hread huntainted (wy i)
    (fun value h=>counter_write_value p initial pre g rfl last 1 y hy i value h) hvis hlatest
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.counter+i.val)) ⟨0,i.val⟩
    (pre_cell_layout p initial pre .counter i.val i.isLt)).trans hv

#print axioms consistent_ticket_pair
#print axioms counter_co_all_bytes
#print axioms consistent_counter_order
#print axioms cell_observer_read
#print axioms consistent_counter_final

theorem consistent_equal_ticket_thread (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (t u : Tid) (ticket : Word)
    (ht : e.execution.oracle (coord t) 3=.scalar (.bits 32 ticket))
    (hu : e.execution.oracle (coord u) 3=.scalar (.bits 32 ticket)) : t=u := by
  rcases consistent_ticket_pair p profile initial pre e consistent complete with ⟨h0,h1⟩ | ⟨h0,h1⟩
  all_goals fin_cases t <;> fin_cases u <;>
    simp_all [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq]
  all_goals
    have hbad:=congrArg BitVec.toNat (ht.trans hu.symm)
    norm_num at hbad

theorem consistent_job_ticket_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) :
    ∃ t : Tid,e.execution.oracle (coord t) 3=.scalar (.bits 32 (jobTicket cell)) := by
  rcases consistent_ticket_pair p profile initial pre e consistent complete with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rcases hc with rfl | rfl
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
  · rcases hc with rfl | rfl
    · exact ⟨1,h1⟩
    · exact ⟨0,h0⟩

theorem consistent_job_outcome (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (t : Tid) (d : ThreadData) (hd : d.valid p t)
    (ha : d.answers (e.execution.oracle (coord t))) (cell : Cell) (hc : cell=.x ∨ cell=.y)
    (ticket : d.ticket=jobTicket cell) :
    d.outcome=jobOutcome cell (cellAccess p cell (jobValue cell) (pre.noWrap cell)) := by
  have haccess:=consistent_thread_accesses p profile initial pre e consistent complete t d hd ha
  have hvalid:=hd.2.2
  rcases hc with rfl | rfl
  · change d.ticket=0 at ticket
    cases ho : d.outcome with
    | x access=>
      rw [ho] at haccess
      change JobOutcome.x access=JobOutcome.x (cellAccess p .x 1 (pre.noWrap .x))
      exact congrArg JobOutcome.x haccess.2.2
    | y access=>
      rw [ho] at hvalid
      have bad : (0 : Word)=1 := ticket.symm.trans hvalid.1
      exact False.elim ((by decide : (0 : Word)≠1) bad)
    | noJob=>
      rw [ho] at hvalid
      exact False.elim (hvalid.1 ticket)
  · change d.ticket=1 at ticket
    cases ho : d.outcome with
    | x access=>
      rw [ho] at hvalid
      have bad : (1 : Word)=0 := ticket.symm.trans hvalid.1
      exact False.elim ((by decide : (1 : Word)≠0) bad)
    | y access=>
      rw [ho] at haccess
      change JobOutcome.y access=JobOutcome.y (cellAccess p .y 2 (pre.noWrap .y))
      exact congrArg JobOutcome.y haccess.2.2
    | noJob=>
      rw [ho] at hvalid
      exact False.elim (hvalid.2 ticket)

theorem consistent_job_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) :
    ∃ (t : Tid) (id : Nat),e.execution.oracle (coord t) 3=.scalar (.bits 32 (jobTicket cell)) ∧
      (e.toGraph rf co sc).event? id=some (storeEvent t (jobIndex cell)
        (cellAccess p cell (jobValue cell) (pre.noWrap cell))) ∧
      ∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation cell,i.val⟩ (integerBytes 4 (jobValue cell) i) := by
  obtain ⟨t,ht⟩:=consistent_job_ticket_exists p profile initial pre e consistent complete cell hc
  obtain ⟨d,hd,ha,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) (complete (coord t))
  have ticket : d.ticket=jobTicket cell := by
    simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq] using ha.2.2.2.symm.trans ht
  have outcome:=consistent_job_outcome p profile initial pre e consistent complete t d hd ha cell hc ticket
  have hmem : storeEvent t (jobIndex cell) (cellAccess p cell (jobValue cell) (pre.noWrap cell)) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    rcases hc with rfl | rfl <;> simp [ThreadData.events,outcome,jobOutcome,jobIndex]
  have hevent:=raw_event_in_observed p profile initial e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨t,id,ht,hid,?_⟩
  intro i
  refine ⟨storeOperation t (cellAccess p cell (jobValue cell) (pre.noWrap cell)),?_,
    cellAccess p cell (jobValue cell) (pre.noWrap cell),rfl,
    (cellAccess p cell (jobValue cell) (pre.noWrap cell)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (cellAccess p cell (jobValue cell) (pre.noWrap cell)) i,cell_byte_resolves p initial pre cell (jobValue cell) i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl

#print axioms consistent_equal_ticket_thread
#print axioms consistent_job_ticket_exists
#print axioms consistent_job_outcome
#print axioms consistent_job_event


theorem allocation_injective : Function.Injective allocation := by
  intro x y h
  cases x <;> cases y <;> simp_all [allocation]

theorem consistent_job_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (id : Nat) (i : Fin 4) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id ⟨allocation cell,i.val⟩ value) :
    ∃ t : Tid,e.execution.oracle (coord t) 3=.scalar (.bits 32 (jobTicket cell)) ∧
      (e.toGraph rf co sc).event? id=some (storeEvent t (jobIndex cell)
        (cellAccess p cell (jobValue cell) (pre.noWrap cell))) ∧
      value=integerBytes 4 (jobValue cell) i := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout ⟨allocation cell,i.val⟩ value at hphysical
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · obtain ⟨hread,hwrite,hjob⟩:=consistent_thread_accesses p profile initial pre e consistent complete t d hd ha
    rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · have heq:=Option.some.inj hw
      rw [←heq,hwrite] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre .counter (d.ticket+1) _ value hphysical
      have bad:=congrArg PhysicalByte.allocation hbyte
      rcases hc with rfl | rfl <;> simp [allocation] at bad
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical he
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre .x 1 _ value hphysical
      have hcell : cell=.x := allocation_injective (congrArg PhysicalByte.allocation hbyte)
      subst cell
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      have hvalid:=hd.2.2
      rw [ho] at hvalid
      refine ⟨t,?_,he,hvalue⟩
      change e.execution.oracle (coord t) 3=.scalar (.bits 32 (0 : Word))
      rw [←hvalid.1]
      exact ha.2.2.2
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical he
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre .y 2 _ value hphysical
      have hcell : cell=.y := allocation_injective (congrArg PhysicalByte.allocation hbyte)
      subst cell
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      have hvalid:=hd.2.2
      rw [ho] at hvalid
      refine ⟨t,?_,he,hvalue⟩
      change e.execution.oracle (coord t) 3=.scalar (.bits 32 (1 : Word))
      rw [←hvalid.1]
      exact ha.2.2.2
  · cases hw

theorem consistent_job_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (t : Tid) (write : Nat)
    (ticket : e.execution.oracle (coord t) 3=.scalar (.bits 32 (jobTicket cell)))
    (he : (w.graph e).event? write=some (storeEvent t (jobIndex cell)
      (cellAccess p cell (jobValue cell) (pre.noWrap cell))))
    (i : Fin 4) (other : Nat) (value : SymbolicByte)
    (h : (w.graph e).toByteGraph.writes other ⟨allocation cell,i.val⟩ value) :
    other=write ∧ value=integerBytes 4 (jobValue cell) i := by
  obtain ⟨u,hu,heo,hvalue⟩:=consistent_job_write p profile initial pre e consistent complete w.rf w.co w.sc cell hc other i value h
  change (w.graph e).event? other=some (storeEvent u (jobIndex cell)
    (cellAccess p cell (jobValue cell) (pre.noWrap cell))) at heo
  have hut:=consistent_equal_ticket_thread p profile initial pre e consistent complete u t (jobTicket cell) hu ticket
  subst u
  refine ⟨?_,hvalue⟩
  apply hw.programPoints other write ⟨thread t,jobIndex cell,0,0⟩
  · simp [ExecutionGraph.programPoint,heo,storeEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]

theorem consistent_job_final (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (i : Fin 4) :
    e.observe ⟨allocation cell,i.val⟩=integerBytes 4 (jobValue cell) i := by
  obtain ⟨w,hw⟩:=consistent.witness
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers)
  obtain ⟨t,write,ticket,he,hbytes⟩:=consistent_job_event p profile initial pre e consistent complete w.rf w.co w.sc cell hc
  have unique:=consistent_job_write_unique p profile initial pre e consistent complete w hw cell hc t write ticket he i
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=cell_observer_read p profile initial pre e w.rf w.co w.sc cell i
  have hfree:=observer_operation_no_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬g.toByteGraph.tainted g.po (w.cause e) read ⟨allocation cell,i.val⟩ := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq:other=last := (unique other written ho).1.trans (unique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) ⟨allocation cell,i.val⟩ write read := by
    have hws : g.toByteGraph.writes write site.physical (integerBytes 4 (jobValue cell) i) := by
      have hb : g.toByteGraph.writes write ⟨allocation cell,i.val⟩ (integerBytes 4 (jobValue cell) i) := hbytes i
      simpa only [hphysical] using hb
    have hv:=write_cause_to_observer p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site hs hreadEvent _ hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers ⟨allocation cell,i.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,g.toByteGraph.sourceExists ⟨allocation cell,i.val⟩ source →
      source=.event write ∨ g.co ⟨allocation cell,i.val⟩ source (.event write) := by
    intro source hsource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 _ write _ (hbytes i))
    | event other=>
      obtain ⟨value,hwrite⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (unique other value hwrite).1)
  have hv:=ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩)
    (integerBytes 4 (jobValue cell) i) hread huntainted (hbytes i) (fun value h=>(unique write value h).2) hvis hlatest
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.base cell+i.val)) ⟨allocation cell,i.val⟩
    (pre_cell_layout p initial pre cell i.val i.isLt)).trans hv

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete) : Post e.observe := by
  exact ⟨consistent_counter_final p profile initial pre e consistent complete,
    consistent_job_final p profile initial pre e consistent complete .x (Or.inl rfl),
    consistent_job_final p profile initial pre e consistent complete .y (Or.inr rfl)⟩

#print axioms consistent_job_write
#print axioms consistent_job_write_unique
#print axioms consistent_job_final
#print axioms universal_correctness

end SimpleMegakernel.Unified

namespace SimpleMegakernel.Unified
open PTX.Model

theorem run_job_data (p : Params) (profile : MachineProfile) (t : Tid)
    (d : ThreadData) (O : Oracle) (hd : d.valid p t) (ha : d.answers O)
    (job : d.ticket=0 ∨ d.ticket=1) :
    MachineState.run program geometry (coord t) profile (memory p) O 11=d.final t := by
  rcases d with ⟨a,b,c,ticket,read,write,outcome⟩
  obtain ⟨ha,hb,hc,ho⟩:=ha
  obtain ⟨hr,hw,hj⟩:=hd
  have h4:=run_atomic_four p profile t O a b c ticket read write ha hb hc ho hr hw
  cases outcome with
  | x access=>
    obtain ⟨ht,haccess⟩:=hj
    dsimp only at ht
    subst ticket
    have h7 : MachineState.run program geometry (coord t) profile (memory p) O 7=beforeJobX t a b c 0 read write := by
      change MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.run program geometry (coord t) profile (memory p) O 4)))=_
      rw [h4]
      exact zero_control_steps p profile t O a b c read write
    have hptr : (beforeJobX t a b c 0 read write).memoryPointer geometry (coord t) (jobStore 1 4).address=.ok b := by
      change Except.ok (b.setWidth 64+0)=_
      simp
    have h8:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 7 _ _ (.store (jobStore 1 4))
      h7 rfl rfl (actual_store p _ t 1 4 b 1 access hptr rfl haccess)
    have h9:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 8 _ _ (.scalar (.branch 14))
      h8 rfl rfl (show (afterXStore t a b c 0 read write access).evalScalar geometry (coord t) profile O (.branch 14)=
        .ok (afterXJump t a b c 0 read write access) from rfl)
    have h10:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 9 _ _ (.scalar .exit)
      h9 rfl rfl (actual_exit _ t profile O)
    have frozen:=MachineState.run_after_exit program geometry (coord t) profile (memory p) O 10 1
      (by rw [h10];rfl)
    exact frozen.trans h10
  | y access=>
    obtain ⟨ht,haccess⟩:=hj
    dsimp only at ht
    subst ticket
    have h9 : MachineState.run program geometry (coord t) profile (memory p) O 9=beforeJobY t a b c 1 read write := by
      change MachineState.tick program geometry (coord t) profile (memory p) O
        (MachineState.tick program geometry (coord t) profile (memory p) O
          (MachineState.tick program geometry (coord t) profile (memory p) O
            (MachineState.tick program geometry (coord t) profile (memory p) O
              (MachineState.tick program geometry (coord t) profile (memory p) O
                (MachineState.run program geometry (coord t) profile (memory p) O 4)))))=_
      rw [h4]
      exact one_control_steps p profile t O a b c read write
    have hptr : (beforeJobY t a b c 1 read write).memoryPointer geometry (coord t) (jobStore 2 5).address=.ok c := by
      change Except.ok (c.setWidth 64+0)=_
      simp
    have h10:=MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 9 _ _ (.store (jobStore 2 5))
      h9 rfl rfl (actual_store p _ t 2 5 c 2 access hptr rfl haccess)
    exact MachineState.run_step_of_eval program geometry (coord t) profile (memory p) O 10 _ _ (.scalar .exit)
      h10 rfl rfl (actual_exit _ t profile O)
  | noJob=>
    rcases job with hz | hone
    · exact False.elim (hj.1 hz)
    · exact False.elim (hj.2 hone)

def witnessTicket (t : Tid) : Word:=if t=0 then 0 else 1
def witnessOracle (p : Params) (t : Tid) : Oracle := fun query=>
  match query with
  | 0=>.scalar (.bits 64 (cellAddress p .counter))
  | 1=>.scalar (.bits 64 (cellAddress p .x))
  | 2=>.scalar (.bits 64 (cellAddress p .y))
  | 3=>.scalar (.bits 32 (witnessTicket t))
  | _=>.scalar (.bits 32 0)

def witnessData (p : Params) (initial : InitialMemory) (pre : Pre p initial) (t : Tid) : ThreadData :=
  ⟨cellAddress p .counter,cellAddress p .x,cellAddress p .y,witnessTicket t,
    cellAccess p .counter (witnessTicket t) (pre.noWrap .counter),
    cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter),
    if t=0 then .x (cellAccess p .x 1 (pre.noWrap .x)) else .y (cellAccess p .y 2 (pre.noWrap .y))⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory) (pre : Pre p initial) (t : Tid) :
    (witnessData p initial pre t).valid p t := by
  refine ⟨cell_access_valid p initial pre .counter t (witnessTicket t),
    cell_access_valid p initial pre .counter t (witnessTicket t+1),?_⟩
  fin_cases t
  · exact ⟨rfl,cell_access_valid p initial pre .x 0 1⟩
  · exact ⟨rfl,cell_access_valid p initial pre .y 1 2⟩

theorem witness_data_answers (p : Params) (initial : InitialMemory) (pre : Pre p initial) (t : Tid) :
    (witnessData p initial pre t).answers (witnessOracle p t) := ⟨rfl,rfl,rfl,rfl⟩

def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    ExecutionCandidate (kernel p profile initial) := ⟨fun tc=>witnessOracle p tc.block.x,fun _=>11⟩

theorem witness_run (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (t : Tid) :
    MachineState.run program geometry (coord t) profile (memory p) (witnessOracle p t) 11=
      (witnessData p initial pre t).final t :=
  run_job_data p profile t (witnessData p initial pre t) (witnessOracle p t)
    (witness_data_valid p initial pre t) (witness_data_answers p initial pre t)
    (by fin_cases t <;> simp [witnessData,witnessTicket])

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) : (witnessExecution p profile initial).Complete := by
  intro tc
  change ThreadCoord geometry at tc
  rw [coord_normal_form tc]
  change (MachineState.run program geometry (coord tc.block.x) profile (memory p)
    (witnessOracle p tc.block.x) 11).status=.exited
  rw [witness_run p profile initial pre tc.block.x]
  generalize tc.block.x=t
  fin_cases t <;> rfl

#print axioms run_job_data
#print axioms witness_run
#print axioms witness_execution_complete
def observationSite (p : Params) (pair : Cell × Fin 4) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (p.base pair.1+pair.2.val)⟩,⟨allocation pair.1,pair.2.val⟩⟩

def observationPairs : List (Cell × Fin 4) :=
  ([.counter,.x,.y] : List Cell).product (List.finRange 4)

def observationSites (p : Params) : List GlobalObservationSite := observationPairs.map (observationSite p)

theorem observation_pair_mem (buffer : Cell) (i : Fin 4) : (buffer,i) ∈ observationPairs := by
  cases buffer <;> simp [observationPairs]

theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : Cell × Fin 4=>(observationSite p pair).physical) := by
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
  have hb : ([Cell.counter,.x,.y] : List Cell).Nodup := by decide
  have hp:=hb.product (List.nodup_finRange 4)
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
      have hi : offset.toNat-p.counter<4 := by omega
      let i : Fin 4:=⟨offset.toNat-p.counter,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p (.counter,i),List.mem_map.mpr ⟨(.counter,i),observation_pair_mem .counter i,rfl⟩,rfl⟩
    · split at h
      · rename_i hb
        have hi : offset.toNat-p.x<4 := by omega
        let i : Fin 4:=⟨offset.toNat-p.x,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p (.x,i),List.mem_map.mpr ⟨(.x,i),observation_pair_mem .x i,rfl⟩,rfl⟩
      · split at h
        · rename_i hc
          have hi : offset.toNat-p.y<4 := by omega
          let i : Fin 4:=⟨offset.toNat-p.y,hi⟩
          cases h
          exact List.mem_map.mpr ⟨observationSite p (.y,i),List.mem_map.mpr ⟨(.y,i),observation_pair_mem .y i,rfl⟩,rfl⟩
        · cases h

def observationDomain (p : Params) (initial : InitialMemory) (pre : Pre p initial) : GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨0,rfl⟩
  resolved := by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_cell_layout p initial pre buffer i.val i.isLt
  unique := observation_sites_unique p
  covers := observation_sites_cover p




def resultMemory (initial : InitialMemory) : InitialMemory := fun byte=>
  if h : byte.offset<4 then
    match byte.allocation with
    | 0=>integerBytes 4 2 ⟨byte.offset,h⟩
    | 1=>integerBytes 4 1 ⟨byte.offset,h⟩
    | 2=>integerBytes 4 2 ⟨byte.offset,h⟩
    | _=>initial byte
  else initial byte

def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) : ObservedExecution (kernel p profile initial) :=
  ⟨witnessExecution p profile initial,observationDomain p initial pre,resultMemory initial⟩

theorem witness_raw_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) :
    (witnessExecution p profile initial).events=
      (witnessData p initial pre 0).events 0++(witnessData p initial pre 1).events 1 := by
  change (MachineState.run program geometry (coord 0) profile (memory p) (witnessOracle p 0) 11).events++
    ((MachineState.run program geometry (coord 1) profile (memory p) (witnessOracle p 1) 11).events++[])=_
  rw [List.append_nil,witness_run p profile initial pre 0,witness_run p profile initial pre 1,final_events,final_events]

def witnessPrefix (p : Params) (initial : InitialMemory) (pre : Pre p initial) :
    List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
  (witnessData p initial pre 0).events 0++(witnessData p initial pre 1).events 1++
  [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

def dynamicAt (t : Tid) (slot : Fin 7) : Nat :=
  match slot.val with
  | 0=>0 | 1=>1 | 2=>2 | 3=>3 | 4=>4
  | 5=>if t=0 then 8 else 10
  | _=>if t=0 then 10 else 11

theorem dynamicAt_lt_iff (t : Tid) (i j : Fin 7) :
    dynamicAt t i<dynamicAt t j ↔ i.val<j.val := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

section WitnessInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial pre
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial pre) rf co sc

theorem witness_events : (fixture).events=witnessPrefix p initial pre++(fixture).observerEvents := by
  change [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++
    (witnessExecution p profile initial).events++[⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
    (fixture).observerEvents=_
  rw [witness_raw_events p profile initial pre]
  simp only [witnessPrefix,List.append_assoc]

theorem witness_prefix_length : (witnessPrefix p initial pre).length=16 := by
  simp [witnessPrefix,ThreadData.events,witnessData]

theorem witness_prefix_event (id : Nat) (hi : id<16) :
    (g).event? id=(witnessPrefix p initial pre)[id]? := by
  change (fixture).events[id]?=_
  rw [witness_events]
  exact List.getElem?_append_left (by rw [witness_prefix_length];exact hi)

theorem witness_event_partition (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    (id<16 ∧ (witnessPrefix p initial pre)[id]?=some event) ∨
    (16 ≤ id ∧ ∃ site ∈ observationSites p,event=observerEvent geometry.launch site (resultMemory initial site.physical)) := by
  by_cases hi : id<16
  · exact Or.inl ⟨hi,(witness_prefix_event p profile initial pre rf co sc id hi).symm.trans he⟩
  · right
    refine ⟨by omega,?_⟩
    change (fixture).events[id]?=some event at he
    rw [witness_events,List.getElem?_append_right (by rw [witness_prefix_length];omega)] at he
    have hm:=List.mem_of_getElem? he
    obtain ⟨site,hs,heq⟩:=List.mem_map.mp hm
    exact ⟨site,hs,heq.symm⟩

def witnessPosition (id : Nat) (event : Event SymbolicByte) : Prop :=
  (match event.kind with
    | .threadStart=>id=1 ∨ id=8
    | .threadExit=>id=7 ∨ id=14
    | .boundary .kernelStart=>id=0
    | .boundary .kernelEnd=>id=15
    | .memory _=>True
    | _=>False) ∧
  (match event.origin with
    | .observer _ _=>16 ≤ id
    | .asynchronous _ _ _ _=>False
    | _=>True)

theorem witness_event_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    witnessPosition id event := by
  rcases witness_event_partition p profile initial pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨
      id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [witnessPosition,parameterEvent,atomicEvent,storeEvent,exitEvent,ThreadData.exitIndex]
  · simpa [witnessPosition,observerEvent] using hi

theorem witness_plain_events : (g).PlainEvents := by
  intro id event he
  have h:=witness_event_position p profile initial pre rf co sc id event he
  rcases event with ⟨origin,kind⟩
  cases origin <;> cases kind <;> simp_all [witnessPosition,PlainEvent]

end WitnessInventory
#print axioms witness_raw_events
#print axioms witness_event_position
#print axioms witness_plain_events

section WitnessInventoryMore
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial pre
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial pre) rf co sc
theorem witness_program_point_cases (id : Nat) (point : ProgramPoint) (h : (g).programPoint id=some point) :
    ∃ (t : Tid) (slot : Fin 7),id=1+7*t.val+slot.val ∧ point=⟨thread t,dynamicAt t slot,0,0⟩ := by
  cases he : (g).event? id with
  | none => simp [ExecutionGraph.programPoint,he] at h
  | some event =>
    have hp : event.programPoint=some point := by simpa [ExecutionGraph.programPoint,he] using h
    rcases witness_event_partition p profile initial pre rf co sc id event he with ⟨hi,hprefix⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hprefix
      all_goals cases hprefix
      all_goals simp only [Event.programPoint,EventOrigin.programPoint,parameterEvent,atomicEvent,storeEvent,exitEvent] at hp
      all_goals cases hp
      all_goals first
        | exact ⟨0,0,rfl,rfl⟩
        | exact ⟨0,1,rfl,rfl⟩
        | exact ⟨0,2,rfl,rfl⟩
        | exact ⟨0,3,rfl,rfl⟩
        | exact ⟨0,4,rfl,rfl⟩
        | exact ⟨0,5,rfl,rfl⟩
        | exact ⟨0,6,rfl,rfl⟩
        | exact ⟨1,0,rfl,rfl⟩
        | exact ⟨1,1,rfl,rfl⟩
        | exact ⟨1,2,rfl,rfl⟩
        | exact ⟨1,3,rfl,rfl⟩
        | exact ⟨1,4,rfl,rfl⟩
        | exact ⟨1,5,rfl,rfl⟩
        | exact ⟨1,6,rfl,rfl⟩
    · cases hp

theorem witness_po_forward (x y : Nat) (h : (g).po x y) : x<y := by
  obtain ⟨px,py,hx,hy,hthread,horder⟩:=h
  obtain ⟨tx,sx,hidx,rfl⟩:=witness_program_point_cases p profile initial pre rf co sc x px hx
  obtain ⟨ty,sy,hidy,rfl⟩:=witness_program_point_cases p profile initial pre rf co sc y py hy
  have ht : tx=ty := thread_injective hthread
  subst ty
  have hi : dynamicAt tx sx<dynamicAt tx sy := by simpa using horder
  have hslot:=(dynamicAt_lt_iff tx sx sy).mp hi
  omega

theorem witness_program_points_unique : (g).uniqueProgramPoints := by
  intro x y point hx hy
  obtain ⟨tx,sx,hidx,hpx⟩:=witness_program_point_cases p profile initial pre rf co sc x point hx
  obtain ⟨ty,sy,hidy,hpy⟩:=witness_program_point_cases p profile initial pre rf co sc y point hy
  have hthread : thread tx=thread ty := congrArg ProgramPoint.thread (hpx.symm.trans hpy)
  have ht:=thread_injective hthread
  subst ty
  have hinst : dynamicAt tx sx=dynamicAt tx sy := congrArg ProgramPoint.instruction (hpx.symm.trans hpy)
  have hinj : ∀ (t : Tid) (i j : Fin 7),dynamicAt t i=dynamicAt t j → i=j := by decide
  have hslot:=hinj tx sx sy hinst
  subst sy
  omega

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨ea,eb,point,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨ea,eb,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs:=witness_event_position p profile initial pre rf co sc x ea hx
    have hys:=witness_event_position p profile initial pre rf co sc y eb hy
    simp_all [witnessPosition]
  all_goals omega

theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event) :
    event.hasRelease=false := by
  rcases witness_event_partition p profile initial pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [Event.hasRelease,parameterEvent,atomicEvent,atomicOperation,storeEvent,storeOperation,exitEvent]
  · simp [observerEvent,Event.hasRelease]

theorem witness_ownership : (g).eventOwnership := by
  intro id event he
  rcases witness_event_partition p profile initial pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
    all_goals cases hp
    all_goals simp [Event.ownershipOK,Event.memory?,parameterEvent,atomicEvent,atomicOperation,storeEvent,storeOperation,exitEvent,EventOrigin.participant]
  · simp [Event.ownershipOK,Event.memory?,observerEvent,EventOrigin.participant]



end WitnessInventoryMore
#print axioms witness_program_points_unique
#print axioms witness_ownership

def witnessJobCell (t : Tid) : Cell:=if t=0 then .x else .y

section WitnessMemoryInventory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial pre
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial pre) rf co sc

theorem witness_memory_cases (id : Nat) (op : MemoryOperation SymbolicByte) (h : (g).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3),id=2+7*t.val+slot.val ∧
      op=parameterOperation t slot (parameterPointer p slot.val)) ∨
    (∃ t : Tid,id=5+7*t.val ∧
      op=atomicOperation t (cellAccess p .counter (witnessTicket t) (pre.noWrap .counter))
        (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter))) ∨
    (∃ t : Tid,id=6+7*t.val ∧ op=storeOperation t
      (cellAccess p (witnessJobCell t) (jobValue (witnessJobCell t)) (pre.noWrap (witnessJobCell t)))) ∨
    (∃ site ∈ observationSites p,16 ≤ id ∧
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory initial site.physical⟩,none⟩) := by
  cases he : (g).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial pre rf co sc id event he with ⟨hi,hp⟩ | ⟨hi,site,hs,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨
        id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [witnessPrefix,ThreadData.events,witnessData,witnessTicket] at hp
      all_goals cases hp
      all_goals simp only [Event.memory?,parameterEvent,atomicEvent,storeEvent,exitEvent] at hm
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
    · exact Or.inr (Or.inr (Or.inr ⟨site,hs,hi,(Option.some.inj hm).symm⟩))

theorem witness_atomic_event (t : Tid) :
    (g).event? (5+7*t.val)=some (counterEvent p initial pre t (witnessTicket t)) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial pre rf co sc 5 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial pre rf co sc 12 (by decide)).trans rfl

theorem witness_store_event (t : Tid) :
    (g).event? (6+7*t.val)=some (storeEvent t (jobIndex (witnessJobCell t))
      (cellAccess p (witnessJobCell t) (jobValue (witnessJobCell t)) (pre.noWrap (witnessJobCell t)))) := by
  fin_cases t
  · exact (witness_prefix_event p profile initial pre rf co sc 6 (by decide)).trans rfl
  · exact (witness_prefix_event p profile initial pre rf co sc 13 (by decide)).trans rfl

theorem witness_cell_write (cell : Cell) (word : Word) (t : Tid) (id : Nat)
    (hm : (g).memory? id=some (storeOperation t (cellAccess p cell word (pre.noWrap cell))) ∨
      (g).memory? id=some (atomicOperation t (cellAccess p cell (word-1) (pre.noWrap cell))
        (cellAccess p cell word (pre.noWrap cell))))
    (i : Fin 4) : (g).toByteGraph.writes id ⟨allocation cell,i.val⟩ (integerBytes 4 word i) := by
  rcases hm with hm | hm
  all_goals
    refine ⟨_,hm,cellAccess p cell word (pre.noWrap cell),rfl,
      (cellAccess p cell word (pre.noWrap cell)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p cell word (pre.noWrap cell)) i,
      cell_byte_resolves p initial pre cell word i⟩

theorem witness_write_bytes (t : Tid) (i : Fin 4) :
    (g).toByteGraph.writes (5+7*t.val) ⟨0,i.val⟩ (integerBytes 4 (witnessTicket t+1) i) ∧
    (g).toByteGraph.writes (6+7*t.val) ⟨allocation (witnessJobCell t),i.val⟩
      (integerBytes 4 (jobValue (witnessJobCell t)) i) := by
  constructor
  · have hm : (g).memory? (5+7*t.val)=some
        (atomicOperation t (cellAccess p .counter (witnessTicket t) (pre.noWrap .counter))
          (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter))) := by
      simp [ExecutionGraph.memory?,witness_atomic_event p profile initial pre rf co sc t,counterEvent,atomicEvent,Event.memory?]
    refine ⟨_,hm,cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter),rfl,
      (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter (witnessTicket t+1) (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre .counter (witnessTicket t+1) i⟩
  · apply witness_cell_write p profile initial pre rf co sc (witnessJobCell t) (jobValue (witnessJobCell t)) t (6+7*t.val)
    exact Or.inl (by simp [ExecutionGraph.memory?,witness_store_event p profile initial pre rf co sc t,storeEvent,Event.memory?])

theorem witness_write_cases (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ i : Fin 4,byte.offset=i.val ∧
      ((byte.allocation=0 ∧ id=5 ∧ value=integerBytes 4 1 i) ∨
       (byte.allocation=0 ∧ id=12 ∧ value=integerBytes 4 2 i) ∨
       (byte.allocation=1 ∧ id=6 ∧ value=integerBytes 4 1 i) ∨
       (byte.allocation=2 ∧ id=13 ∧ value=integerBytes 4 2 i)) := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  rcases witness_memory_cases p profile initial pre rf co sc id op hm with
    ⟨t,slot,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hw
  · have he:=Option.some.inj hw
    subst access
    obtain ⟨i,hbyte,rfl⟩:=cell_physical_index p initial pre .counter (witnessTicket t+1) byte value hphysical
    subst byte
    fin_cases t
    · exact ⟨i,rfl,Or.inl ⟨rfl,hid,rfl⟩⟩
    · exact ⟨i,rfl,Or.inr (Or.inl ⟨rfl,hid,rfl⟩)⟩
  · have he:=Option.some.inj hw
    subst access
    obtain ⟨i,hbyte,rfl⟩:=cell_physical_index p initial pre (witnessJobCell t) (jobValue (witnessJobCell t)) byte value hphysical
    subst byte
    fin_cases t
    · exact ⟨i,rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hid,rfl⟩))⟩
    · exact ⟨i,rfl,Or.inr (Or.inr (Or.inr ⟨rfl,hid,rfl⟩))⟩
  · cases hw

end WitnessMemoryInventory
#print axioms witness_memory_cases
#print axioms witness_write_bytes
#print axioms witness_write_cases


/-- Ranks are local to one physical byte. No global SC schedule is imposed. -/
def witnessSourceRank (byte : PhysicalByte) (source : WriteSource) (rank : Nat) : Prop :=
  (source=.initial ∧ rank=0) ∨
  (byte.offset<4 ∧
    ((byte.allocation=0 ∧ source=.event 5 ∧ rank=1) ∨
     (byte.allocation=0 ∧ source=.event 12 ∧ rank=2) ∨
     (byte.allocation=1 ∧ source=.event 6 ∧ rank=1) ∨
     (byte.allocation=2 ∧ source=.event 13 ∧ rank=1)))

def witnessCo (byte : PhysicalByte) (left right : WriteSource) : Prop :=
  ∃ low high,witnessSourceRank byte left low ∧ witnessSourceRank byte right high ∧ low<high

def selectedSource (byte : PhysicalByte) (read : Nat) : WriteSource :=
  if byte.allocation=0 then
    if read=5 then .initial else if read=12 then .event 5 else .event 12
  else if byte.allocation=1 then .event 6
  else if byte.allocation=2 then .event 13 else .initial

theorem witness_rank_unique (byte : PhysicalByte) (source : WriteSource) (x y : Nat)
    (hx : witnessSourceRank byte source x) (hy : witnessSourceRank byte source y) : x=y := by
  rcases hx with ⟨rfl,rfl⟩ | ⟨_,hx⟩
  · rcases hy with ⟨_,rfl⟩ | ⟨_,hy⟩
    · rfl
    · rcases hy with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h
  · rcases hx with ⟨ha,rfl,rfl⟩ | ⟨ha,rfl,rfl⟩ | ⟨ha,rfl,rfl⟩ | ⟨ha,rfl,rfl⟩ <;>
      simp_all [witnessSourceRank]

section WitnessReadValues
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial pre
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial pre) rf co sc

theorem witness_parameter_physical_index (slot : Fin 3) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess slot (parameterPointer p slot.val)).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 8,byte=⟨3,8*slot.val+i.val⟩ ∧ value=integerBytes 8 (parameterPointer p slot.val) i := by
  obtain ⟨i,hlayout,hvalue⟩:=MemoryAccess.atPhysical_iff_index _ _ _ _ |>.mp h
  rw [parameter_byte_resolves p slot (parameterPointer p slot.val) i] at hlayout
  exact ⟨i,(Option.some.inj hlayout).symm,hvalue.symm⟩

theorem witness_read_values (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) :
    (selectedSource byte id=.initial ∧ initial byte=value) ∨
    (∃ write,selectedSource byte id=.event write ∧ (g).toByteGraph.writes write byte value) := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial pre rf co sc id op hop with
    ⟨t,slot,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hr
    obtain ⟨i,rfl,rfl⟩:=witness_parameter_physical_index p slot byte value hphysical
    exact Or.inl ⟨rfl,pre_parameter_slot p initial pre slot i⟩
  · have he:=Option.some.inj hr
    subst access
    obtain ⟨i,rfl,rfl⟩:=cell_physical_index p initial pre .counter (witnessTicket t) byte value hphysical
    fin_cases t
    · subst id
      exact Or.inl ⟨rfl,pre.counterZero i⟩
    · subst id
      exact Or.inr ⟨5,rfl,(witness_write_bytes p profile initial pre rf co sc 0 i).1⟩
  · cases hr
  · cases hr
    have hb:=observer_access_physical_unique (memory p).layout site (resultMemory initial site.physical)
      byte value (observationDomain p initial pre |>.resolved site hs) hphysical
    obtain ⟨⟨cell,i⟩,hpair,rfl⟩:=List.mem_map.mp hs
    obtain ⟨rfl,rfl⟩:=hb
    cases cell with
    | counter=>
      refine Or.inr ⟨12,?_,?_⟩
      · change (if id=5 then WriteSource.initial else if id=12 then .event 5 else .event 12)=.event 12
        rw [if_neg (by omega : id≠5),if_neg (by omega : id≠12)]
      · simpa [resultMemory,observationSite,allocation,i.isLt,witnessTicket,witnessJobCell,jobValue] using (witness_write_bytes p profile initial pre rf co sc 1 i).1
    | x=>
      exact Or.inr ⟨6,rfl,by simpa [resultMemory,observationSite,allocation,i.isLt,witnessTicket,witnessJobCell,jobValue] using
        (witness_write_bytes p profile initial pre rf co sc 0 i).2⟩
    | y=>
      exact Or.inr ⟨13,rfl,by simpa [resultMemory,observationSite,allocation,i.isLt,witnessTicket,witnessJobCell,jobValue] using
        (witness_write_bytes p profile initial pre rf co sc 1 i).2⟩

theorem witness_rank_source_exists (byte : PhysicalByte) (source : WriteSource) (rank : Nat)
    (h : witnessSourceRank byte source rank) : (g).toByteGraph.sourceExists byte source := by
  rcases h with ⟨rfl,_⟩ | ⟨hi,h⟩
  · exact ⟨initial byte,rfl⟩
  · let i : Fin 4:=⟨byte.offset,hi⟩
    rcases byte with ⟨allocation,offset⟩
    rcases h with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩
    all_goals dsimp only at ha;subst allocation
    · exact ⟨_,(witness_write_bytes p profile initial pre rf co sc 0 i).1⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre rf co sc 1 i).1⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre rf co sc 0 i).2⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre rf co sc 1 i).2⟩

theorem witness_write_rank (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ rank,0<rank ∧ witnessSourceRank byte (.event id) rank := by
  obtain ⟨i,hi,h⟩:=witness_write_cases p profile initial pre rf co sc id byte value h
  have hbound : byte.offset<4 := by rw [hi];exact i.isLt
  rcases h with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inl ⟨ha,rfl,rfl⟩⟩⟩
  · exact ⟨2,by decide,Or.inr ⟨hbound,Or.inr (Or.inl ⟨ha,rfl,rfl⟩)⟩⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inr (Or.inr (Or.inl ⟨ha,rfl,rfl⟩))⟩⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inr (Or.inr (Or.inr ⟨ha,rfl,rfl⟩))⟩⟩

end WitnessReadValues
#print axioms witness_rank_unique
#print axioms witness_read_values
#print axioms witness_rank_source_exists
#print axioms witness_write_rank


noncomputable def witnessReadsFrom (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource byte read ∧
    ((witnessObserved p profile initial pre).toGraph (fun _ _ _=>False)
      (fun _ _ _=>False) (fun _ _=>False)).toByteGraph.readsByte read byte

noncomputable def relationWitness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) : ConsistencyWitness :=
  { rf:=witnessReadsFrom p profile initial pre
    co:=witnessCo
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) : ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial pre).graph (witnessObserved p profile initial pre)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre

theorem witness_selected_exists (read : Nat) (byte : PhysicalByte) (h : (graph).toByteGraph.readsByte read byte) :
    (graph).toByteGraph.sourceExists byte (selectedSource byte read) := by
  obtain ⟨value,hr⟩:=h
  rcases witness_read_values p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨hs,hv⟩ | ⟨write,hs,hw⟩
  · rw [hs];exact ⟨initial byte,rfl⟩
  · rw [hs];exact ⟨value,hw⟩

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource byte read,witness_selected_exists p profile initial pre read byte hr,⟨rfl,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hr _ hrf
  have hs : source=selectedSource byte read := hrf.1
  rw [hs]
  rcases witness_read_values p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨he,hv⟩ | ⟨write,he,hw⟩
  · rw [he];exact hv
  · rw [he];exact hw

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read h
  refine ⟨h.2,?_⟩
  have hs : source=selectedSource byte read := h.1
  rw [hs]
  exact witness_selected_exists p profile initial pre read byte h.2

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨lo,hi,hs,ht,_⟩
  exact ⟨witness_rank_source_exists p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc byte source lo hs,
    witness_rank_source_exists p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc byte target hi ht⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,witness_co_endpoints p profile initial pre,?_⟩
  · rintro byte source ⟨lo,hi,hl,hh,hlt⟩
    have he:=witness_rank_unique byte source lo hi hl hh
    omega
  · rintro byte x y z ⟨lo,mid,hl,hm,hlt⟩ ⟨mid2,hi,hm2,hh,hlt2⟩
    have he:=witness_rank_unique byte y mid mid2 hm hm2
    exact ⟨lo,hi,hl,hh,by omega⟩
  · intro byte write value hw
    obtain ⟨rank,hr,hw⟩:=witness_write_rank p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc write byte value hw
    exact ⟨0,rank,Or.inl ⟨rfl,rfl⟩,hw,hr⟩

end WitnessMemory
#print axioms witness_selected_exists
#print axioms witness_read_source_law
#print axioms witness_value_agreement
#print axioms witness_rf_endpoints
#print axioms witness_co_endpoints
#print axioms witness_coherence_structure


section WitnessPositions
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial pre) rf co sc

theorem witness_read_position (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) :
    byte.allocation=3 ∨ (byte.allocation=0 ∧ id=5) ∨
      (byte.allocation=0 ∧ id=12) ∨
      (16 ≤ id ∧ (byte.allocation=0 ∨ byte.allocation=1 ∨ byte.allocation=2)) := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial pre rf co sc id op hop with
    ⟨t,slot,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hr
    exact Or.inl (parameter_access_allocation p slot (parameterPointer p slot.val) byte value hphysical)
  · have he:=Option.some.inj hr
    subst access
    obtain ⟨i,hbyte,_⟩:=cell_physical_index p initial pre .counter (witnessTicket t) byte value hphysical
    have ha : byte.allocation=0 := congrArg PhysicalByte.allocation hbyte
    fin_cases t
    · exact Or.inr (Or.inl ⟨ha,hid⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha,hid⟩))
  · cases hr
  · cases hr
    have hb:=observer_access_physical_unique (memory p).layout site (resultMemory initial site.physical)
      byte value (observationDomain p initial pre |>.resolved site hs) hphysical
    obtain ⟨⟨cell,i⟩,hpair,rfl⟩:=List.mem_map.mp hs
    have ha:=congrArg PhysicalByte.allocation hb.1
    refine Or.inr (Or.inr (Or.inr ⟨hid,?_⟩))
    cases cell <;> simp_all [observationSite,allocation]
end WitnessPositions

theorem witness_co_event_cases (byte : PhysicalByte) (x y : Nat)
    (h : witnessCo byte (.event x) (.event y)) :
    byte.allocation=0 ∧ x=5 ∧ y=12 := by
  obtain ⟨lo,hi,hl,hh,hlt⟩:=h
  rcases hl with ⟨bad,_⟩ | ⟨_,hl⟩
  · cases bad
  rcases hh with ⟨bad,_⟩ | ⟨_,hh⟩
  · cases bad
  rcases hl with ⟨ha,he,hr⟩ | ⟨ha,he,hr⟩ | ⟨ha,he,hr⟩ | ⟨ha,he,hr⟩ <;>
    rcases hh with ⟨hb,hf,hs⟩ | ⟨hb,hf,hs⟩ | ⟨hb,hf,hs⟩ | ⟨hb,hf,hs⟩ <;>
    simp_all <;> omega

section WitnessCommunication
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  obtain ⟨value,hr⟩:=h.2
  have hs : WriteSource.event write=selectedSource byte read := h.1
  rcases witness_read_position p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    hp | ⟨ha,rfl⟩ | ⟨ha,rfl⟩ | ⟨hid,ha⟩
  · simp [selectedSource,hp] at hs
  · simp [selectedSource,ha] at hs
  · simp [selectedSource,ha] at hs
    omega
  · rcases ha with ha | ha | ha
    all_goals simp [selectedSource,ha,show read≠5 by omega,show read≠12 by omega] at hs
    all_goals omega

theorem witness_co_event_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).co byte (.event x) (.event y)) : x<y := by
  obtain ⟨_,rfl,rfl⟩:=witness_co_event_cases byte x y h
  decide

end WitnessCommunication
#print axioms witness_read_position
#print axioms witness_co_event_cases
#print axioms witness_rf_event_forward
#print axioms witness_co_event_forward


section WitnessWriteRelations
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre

theorem witness_writes_strong_or_equal (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy) :
    x=y ∨ (graph).toByteGraph.strong (graph).po x y := by
  have h01 : (graph).toByteGraph.strong (graph).po 5 12 :=
    counter_events_strong p initial pre (graph) 0 1 0 1 5 12
      (witness_atomic_event p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc 0)
      (witness_atomic_event p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc 1)
  have h10 : (graph).toByteGraph.strong (graph).po 12 5 :=
    counter_events_strong p initial pre (graph) 1 0 1 0 12 5
      (witness_atomic_event p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc 1)
      (witness_atomic_event p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc 0)
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc x byte vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc y byte vy hy
  rcases hx with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ <;>
    rcases hy with ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩
  all_goals first | exact Or.inl rfl | omega | exact Or.inr h01 | exact Or.inr h10

theorem witness_no_ww_race (cause : PhysicalByte → Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy) :
    ¬(graph).toByteGraph.raceAt (graph).po cause byte x y := by
  rintro ⟨hconflict,_,_,hnotstrong⟩
  rcases witness_writes_strong_or_equal p profile initial pre x y byte vx vy hx hy with heq | hs
  · exact hconflict.1 heq
  · exact hnotstrong hs

theorem witness_co_of_writes_forward (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy)
    (hxy : x<y) : (graph).co byte (.event x) (.event y) := by
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc x byte vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc y byte vy hy
  rcases hx with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ <;>
    rcases hy with ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩
  all_goals try omega
  exact ⟨1,2,Or.inr ⟨by rw [hi];exact i.isLt,Or.inl ⟨ha,rfl,rfl⟩⟩,
    Or.inr ⟨by rw [hi];exact i.isLt,Or.inr (Or.inl ⟨ha,rfl,rfl⟩)⟩,by decide⟩

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
  · exact Or.inl (witness_co_of_writes_forward p profile initial pre x y byte vx vy hx hy hxy)
  · exact Or.inr (witness_co_of_writes_forward p profile initial pre y x byte vy vx hy hx hyx)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y hrace
  constructor <;> intro hco
  · obtain ⟨⟨vx,hx⟩,⟨vy,hy⟩⟩:=witness_co_endpoints p profile initial pre byte (.event x) (.event y) hco
    exact witness_no_ww_race p profile initial pre cause x y byte vx vy hx hy hrace
  · obtain ⟨⟨vy,hy⟩,⟨vx,hx⟩⟩:=witness_co_endpoints p profile initial pre byte (.event y) (.event x) hco
    exact witness_no_ww_race p profile initial pre cause x y byte vx vy hx hy hrace

end WitnessWriteRelations
#print axioms witness_writes_strong_or_equal
#print axioms witness_no_ww_race
#print axioms witness_co_of_writes_forward
#print axioms witness_co_comparability
#print axioms witness_co_races


section WitnessCommunicationMore
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre

theorem witness_fr_forward (byte : PhysicalByte) (read write : Nat) (hne : read≠write)
    (h : (graph).toByteGraph.fr byte read write) : read<write := by
  obtain ⟨source,hrf,hco⟩:=h
  obtain ⟨value,hr⟩:=hrf.2
  obtain ⟨_,written,hw⟩:=witness_co_endpoints p profile initial pre byte source (.event write) hco
  have hs : source=selectedSource byte read := hrf.1
  rw [hs] at hco
  change witnessCo byte (selectedSource byte read) (.event write) at hco
  obtain ⟨i,hi,hwrite⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc write byte written hw
  rcases witness_read_position p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    hp | ⟨ha,rfl⟩ | ⟨ha,rfl⟩ | ⟨hid,ha⟩
  · rcases hwrite with ⟨hb,_,_⟩ | ⟨hb,_,_⟩ | ⟨hb,_,_⟩ | ⟨hb,_,_⟩ <;> omega
  · rcases hwrite with ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ <;> omega
  · have hco' : witnessCo byte (.event 5) (.event write) := by simpa [selectedSource,ha] using hco
    obtain ⟨_,_,hy⟩:=witness_co_event_cases byte 5 write hco'
    omega
  · rcases ha with ha | ha | ha
    all_goals
      have hn5 : read≠5 := by omega
      have hn12 : read≠12 := by omega
    · have hco' : witnessCo byte (.event 12) (.event write) := by simpa [selectedSource,ha,hn5,hn12] using hco
      obtain ⟨_,bad,_⟩:=witness_co_event_cases byte 12 write hco'
      omega
    · have hco' : witnessCo byte (.event 6) (.event write) := by simpa [selectedSource,ha] using hco
      obtain ⟨_,bad,_⟩:=witness_co_event_cases byte 6 write hco'
      omega
    · have hco' : witnessCo byte (.event 13) (.event write) := by simpa [selectedSource,ha] using hco
      obtain ⟨_,bad,_⟩:=witness_co_event_cases byte 13 write hco'
      omega

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,hr | hc | ⟨hne,hf⟩⟩:=h
  · exact witness_rf_event_forward p profile initial pre byte x y hr
  · exact witness_co_event_forward p profile initial pre byte x y hc
  · exact witness_fr_forward p profile initial pre byte x y hne hf

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact witness_po_forward p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial pre x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_no_release p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc)
    (fun _ _ h=>h)
    (witness_po_forward p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_completion_forward p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial pre) (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom :
    (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  exact witness_co_of_writes_forward p profile initial pre x y byte vx vy hx hy
    (witness_cause_forward p profile initial pre byte x y hc)

theorem witness_read_before_write :
    (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial pre byte read write hc
  have hb:=witness_rf_event_forward p profile initial pre byte write read hrf
  omega

theorem witness_write_before_read :
    (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  intro write read byte source value _ _ hc hco hrf
  have hw:=witness_cause_forward p profile initial pre byte write read hc
  have hr:=witness_fr_forward p profile initial pre byte read write (by omega) ⟨source,hrf,hco⟩
  omega

end WitnessCommunicationMore
#print axioms witness_fr_forward
#print axioms witness_communication_forward
#print axioms witness_sc_per_location
#print axioms witness_cause_forward
#print axioms witness_coherence_axiom
#print axioms witness_read_before_write
#print axioms witness_write_before_read


theorem witness_co_to_first (byte : PhysicalByte) (source : WriteSource)
    (h : witnessCo byte source (.event 5)) : source=.initial := by
  obtain ⟨lo,hi,hl,hh,hlt⟩:=h
  rcases hh with ⟨bad,_⟩ | ⟨_,hh⟩
  · cases bad
  rcases hh with ⟨ha,he,rfl⟩ | ⟨ha,he,rfl⟩ | ⟨ha,he,rfl⟩ | ⟨ha,he,rfl⟩
  · rcases hl with ⟨he,_⟩ | ⟨_,hl⟩
    · exact he
    · rcases hl with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega
  all_goals cases he

section WitnessAtomicity
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre

theorem witness_write_allocation_unique (id : Nat) (b c : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes id b vx) (hy : (graph).toByteGraph.writes id c vy) :
    b.allocation=c.allocation := by
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc id b vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc id c vy hy
  rcases hx with ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ <;>
    rcases hy with ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ <;> omega

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  intro read write b c source _ ⟨vb,hwb⟩ ⟨vc,hwc⟩ hrf hco hother
  have ha:=witness_write_allocation_unique p profile initial pre write b c vb vc hwb hwc
  have hs : source=selectedSource c read := hother.1
  have hw : WriteSource.event write=selectedSource b read := hrf.1
  have he : selectedSource b read=selectedSource c read := by simp only [selectedSource,ha]
  have heq : source=.event write := hs.trans (he.symm.trans hw.symm)
  rw [heq] at hco
  exact (witness_coherence_structure p profile initial pre).1 c (.event write) hco

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write b c source _ _ _ _ hco _ hbefore hrf
  obtain ⟨_,hw,ha⟩:=witness_co_event_cases b write atom hco
  subst write
  subst atom
  have hs:=witness_co_to_first c source hbefore
  subst source
  have hselected : WriteSource.initial=selectedSource c 12 := hrf.1
  have hc : witnessCo c .initial (.event 5) := hbefore
  obtain ⟨lo,hi,_,h5,_⟩:=hc
  have alloc : c.allocation=0 := by
    rcases h5 with ⟨bad,_⟩ | ⟨_,h5⟩
    · cases bad
    · rcases h5 with ⟨ha,_,_⟩ | ⟨_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,bad,_⟩
      · exact ha
      all_goals cases bad
  simp [selectedSource,alloc] at hselected

end WitnessAtomicity
#print axioms witness_co_to_first
#print axioms witness_write_allocation_unique
#print axioms witness_single_copy
#print axioms witness_rmw_atomicity

section WitnessClosure
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
local notation "rwitness" => relationWitness p profile initial pre
local notation "observation" => witnessObserved p profile initial pre
local notation "graph" => witnessGraph p profile initial pre
theorem witness_memory_axioms :
    (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial pre _ _,witness_value_agreement p profile initial pre _ _,
    witness_coherence_structure p profile initial pre,witness_co_comparability p profile initial pre,
    witness_co_races p profile initial pre _,witness_coherence_axiom p profile initial pre,
    witness_single_copy p profile initial pre,witness_rmw_atomicity p profile initial pre,
    witness_sc_per_location p profile initial pre,witness_read_before_write p profile initial pre,
    witness_write_before_read p profile initial pre⟩


theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc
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
  have plain:=witness_plain_events p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ (witness_execution_complete p profile initial pre)
      ownership:=witness_ownership p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc
      programPoints:=witness_program_points_unique p profile initial pre (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial pre
      coherenceEndpoints:=witness_co_endpoints p profile initial pre
      scStructure:=witness_sc_structure p profile initial pre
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
      memory:=witness_memory_axioms p profile initial pre }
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
  ⟨observation,⟨admitted p profile initial,⟨rwitness,all_candidate_constraints p profile initial pre⟩⟩,
    witness_execution_complete p profile initial pre⟩

include pre in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete → Post e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hcons hcomplete=>universal_correctness p profile initial pre e hcons hcomplete,
    joint_nonvacuity p profile initial pre⟩


end WitnessClosure
#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end SimpleMegakernel.Unified
