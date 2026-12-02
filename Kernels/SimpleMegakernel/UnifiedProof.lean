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
