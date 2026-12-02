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
