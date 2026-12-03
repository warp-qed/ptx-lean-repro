import Kernels.FlashAttention.Kernel
namespace FlashAttention
open PTX.Model
theorem initialFor_parameter (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory) (i : Fin 48) :
    initialFor p q k v alpha other ⟨4,i.val⟩=parameterByte p alpha i := by
  simp [initialFor,i.isLt]
theorem initialFor_inputQ (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory)
    (i : Fin (4*(p.m.toNat*p.d.toNat))) :
    initialFor p q k v alpha other ⟨0,i.val⟩=matrixByte _ _ q i := by
  simp [initialFor,i.isLt]
theorem initialFor_inputK (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory)
    (i : Fin (4*(p.n.toNat*p.d.toNat))) :
    initialFor p q k v alpha other ⟨1,i.val⟩=matrixByte _ _ k i := by
  simp [initialFor,i.isLt]
theorem initialFor_inputV (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory)
    (i : Fin (4*(p.n.toNat*p.d.toNat))) :
    initialFor p q k v alpha other ⟨2,i.val⟩=matrixByte _ _ v i := by
  simp [initialFor,i.isLt]

theorem initialFor_pre (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory)
    (hg : (geometry p).structuralValidity)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.d.toNat≤p.gridCols*p.blockCols)
    (hrw : p.gridRows*p.blockRows≤2^32) (hcw : p.gridCols*p.blockCols≤2^32)
    (hn : 0<p.m.toNat*p.d.toNat → 0<p.n.toNat)
    (ha : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0)
    (hwrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64)
    (hd : ∀ first second,first≠second →
      p.elements first=0 ∨ p.elements second=0 ∨
      (p.pointer first).toNat+4*p.elements first≤(p.pointer second).toNat ∨
      (p.pointer second).toNat+4*p.elements second≤(p.pointer first).toNat) :
    Pre p (initialFor p q k v alpha other) q k v alpha :=
  ⟨hg,hr,hc,hrw,hcw,hn,ha,hwrap,hd,initialFor_parameter p q k v alpha other,
    initialFor_inputQ p q k v alpha other,initialFor_inputK p q k v alpha other,
    initialFor_inputV p q k v alpha other⟩

theorem pre_satisfiable (q : Matrix 2 2) (k v : Matrix 3 2) (alpha : ℝ) :
    ∃ initial,Pre demoParams initial q k v alpha := by
  refine ⟨initialFor demoParams q k v alpha (fun _=>.bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · intro positive;decide
  · intro buffer positive;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;> first | exact False.elim (distinct rfl) | decide

theorem empty_output_pre_satisfiable (q : Matrix 0 2) (k v : Matrix 0 2) (alpha : ℝ) :
    ∃ initial,Pre emptyOutputParams initial q k v alpha := by
  refine ⟨initialFor emptyOutputParams q k v alpha (fun _=>.bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,emptyOutputParams,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · decide
  · decide
  · intro impossible
    have bad : 0<(0:Nat):=impossible
    omega
  · intro buffer positive;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;> first | exact False.elim (distinct rfl) | decide

theorem softmax_denominator_positive (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (r : Fin p.m.toNat) (hn : 0<p.n.toNat) :
    0<∑ j : Fin p.n.toNat,Real.exp (alpha*dot p q k r j) := by
  haveI : Nonempty (Fin p.n.toNat):=⟨⟨0,hn⟩⟩
  apply Finset.sum_pos
  · intro j hj
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

#print axioms initialFor_parameter
#print axioms initialFor_inputQ
#print axioms initialFor_inputK
#print axioms initialFor_inputV
#print axioms initialFor_pre
#print axioms pre_satisfiable
#print axioms empty_output_pre_satisfiable
#print axioms softmax_denominator_positive
end FlashAttention

namespace FlashAttention
open PTX.Model
open scoped BigOperators

noncomputable def weight (score maximum : ℝ) : ℝ := realUnary .exp2 (score-maximum)
noncomputable def normalizer (scores : Nat → ℝ) (count : Nat) (maximum : ℝ) : ℝ :=
  ∑ i ∈ Finset.range count,weight (scores i) maximum
noncomputable def numerator (scores values : Nat → ℝ) (count : Nat) (maximum : ℝ) : ℝ :=
  ∑ i ∈ Finset.range count,weight (scores i) maximum*values i

theorem weight_rescale (score previous current : ℝ) :
    weight score current=weight score previous*weight previous current := by
  unfold weight realUnary
  rw [←Real.exp_add]
  apply congrArg Real.exp
  ring

theorem normalizer_online_step (scores : Nat → ℝ) (count : Nat) (previous current : ℝ) :
    normalizer scores (count+1) current=
      weight previous current*normalizer scores count previous+weight (scores count) current := by
  unfold normalizer
  rw [Finset.sum_range_succ,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [weight_rescale (scores i) previous current]
  ring

theorem numerator_online_step (scores values : Nat → ℝ) (count : Nat) (previous current : ℝ) :
    numerator scores values (count+1) current=
      weight previous current*numerator scores values count previous+
        weight (scores count) current*values count := by
  unfold numerator
  rw [Finset.sum_range_succ,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [weight_rescale (scores i) previous current]
  ring

theorem normalizer_positive (scores : Nat → ℝ) (count : Nat) (positive : 0<count)
    (maximum : ℝ) : 0<normalizer scores count maximum := by
  unfold normalizer
  apply Finset.sum_pos
  · intro i hi
    exact real_exp2_positive _
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt positive)

theorem output_renormalization (scores values : Nat → ℝ) (count : Nat)
    (previous current : ℝ) :
    numerator scores values count current/normalizer scores count current=
      numerator scores values count previous/normalizer scores count previous := by
  have hn : numerator scores values count current=
      weight previous current*numerator scores values count previous := by
    unfold numerator
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [weight_rescale (scores i) previous current]
    ring
  have hl : normalizer scores count current=
      weight previous current*normalizer scores count previous := by
    unfold normalizer
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [weight_rescale (scores i) previous current]
    ring
  rw [hn,hl]
  exact mul_div_mul_left _ _ (ne_of_gt (real_exp2_positive (previous-current)))

theorem natural_exponential_via_launch_scale (alpha dot : ℝ) :
    realUnary .exp2 ((alpha/Real.log 2)*dot)=Real.exp (alpha*dot) := by
  have hlog : Real.log (2:ℝ)≠0:=ne_of_gt (Real.log_pos (by norm_num))
  unfold realUnary
  apply congrArg Real.exp
  field_simp [hlog]

#print axioms weight_rescale
#print axioms normalizer_online_step
#print axioms numerator_online_step
#print axioms normalizer_positive
#print axioms output_renormalization
#print axioms natural_exponential_via_launch_scale
end FlashAttention

namespace FlashAttention
open PTX.Model
noncomputable def scoresFor (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (r : Fin p.m.toNat) (j : Nat) : ℝ :=
  if h : j<p.n.toNat then (alpha/Real.log 2)*dot p q k r ⟨j,h⟩ else 0
noncomputable def valuesFor (p : Params) (v : Matrix p.n.toNat p.d.toNat)
    (c : Fin p.d.toNat) (j : Nat) : ℝ :=
  if h : j<p.n.toNat then v ⟨j,h⟩ c else 0

theorem first_key_normalizer (scores : Nat → ℝ) :
    normalizer scores 1 (scores 0)=1 := by
  simp [normalizer,weight,realUnary]
theorem first_key_numerator (scores values : Nat → ℝ) :
    numerator scores values 1 (scores 0)=values 0 := by
  simp [numerator,weight,realUnary]

theorem normalizer_matches_natural_exponential (p : Params)
    (q : Matrix p.m.toNat p.d.toNat) (k : Matrix p.n.toNat p.d.toNat)
    (alpha : ℝ) (r : Fin p.m.toNat) :
    normalizer (scoresFor p q k alpha r) p.n.toNat 0=
      ∑ j : Fin p.n.toNat,Real.exp (alpha*dot p q k r j) := by
  classical
  rw [Finset.sum_fin_eq_sum_range]
  unfold normalizer
  apply Finset.sum_congr rfl
  intro j hj
  have h : j<p.n.toNat:=Finset.mem_range.mp hj
  simp [weight,scoresFor,h,natural_exponential_via_launch_scale]

theorem numerator_matches_natural_exponential (p : Params)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat)
    (alpha : ℝ) (r : Fin p.m.toNat) (c : Fin p.d.toNat) :
    numerator (scoresFor p q k alpha r) (valuesFor p v c) p.n.toNat 0=
      ∑ j : Fin p.n.toNat,Real.exp (alpha*dot p q k r j)*v j c := by
  classical
  rw [Finset.sum_fin_eq_sum_range]
  unfold numerator
  apply Finset.sum_congr rfl
  intro j hj
  have h : j<p.n.toNat:=Finset.mem_range.mp hj
  simp [weight,scoresFor,valuesFor,h,natural_exponential_via_launch_scale]

/-- Mathematical loop endpoint, not a kernel correctness theorem: the actual
interpreter registers still have to be connected to numerator/normalizer. -/
theorem online_ratio_matches_attention (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (r : Fin p.m.toNat)
    (c : Fin p.d.toNat) (maximum : ℝ) :
    numerator (scoresFor p q k alpha r) (valuesFor p v c) p.n.toNat maximum/
      normalizer (scoresFor p q k alpha r) p.n.toNat maximum=attention p q k v alpha r c := by
  rw [output_renormalization (scoresFor p q k alpha r) (valuesFor p v c) p.n.toNat 0 maximum]
  rw [numerator_matches_natural_exponential,normalizer_matches_natural_exponential]
  rfl
#print axioms first_key_normalizer
#print axioms first_key_numerator
#print axioms normalizer_matches_natural_exponential
#print axioms numerator_matches_natural_exponential
#print axioms online_ratio_matches_attention
end FlashAttention

namespace FlashAttention
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem source_program :
    Source.decodeFlatEntryBody Kernels.FlashAttention.Source.sourceFunction0 parameterSymbols=.ok program := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList,0,1⟩,⟨"%r".toList,10,32⟩,
      ⟨"%rd".toList,12,64⟩,⟨"%f".toList,13,32⟩],parameterSymbols⟩
  have zero : Source.hexadecimalRealLiteral .f32 "0f00000000"=.ok (0:ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 0=.ok (0:ℚ)
    norm_num [Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have one : Source.hexadecimalRealLiteral .f32 "0f3f800000"=.ok (1:ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 1065353216=.ok (1:ℚ)
    norm_num [Source.finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have operandZero : Source.realSourceOperand env .f32 (.literal "0f00000000")=
      .ok (.immediate (.real .f32 0)) := by
    simp [Source.realSourceOperand,zero,pure,Except.pure,bind,Except.bind]
  have operandOne : Source.realSourceOperand env .f32 (.literal "0f3f800000")=
      .ok (.immediate (.real .f32 1)) := by
    simp [Source.realSourceOperand,one,pure,Except.pure,bind,Except.bind]
  change ((match Source.realSourceOperand env .f32 (.literal "0f00000000") with
    | .error reason=>Except.error reason
    | .ok v0=>match Source.realSourceOperand env .f32 (.literal "0f3f800000") with
      | .error reason=>Except.error reason
      | .ok v1=>Except.ok ((program.set 37
          ⟨none,.scalar (.move (.float .f32) 27 v0)⟩).set 65
          ⟨none,.scalar (.move (.float .f32) 25 v1)⟩)) :
      Source.M (List Instruction))=Except.ok program
  simp only [operandZero,operandOne] <;> rfl

theorem source_instruction_count : program.length=74 := rfl
theorem program_admitted : checkFoundationProgram program=.ok () := rfl
theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat)
    (alpha : ℝ) (pre : Pre p initial q k v alpha) : KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address first second ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha

theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← Source.parameterDeclarations Kernels.FlashAttention.Source.sourceFunction0.header
      let layout ← Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=.ok parameterSymbols := rfl
theorem parameter_allocation_size :
    (do
      let declarations ← Source.parameterDeclarations Kernels.FlashAttention.Source.sourceFunction0.header
      let layout ← Source.canonicalParameterLayout declarations .b64
      pure layout.bytes : Source.M Nat)=.ok 48 := rfl

#print axioms source_program
#print axioms source_instruction_count
#print axioms program_admitted
#print axioms kernel_admitted
#print axioms parameter_symbols_from_source_layout
#print axioms parameter_allocation_size
end FlashAttention

namespace FlashAttention
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem parameter_byte_resolves (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨4,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<48 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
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
    (count : Nat) (hc : count≤8) :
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
    complete_parameter_prefix p profile thread O steps hexit 8 (by omega)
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
        (e.toGraph rf co sc).toByteGraph.reads id ⟨4,slotOffset slot+i.val⟩ (encoded.bytes i) := by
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
    (e.execution.steps thread) (complete thread) 8 (by omega)
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) (e.execution.oracle thread) (e.execution.steps thread) 8 (complete thread) hrunning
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
      ∀ count,count≤8 → runState p profile thread O count=parameterPrefix p thread answers count := by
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
    have hlt : count<8 := by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    have hnext := (selected slot).2
    change runState p profile thread O (count+1)=
      parameterResult p thread (runState p profile thread O count) slot
        (answers slot).value (answers slot).encoded (answers slot).size at hnext
    rw [hnext,ih (by omega)]
    simp [parameterPrefix,hlt,slot]

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (count : Nat) (hc : count≤8) :
    (parameterPrefix p thread answers count).pc=count ∧
    (parameterPrefix p thread answers count).status=.running ∧
    (parameterPrefix p thread answers count).query=count ∧
    (parameterPrefix p thread answers count).instruction=count+1 := by
  induction count with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi⟩:=ih (by omega)
    have hlt : count<8 := by omega
    simp only [parameterPrefix,hlt,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) hpc,hs,congrArg (·+1) hq,congrArg (·+1) hi⟩

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) (slot : ParameterSlot) :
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
