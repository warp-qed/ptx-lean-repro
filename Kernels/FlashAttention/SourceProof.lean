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
theorem parameter_byte_resolves {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory (initial:=initial) p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨4,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<48 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
  have hm : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val :=
    Nat.mod_eq_of_lt (by omega)
  have hoff : (BitVec.ofNat 64 (slotOffset slot)).toNat=slotOffset slot := by fin_cases slot <;> decide
  simp [memory,parameterAccess,Footprint.byteAt,BitVec.add_def,hoff,BitVec.toNat_ofNat,hm,ho]

theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

theorem parameter_access_valid {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) :
    MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size=
      .ok (parameterAccess p slot encoded hsize) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory (initial:=initial) p) ((geometry p).threadId thread) .param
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
    change ((memory (initial:=initial) p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot encoded hsize i];rfl

end FlashAttention
