import Kernels.AmpereTiledMatmul.Kernel
import Frontend.Parameters
import Common.Proof.Execution.Memory.MemoryAccessRules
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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .param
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


#print axioms parameter_byte_resolves
#print axioms truncate64
#print axioms parameter_access_valid
end AmpereTiledMatmul
