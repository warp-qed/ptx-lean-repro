import Kernels.Elementwise.Kernel
import Kernels.Elementwise.Ptx

namespace Elementwise
open PTX.Model

theorem source_program :
    PTX.Model.Source.decodeFlatEntryBody Kernels.Elementwise.Source.sourceFunction0 parameterSymbols=
      .ok program := rfl

theorem parameter_symbols_from_source_layout :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations Kernels.Elementwise.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : PTX.Model.Source.M (List PTX.Model.Source.AddressSymbol))=
      .ok parameterSymbols := rfl

theorem parameter_allocation_has_padding :
    (do
      let declarations ← PTX.Model.Source.parameterDeclarations Kernels.Elementwise.Source.sourceFunction0.header
      let layout ← PTX.Model.Source.canonicalParameterLayout declarations .b64
      pure layout.bytes : PTX.Model.Source.M Nat)=.ok 32 := rfl

theorem program_admitted : checkFoundationProgram program=.ok () := by decide

theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (x : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial x alpha beta) :
    KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address a b ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha

theorem initialFor_parameter (p : Params) (x : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (other : InitialMemory) (i : Fin 28) :
    initialFor p x alpha beta other ⟨2,i.val⟩=parameterByte p alpha beta i := by
  simp [initialFor,i.isLt]

theorem initialFor_input (p : Params) (x : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (other : InitialMemory) (i : Fin p.n.toNat) (j : Fin 4) :
    initialFor p x alpha beta other ⟨0,4*i.val+j.val⟩=realBytes .f32 (x i) j := by
  have h : 4*i.val+j.val<4*p.n.toNat := by omega
  have hi : (4*i.val+j.val)/4=i.val := by omega
  have hj : (4*i.val+j.val)%4=j.val := by omega
  simp [initialFor,h,hi,hj]
  rfl

theorem initialFor_pre (p : Params) (x : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (other : InitialMemory)
    (hg : (geometry p).structuralValidity)
    (hcoverage : p.n.toNat≤p.grid*p.block) (hindex : p.grid*p.block≤2^32)
    (haligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (hwrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64)
    (hdisjoint : p.x.toNat+4*p.n.toNat≤p.y.toNat ∨ p.y.toNat+4*p.n.toNat≤p.x.toNat) :
    Pre p (initialFor p x alpha beta other) x alpha beta :=
  ⟨hg,hcoverage,hindex,haligned,hwrap,hdisjoint,
    initialFor_parameter p x alpha beta other,initialFor_input p x alpha beta other⟩

theorem pre_satisfiable (x : Fin 2 → ℝ) (alpha beta : ℝ) :
    ∃ initial,Pre demoParams initial x alpha beta := by
  refine ⟨initialFor demoParams x alpha beta (fun _=>.bits 0),?_⟩
  apply initialFor_pre
  · simp [geometry,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · intro buffer;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · decide

#print axioms parameter_symbols_from_source_layout
#print axioms parameter_allocation_has_padding
#print axioms source_program
#print axioms program_admitted
#print axioms kernel_admitted
#print axioms initialFor_parameter
#print axioms initialFor_input
#print axioms initialFor_pre
#print axioms pre_satisfiable



theorem parameter_byte_resolves {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory (initial:=initial) p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨2,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<32 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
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


end Elementwise
