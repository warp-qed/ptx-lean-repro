import Kernels.TwoThreadAdd.Kernel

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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) (thread t) .param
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



#print axioms pre_satisfiable
end TwoThreadAdd.Unified
