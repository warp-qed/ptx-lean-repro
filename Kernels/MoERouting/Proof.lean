import Kernels.MoERouting.Kernel
import Kernels.MoERouting.Ptx
namespace MoERouting
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem source_program :
    Source.decodeFlatEntryBody Kernels.MoERouting.Source.sourceFunction0 parameterSymbols=.ok program := rfl
theorem source_instruction_count : program.length=20 := rfl
theorem parameter_layout :
    (do
      let declarations←Source.parameterDeclarations Kernels.MoERouting.Source.sourceFunction0.header
      let layout←Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=
      .ok parameterSymbols := rfl
theorem program_admitted : checkFoundationProgram program=.ok () := by decide
theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) :
    KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address first second ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha

theorem selected_zero_iff (left right : ℝ) : selected left right=0 ↔ right≤left := by
  classical
  simp [selected]
theorem selected_one_iff (left right : ℝ) : selected left right=1 ↔ left<right := by
  classical
  simp [selected,not_le]
theorem selected_tie (score : ℝ) : selected score score=0 := by
  simp [selected]

theorem initialFor_parameters (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (other : InitialMemory) (i : Fin 28) :
    initialFor p score0 score1 other ⟨3,i.val⟩=parameterByte p i := by
  simp [initialFor,i.isLt]
theorem initialFor_input0 (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (other : InitialMemory) (i : Fin p.n.toNat) (byte : Fin 4) :
    initialFor p score0 score1 other ⟨0,4*i.val+byte.val⟩=realBytes .f32 (score0 i) byte := by
  have h : 4*i.val+byte.val<4*p.n.toNat := by omega
  have hd : (4*i.val+byte.val)/4=i.val := by omega
  have hm : (4*i.val+byte.val)%4=byte.val := by omega
  simp [initialFor,h,hd,hm]
  rfl
theorem initialFor_input1 (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (other : InitialMemory) (i : Fin p.n.toNat) (byte : Fin 4) :
    initialFor p score0 score1 other ⟨1,4*i.val+byte.val⟩=realBytes .f32 (score1 i) byte := by
  have h : 4*i.val+byte.val<4*p.n.toNat := by omega
  have hd : (4*i.val+byte.val)/4=i.val := by omega
  have hm : (4*i.val+byte.val)%4=byte.val := by omega
  simp [initialFor,h,hd,hm]
  rfl

theorem demo_pre_satisfiable (score0 score1 : Fin demoParams.n.toNat → ℝ) :
    Pre demoParams (initialFor demoParams score0 score1 (fun _=>.bits 0)) score0 score1 := by
  constructor
  · simp [geometry,demoParams,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · intro buffer _;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second different
    cases first <;> cases second <;>
      first | exact False.elim (different rfl) | decide
  · exact initialFor_parameters _ _ _ _
  · exact initialFor_input0 _ _ _ _
  · exact initialFor_input1 _ _ _ _
  · constructor
    · intro buffer _;fin_cases buffer <;> decide
    · intro buffer;fin_cases buffer <;> decide
    · intro first last different
      fin_cases first <;> fin_cases last <;>
        first | exact False.elim (different rfl) | decide

#print axioms source_program
#print axioms parameter_layout
#print axioms program_admitted
#print axioms kernel_admitted
#print axioms selected_zero_iff
#print axioms selected_one_iff
#print axioms selected_tie
#print axioms initialFor_parameters
#print axioms initialFor_input0
#print axioms initialFor_input1
#print axioms demo_pre_satisfiable
end MoERouting
