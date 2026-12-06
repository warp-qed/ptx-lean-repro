import Kernels.HopperMatmulParam.SourceProof
namespace HopperMatmulParam
open PTX.Model

theorem initialFor_parameters (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (other : InitialMemory) (byte : Fin 268) :
    initialFor p a b other ⟨3,byte.val⟩=parameterByte p byte:=by
  simp [initialFor,byte.isLt]

theorem initialFor_inputA (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (other : InitialMemory) (byte : Fin (2*(64*inner p))) :
    initialFor p a b other ⟨0,byte.val⟩=matrixByte .f16 false 64 (inner p) a byte:=by
  simp [initialFor,byte.isLt]
  congr 1

theorem initialFor_inputB (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (other : InitialMemory) (byte : Fin (2*(inner p*8))) :
    initialFor p a b other ⟨1,byte.val⟩=matrixByte .f16 true (inner p) 8 b byte:=by
  simp [initialFor,byte.isLt]
  congr 1

/-- Every source-constructed launch uses the same whole-program admission
and common geometry/window conditions; no output or Oracle premise is used. -/
theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (kernel p profile initial):=by
  refine ⟨?_,program_admitted,?_⟩
  · simp [kernel,geometry,LaunchGeometry.structuralValidity]
  · intro thread space address first second memberFirst memberSecond
    have sameFirst : first=p.parameterWindow:=by
      exact List.mem_singleton.mp (List.mem_filter.mp memberFirst).1
    have sameSecond : second=p.parameterWindow:=by
      exact List.mem_singleton.mp (List.mem_filter.mp memberSecond).1
    rw [sameFirst,sameSecond]

/-- Nonempty input range for arbitrary real matrices. The 320-byte launch
window includes unconstrained ABI padding beyond the 268 used bytes. -/
theorem pre_satisfiable (a : Matrix 64 (inner demoParams)) (b : Matrix (inner demoParams) 8) :
    ∃ initial,Pre demoParams initial a b:=by
  refine ⟨initialFor demoParams a b (fun _=>.bits 0),{
    atLeastTwoSlices:=by decide
    coordinateRange:=by decide
    parameterSource:=rfl
    parameterTarget:=rfl
    parameterOwner:=rfl
    parameterCapacity:=by decide
    aligned:=?_
    noWrap:=?_
    disjoint:=?_
    parameters:=initialFor_parameters demoParams a b _
    inputA:=initialFor_inputA demoParams a b _
    inputB:=initialFor_inputB demoParams a b _ }⟩
  · intro buffer;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second <;> first | exact False.elim (distinct rfl) | decide
end HopperMatmulParam
