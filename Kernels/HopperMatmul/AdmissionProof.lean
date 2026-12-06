import Kernels.HopperMatmul.Proof
namespace HopperMatmul
open PTX.Model

/-- The actual fixed launch shape, decoded source and empty address-window
set satisfy the ORIGINAL static admission predicate. No extra Pre, numerical
value condition or profile property is imposed. -/
theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (kernel p profile initial):=by
  refine ⟨?_,source_admitted,?_⟩
  · simp [kernel,geometry,LaunchGeometry.structuralValidity]
  · intro thread space address first second left right
    simp [kernel,memory,AddressModel.matchingWindows] at left

#print axioms kernel_admitted
end HopperMatmul
