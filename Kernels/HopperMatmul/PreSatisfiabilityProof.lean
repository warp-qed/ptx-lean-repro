import Kernels.HopperMatmul.Kernel
namespace HopperMatmul
open PTX.Model

theorem demo_pre_satisfiable (a : Matrix 64 (inner demoParams))
    (b : Matrix (inner demoParams) 8) (other : InitialMemory) :
    Pre demoParams (initialFor demoParams a b other) a b := by
  constructor
  · decide
  · decide
  · intro buffer
    cases buffer <;> decide
  · intro buffer
    cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second
    all_goals first | exact False.elim (distinct rfl) | decide
  · intro byte
    simp [initialFor,byte.isLt] <;> rfl
  · intro byte
    simp [initialFor,byte.isLt] <;> rfl
  · intro byte
    simp [initialFor,byte.isLt] <;> rfl
  · intro byte
    simp [initialFor,byte.isLt] <;> rfl
  · intro byte
    simp [initialFor,byte.isLt] <;> rfl

theorem demo_tensor_maps_valid : (aMap demoParams).valid ∧ (bMap demoParams).valid := by
  decide

theorem geometry_valid (p : Params) : (geometry p).structuralValidity := by
  simp [geometry,LaunchGeometry.structuralValidity]

#print axioms demo_pre_satisfiable
#print axioms demo_tensor_maps_valid
#print axioms geometry_valid
end HopperMatmul
