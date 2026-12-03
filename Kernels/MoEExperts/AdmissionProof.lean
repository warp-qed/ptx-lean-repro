import Kernels.MoEExperts.Proof
namespace MoEExperts
open PTX.Model
theorem kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) : KernelAdmitted (kernel p profile initial) := by
  refine ⟨pre.geometry,program_admitted,?_⟩
  intro thread space address first second ha hb
  simp [kernel,memory,AddressModel.matchingWindows] at ha
#print axioms kernel_admitted
end MoEExperts
