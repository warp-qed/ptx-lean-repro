import cutlass.Bug0007CtaReduce.FixedShuffleProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model

/-- Functional correctness of `fixedKernel` (`TGV::gqa::cta_reduce` after PR #3600):
for every input satisfying `Pre`, every consistent complete execution produces
`ctaSum a0` in all 64 slots of `out0` and `ctaSum a1` in all 64 slots of `out1`. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory)
    (a0 a1 : Tid → ℝ) (hpre : Pre p initial a0 a1) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post a0 a1 e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  have htrace : ∀ t : Tid, ∃ d : FixedThreadData p hpre.noWrap t,
      e.execution.threadEvents (coord t) = d.threadEvents := by
    intro t
    exact fixed_thread_trace p initial a0 a1 hpre profile (e.execution.oracle (coord t))
      (e.execution.steps (coord t)) t (hcomp (coord t))
  choose d hd using htrace
  have hred := fixed_reduce_values hpre hc d hd
  have hobs := fixed_observer_outputs hpre hc d hd
  constructor
  · intro t i
    rw [hobs.1 t i, (hred t).1]
  · intro t i
    rw [hobs.2 t i, (hred t).2]

#print axioms fixed_universal_correctness

end Cutlass.Bug0007CtaReduce
