import Kernels.HopperMatmul.DescriptorBootstrapAcceptanceProof
import Kernels.HopperMatmul.GlobalBufferLayoutProof
import Kernels.HopperMatmul.ObservationDomainProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The SAME retained operational candidate, with a supplied legal complete
observation domain. No domain or asynchronous execution existence is assumed
implicitly: the domain remains an explicit argument in these statements. -/
noncomputable def diagnosticZeroObserved (profile : MachineProfile)
    (domain : GlobalObservationDomain (memory params).layout) :
    ObservedExecution (kernel params profile exampleInitial):=
  ⟨exampleExecution profile,domain,fun _=>.bits 0⟩

theorem diagnosticZeroObserved_consistent_complete (profile : MachineProfile)
    (domain : GlobalObservationDomain (memory params).layout) :
    Consistent (diagnosticZeroObserved profile domain) ∧
      (diagnosticZeroObserved profile domain).execution.Complete:=by
  exact investigation_actual_consistent_complete profile exampleInitial (fun _ _=>1) (fun _ _=>1) example_pre
    (fun _=>zeroAnswers) (by intro thread slice role element;rfl)
    (fun _ _=>.scalar (.predicate false)) (diagnosticZeroObserved profile domain) rfl

theorem original_ones_first_output_byte :
    matrixByte .f32 false 64 8 (product params (fun _ _=>1) (fun _ _=>1)) ⟨0,by decide⟩=
      SymbolicByte.realFragment .f32 32 ⟨0,by decide⟩:=by
  norm_num [matrixByte,product,inner,params,demoParams,FloatFormat.bytes,realBytes]

/-- This original Post fails for every supplied legal observation domain.
It is a current reconstructed-model obstruction, not an author/ISA/hardware
counterexample, and does not change the original Pre or Post. -/
theorem diagnosticZeroObserved_not_original_post (profile : MachineProfile)
    (domain : GlobalObservationDomain (memory params).layout) :
    ¬Post params (fun _ _=>1) (fun _ _=>1) (diagnosticZeroObserved profile domain).observe:=by
  intro post
  have first:=post ⟨0,by decide⟩
  have mapped : (memory params).layout ⟨.global params.launch.device,params.c⟩=some ⟨2,0⟩:=by decide
  have observed:=(diagnosticZeroObserved profile domain).observe_allocated params.launch.device params.c ⟨2,0⟩ mapped
  rw [observed] at first
  change SymbolicByte.bits 0=matrixByte .f32 false 64 8 (product params (fun _ _=>1) (fun _ _=>1))
    (⟨0,by decide⟩:Fin (FloatFormat.f32.bytes*(64*8))) at first
  rw [original_ones_first_output_byte] at first
  cases first

theorem original_post_obstruction_for_any_legal_domain (profile : MachineProfile)
    (domain : GlobalObservationDomain (memory params).layout) :
    ∃ e : ObservedExecution (kernel params profile exampleInitial),
      Pre params exampleInitial (fun _ _=>1) (fun _ _=>1) ∧ Consistent e ∧
        e.execution.Complete ∧ ¬Post params (fun _ _=>1) (fun _ _=>1) e.observe:=by
  obtain ⟨consistent,complete⟩:=diagnosticZeroObserved_consistent_complete profile domain
  exact ⟨diagnosticZeroObserved profile domain,example_pre,consistent,complete,
    diagnosticZeroObserved_not_original_post profile domain⟩
/-- A concrete current-model counterexample with a fully proved global
observation domain, the original launch Pre, and the retained execution.
This is not a counterexample to the author's unavailable implementation,
real PTX/hardware, or to a statement restricted by external UB freedom. -/
theorem original_pre_current_model_counterexample (profile : MachineProfile) :
    ∃ e : ObservedExecution (kernel params profile exampleInitial),
      Pre params exampleInitial (fun _ _=>1) (fun _ _=>1) ∧ Consistent e ∧
        e.execution.Complete ∧ ¬Post params (fun _ _=>1) (fun _ _=>1) e.observe:=
  original_post_obstruction_for_any_legal_domain profile
    (observationDomain params exampleInitial (fun _ _=>1) (fun _ _=>1) example_pre)

/-- Consequently, adding further PROOF lemmas cannot establish the original
universal theorem for this unchanged model and unchanged kernel contract. -/
theorem original_pre_universal_post_is_false (profile : MachineProfile) :
    ¬(∀ initial (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8),
      Pre params initial a b → ∀ e : ObservedExecution (kernel params profile initial),
        Consistent e → e.execution.Complete → Post params a b e.observe):=by
  intro universal
  obtain ⟨e,pre,consistent,complete,notPost⟩:=original_pre_current_model_counterexample profile
  exact notPost (universal exampleInitial (fun _ _=>1) (fun _ _=>1) pre e consistent complete)

#print axioms original_pre_current_model_counterexample
#print axioms original_pre_universal_post_is_false
#print axioms diagnosticZeroObserved_consistent_complete
#print axioms original_ones_first_output_byte
#print axioms diagnosticZeroObserved_not_original_post
#print axioms original_post_obstruction_for_any_legal_domain
end HopperMatmul.DescriptorBootstrap
