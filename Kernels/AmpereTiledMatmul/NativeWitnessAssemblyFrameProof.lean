import Kernels.AmpereTiledMatmul.NativeWitnessAsyncProtocolFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessValueAgreementFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem source_witness_sc_structure (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let e:=observed p profile initial a b pre larger domain bytes
    ((sourceWitness e rf co).graph e).SCStructure := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=(sourceWitness e rf co).graph e
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
  have noSC : ∀ id,¬g.isSC id:=SourceGraphForms.no_sc g forms
  refine ⟨?_,?_,?_⟩
  · have empty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y:=by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>empty id id h
  · intro x y h
    cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

/-- The actual enlarged graph supplies the other NINETEEN original fields. These
THREE remaining memory obligations are explicit premises, not assumptions
hidden in Pre or a weakened replacement for CandidateConstraints. -/
theorem source_witness_constraints_of_memory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let e:=observed p profile initial a b pre larger domain bytes
    let w:=sourceWitness e rf co
    (w.graph e).rfEndpoints → (w.graph e).coEndpoints →
      (w.graph e).toByteGraph.MemoryAxioms (w.graph e).po (w.cause e) →
        CandidateConstraints e w := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain bytes
  let w:=sourceWitness e rf co
  let g:=w.graph e
  intro rfEnds coEnds memory
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
  change CandidateConstraints e w
  refine
    {hardwarePlacement:=SourceGraphForms.placement g forms (geometry p)
     faultFree:=ExecutionCandidate.complete_faultFree _ (complete p profile initial a b pre larger extension)
     ownership:=observed_ownership p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     programPoints:=actual_program_points p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     asyncIdentities:=actual_async_identities p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     asyncSlots:=actual_async_origins p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     readsFromEndpoints:=rfEnds
     coherenceEndpoints:=coEnds
     scStructure:=source_witness_sc_structure p profile initial a b pre larger extension domain bytes rf co
     proxyFenceForms:=?_
     fullBarrierArrivals:=by
       intro id point use found
       apply Witness.graph_full_barrier_count false p profile initial a b pre rf co (fun _ _=>False) id point use
       change ((Witness.observed p profile initial a b pre).toGraph rf co (fun _ _=>False)).barrierArrival? id=some (point,use)
       rw [←barrier_arrival_lookup_eq p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)]
       exact found
     fullBarrierReturns:=by
       intro id point use found
       apply Witness.graph_full_barrier_count true p profile initial a b pre rf co (fun _ _=>False) id point use
       change ((Witness.observed p profile initial a b pre).toGraph rf co (fun _ _=>False)).barrierReturn? id=some (point,use)
       rw [←barrier_return_lookup_eq p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)]
       exact found
     barriers:=actual_barrier_protocol p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     mbarriers:=SourceGraphForms.mbarriers g forms
     mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization (w.base e)
     bulkCompletion:=SourceGraphForms.bulk_completion g forms
     copyMBarrierCompletion:=SourceGraphForms.copy_mbarrier_completion g forms
     shuffles:=SourceGraphForms.shuffles g forms (geometry p) w.shuffles
     mma:=actual_mma_protocol p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     ldMatrix:=actual_ld_matrix_protocol p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
     wgmma:=SourceGraphForms.wgmma g forms e.execution w.wgmma w.wgmmaControls (w.cause e)
     memory:=memory}
  intro id point fence found
  change g.proxyFence? id=some (point,fence) at found
  rw [SourceGraphForms.no_proxyFence g forms] at found
  cases found

/-- A reduction of the remaining per-Pre SAME-GRAPH consistency goal to
actual rf/co endpoints and the original enabled laws. No joint existence
certificate is claimed until those premises are constructed. -/
theorem source_witness_consistent_of_enabled (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let e:=observed p profile initial a b pre larger domain bytes
    let w:=sourceWitness e rf co
    (w.graph e).rfEndpoints → (w.graph e).coEndpoints →
      (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e) → Consistent e := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain bytes
  let w:=sourceWitness e rf co
  intro rfEnds coEnds laws
  have constraints:=source_witness_constraints_of_memory p profile initial a b pre larger extension domain bytes rf co rfEnds coEnds (fun _=>laws)
  exact (show ComponentConsistent e from ⟨w,constraints⟩).to_consistent
    (extended_kernel_admitted p profile initial a b pre larger extension)

#print axioms source_witness_sc_structure
#print axioms source_witness_constraints_of_memory
#print axioms source_witness_consistent_of_enabled
end AmpereTiledMatmul.NativeWitness
