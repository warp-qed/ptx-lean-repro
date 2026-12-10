import Common.PTX.MemoryModel.Consistency
import Common.PTX.Observation.Completion

namespace PTX.Model

/-- These normalization facts identify the original standalone semantics;
none requires a new Kernel Pre or a preferred execution. -/
theorem context_single_graph {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (w : ConsistencyWitness) : w.graph (ExecutionContext.single e)=e.toGraph w.rf w.co w.sc := rfl

theorem context_single_base {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (w : ConsistencyWitness) : w.base (ExecutionContext.single e)=
      (e.toGraph w.rf w.co w.sc).wgmmaAwareBaseCausality w.barriers w.mbarriers := rfl

theorem context_single_cause {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (w : ConsistencyWitness) : w.cause (ExecutionContext.single e)=
      (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers := rfl

theorem context_single_admitted {kernel : KernelLaunch} (e : ObservedExecution kernel) :
    (ExecutionContext.single e).Admitted ↔ KernelAdmitted kernel := Iff.rfl

theorem context_single_complete {kernel : KernelLaunch} (e : ObservedExecution kernel) :
    (ExecutionContext.single e).Complete ↔ e.execution.Complete := Iff.rfl

theorem context_single_observe {kernel : KernelLaunch} (e : ObservedExecution kernel) :
    (ExecutionContext.single e).observe=e.observe := rfl

namespace ConsistencyWitness
variable {stages : List SequentialStage} {incoming final : InitialMemory}

theorem actual_api_into_stream_base (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (first last : Nat) (edge : trace.apiSW first last) :
    w.base (.stream trace memory) first last :=
  Rel.TC.edge (Or.inr (Or.inl edge))

theorem original_base_into_stream_base (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (first last : Nat)
    (edge : (w.graph (.stream trace memory)).wgmmaAwareBaseCausality w.barriers w.mbarriers first last) :
    w.base (.stream trace memory) first last :=
  Rel.TC.edge (Or.inl edge)

theorem stream_base_transitive (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan) :
    Rel.Transitive (w.base (.stream trace memory)) := by
  intro x y z first last
  exact Rel.tc_trans first last

/-- An actual API edge extends the BASE path. The visibility conclusion
still uses the original completion-proxy rule with the explicit tensormap
exception,and no transitive closure is applied to byte causality. -/
theorem stream_api_completion_visibility (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (write exit finish start read : Nat)
    (aw ar : ByteAddress) (px py : Proxy)
    (hx : (w.graph (.stream trace memory)).accessesAddress write aw byte)
    (hy : (w.graph (.stream trace memory)).accessesAddress read ar byte)
    (hpx : (w.graph (.stream trace memory)).memoryProxy write px)
    (hpy : (w.graph (.stream trace memory)).memoryProxy read py)
    (notTensormap : py≠.tensormap)
    (before : Rel.optional (w.base (.stream trace memory)) write exit)
    (complete : (w.graph (.stream trace memory)).completionSW exit finish)
    (api : trace.apiSW finish start)
    (after : Rel.optional (w.base (.stream trace memory)) start read) :
    w.cause (.stream trace memory) byte write read := by
  have apiBase:=w.actual_api_into_stream_base trace memory finish start api
  have suffix : w.base (.stream trace memory) finish read := by
    rcases after with same | later
    · exact same ▸ apiBase
    · exact w.stream_base_transitive trace memory apiBase later
  have visibility : (w.graph (.stream trace memory)).completionProxyPreservedBase
      (w.base (.stream trace memory)) byte write read :=
    ⟨aw,ar,px,py,exit,finish,hx,hy,hpx,hpy,notTensormap,before,complete,Or.inr suffix⟩
  rcases visibility with ⟨ax,ay,px,py,a,c,hx,hy,hpx,hpy,notMap,before,edge,after⟩
  exact Or.inl (Or.inl (Or.inr
    ⟨ax,ay,px,py,a,c,hx,hy,hpx,hpy,notMap,before,Or.inl edge,after⟩))

/-- Output cuts are explicit logical synchronization,so the b8 Observer
cannot race a later ordinary wide write merely because it has no thread po. -/
theorem actual_output_cut_into_stream_base (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (first last : Nat) (edge : trace.outputCutSW first last) :
    w.base (.stream trace memory) first last :=
  Rel.TC.edge (Or.inr (Or.inr edge))

theorem stream_output_cut_visibility (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (read start later : Nat) (ax ay : ByteAddress) (px py : Proxy)
    (hx : (w.graph (.stream trace memory)).accessesAddress read ax byte)
    (hy : (w.graph (.stream trace memory)).accessesAddress later ay byte)
    (hpx : (w.graph (.stream trace memory)).memoryProxy read px)
    (hpy : (w.graph (.stream trace memory)).memoryProxy later py)
    (notMap : py≠.tensormap) (cut : trace.outputCutSW read start)
    (after : Rel.optional (w.base (.stream trace memory)) start later) :
    w.cause (.stream trace memory) byte read later :=
  Or.inl (Or.inl (Or.inr
    ⟨ax,ay,px,py,read,start,hx,hy,hpx,hpy,notMap,Or.inl rfl,Or.inr cut,after⟩))

/-- The cut orders the actual conflicting byte independently of access
width. In particular,a prior b8 logical Observer is not made a mixed-size
race with a successor wide generic write by the history representation. -/
theorem stream_output_cut_excludes_byte_race (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (read start later : Nat) (ax ay : ByteAddress) (px py : Proxy)
    (hx : (w.graph (.stream trace memory)).accessesAddress read ax byte)
    (hy : (w.graph (.stream trace memory)).accessesAddress later ay byte)
    (hpx : (w.graph (.stream trace memory)).memoryProxy read px)
    (hpy : (w.graph (.stream trace memory)).memoryProxy later py)
    (notMap : py≠.tensormap) (cut : trace.outputCutSW read start)
    (after : Rel.optional (w.base (.stream trace memory)) start later) :
    ¬(w.graph (.stream trace memory)).toByteGraph.raceAt
      (w.graph (.stream trace memory)).po (w.cause (.stream trace memory)) byte read later := by
  intro race
  exact race.2.1 (w.stream_output_cut_visibility trace memory byte read start later ax ay px py
    hx hy hpx hpy notMap cut after)

/-- Logical cut synchronization does not turn a tensor-map cache access
into an implicitly acquired generic access. -/
theorem stream_synchronization_does_not_refresh_tensormap (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (first read : Nat)
    (tensormap : (w.graph (.stream trace memory)).memoryProxy read .tensormap) :
    ¬(w.graph (.stream trace memory)).synchronizationProxyPreservedBase
      (w.base (.stream trace memory)) (w.synchronization (.stream trace memory)) byte first read := by
  rintro ⟨_,_,_,py,_,_,_,_,_,hpy,notMap,_⟩
  exact notMap ((w.graph (.stream trace memory)).memoryProxy_unique _ _ _ hpy tensormap)

theorem stream_api_does_not_implicitly_refresh_tensormap (w : ConsistencyWitness)
    (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (write read : Nat)
    (tensormap : (w.graph (.stream trace memory)).memoryProxy read .tensormap) :
    ¬(w.graph (.stream trace memory)).completionProxyPreservedBase
      (w.base (.stream trace memory)) byte write read :=
  (w.graph (.stream trace memory)).completion_proxy_does_not_refresh_tensormap _ _ _ _ tensormap

end ConsistencyWitness

namespace Consistent
variable {stages : List SequentialStage} {incoming final : InitialMemory}

theorem stream_plan {trace : SequentialTrace stages incoming final} {memory : SequentialMemoryPlan}
    (h : Consistent (.stream trace memory)) : StreamControlPlan stages := h.1.1

theorem stream_sources {trace : SequentialTrace stages incoming final} {memory : SequentialMemoryPlan}
    (h : Consistent (.stream trace memory)) : memory.SourceAdmitted trace := h.1.2.2.1

/-- Same relation/matching witness and the same original guarded memory
laws as the other21 fields;no independently selected per-launch memories. -/
theorem stream_memory {trace : SequentialTrace stages incoming final} {memory : SequentialMemoryPlan}
    (h : Consistent (.stream trace memory)) :
    ∃ w : ConsistencyWitness,CandidateConstraints (.stream trace memory) w ∧
      (w.graph (.stream trace memory)).toByteGraph.MemoryAxioms
        (w.graph (.stream trace memory)).po (w.cause (.stream trace memory)) := by
  obtain ⟨w,checks⟩:=h.context_witness
  exact ⟨w,checks,checks.memory⟩

end Consistent
#print axioms context_single_graph
#print axioms context_single_base
#print axioms context_single_cause
#print axioms context_single_admitted
#print axioms context_single_complete
#print axioms context_single_observe
#print axioms ConsistencyWitness.stream_api_completion_visibility
#print axioms ConsistencyWitness.stream_api_does_not_implicitly_refresh_tensormap
#print axioms ConsistencyWitness.stream_output_cut_visibility
#print axioms ConsistencyWitness.stream_output_cut_excludes_byte_race
#print axioms ConsistencyWitness.stream_synchronization_does_not_refresh_tensormap
#print axioms Consistent.stream_memory
end PTX.Model
