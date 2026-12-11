import Common.PTX.Composition.SequentialMemoryAdmission
import Common.PTX.Composition.ProtocolView
import Common.PTX.Syntax.Admission

namespace PTX.Model

/-- One actual source domain for the unified consistency predicate. A stream
contains raw interpreted candidates,not per-launch Consistent filters. Its
allocation realization is data;there is no output/synchronization callback. -/
inductive ExecutionContext where
  | single {kernel : KernelLaunch} (observed : ObservedExecution kernel)
  | stream {stages : List SequentialStage} {incoming final : InitialMemory}
      (trace : SequentialTrace stages incoming final) (memory : SequentialMemoryPlan)

instance {kernel : KernelLaunch} : CoeOut (ObservedExecution kernel) ExecutionContext :=
  ⟨ExecutionContext.single⟩

namespace ExecutionContext

noncomputable def graph (context : ExecutionContext)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  match context with
  | .single observed=>observed.toGraph rf co sc
  | .stream trace memory=>memory.graph trace rf co sc

/-- Normalize the singleton view before graph-field simplification. This is
an equality of the existing graph,not an alternative graph construction. -/
@[simp] theorem graph_single {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (single e).graph rf co sc=e.toGraph rf co sc := rfl

noncomputable def threads : ExecutionContext → List ThreadId
  | .single (kernel:=kernel) _=>kernel.geometry.threads
  | .stream trace _=>trace.snapshots.flatMap (fun snapshot=>snapshot.kernel.geometry.threads)

/-- Internal quantification over actual launches;the caller cannot store an
unproved result predicate in the execution context. Singleton normalization
preserves the old field types definitionally. -/
def forEachLaunch (context : ExecutionContext) (predicate : SequentialSnapshot → Prop) : Prop :=
  match context with
  | .single (kernel:=kernel) observed=>predicate ⟨kernel,observed⟩
  | .stream trace _=>∀ snapshot∈trace.snapshots,predicate snapshot

def FaultFree (context : ExecutionContext) : Prop :=
  context.forEachLaunch (fun snapshot=>snapshot.observed.execution.FaultFree)

def Complete : ExecutionContext → Prop
  | .single observed=>observed.execution.Complete
  | .stream trace _=>trace.Complete

/-- Collective checks use the original graph for one actual launch and a
memory-preserving launch view for each member of a stream. The SAME global
relations,cause and event identities remain available to every checker. -/
def forEachProtocol (context : ExecutionContext) (graph : ExecutionGraph SymbolicByte)
    (predicate : SequentialSnapshot → ExecutionGraph SymbolicByte → Prop) : Prop :=
  match context with
  | .single (kernel:=kernel) observed=>predicate ⟨kernel,observed⟩ graph
  | .stream trace _=>∀ snapshot∈trace.snapshots,
      predicate snapshot (graph.forLaunchProtocols snapshot.launch)

/-- Output remains the actual synchronized observer image. A stream exports
its actual observer sites through the same resource mapping;no Post or
last-writer computation supplies output values. -/
noncomputable def observe : ExecutionContext → InitialMemory
  | .single observed=>observed.observe
  | .stream trace memory=>memory.imageBefore trace trace.snapshots.length

/-- Existing capability checks remain exact on single launches. Streams
add only actual stream-plan/resource admission and check every member's
original capability boundary. The TMA source capability remains universal
through StreamControlPlan;one selected successful Oracle cannot bypass it.
Ordinary descriptors retain the same rf/co/proxy and completion constraints. -/
def Admitted : ExecutionContext → Prop
  | .single (kernel:=kernel) _=>KernelAdmitted kernel
  | .stream (stages:=stages) trace memory=>
      StreamControlPlan stages ∧
      (∀ snapshot∈trace.snapshots,KernelAdmitted snapshot.kernel) ∧ memory.SourceAdmitted trace ∧ trace.TerminalAligned

end ExecutionContext
end PTX.Model
