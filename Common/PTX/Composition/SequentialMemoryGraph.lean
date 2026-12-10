import Common.PTX.Composition.SequentialMemory
import Common.PTX.Composition.SequentialTraceGraph

namespace PTX.Model.SequentialMemoryPlan
variable {stages : List SequentialStage} {incoming final : InitialMemory}

/-- Each original event uses its own launch layout and the corresponding
live allocation identity. Invalid/missing origins resolve to no physical byte. -/
noncomputable def eventContexts (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (id : Nat) : Layout :=
  match trace.locate id with
  | none=>fun _=>none
  | some located=>plan.layout trace located.stage located.layout

/-- Allocation-aware realization of the SAME common ExecutionGraph. The
original event records, clocks, participants and proxies are unchanged.
No new Consistent predicate, source choice or output computation is introduced. -/
noncomputable def graph (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  {events:=trace.events,layout:=plan.layout trace 0 trace.firstLayout,
   initial:=plan.initialImage trace,rf:=rf,co:=co,sc:=sc,
   eventLayouts:=some (plan.eventContexts trace)}

/-- A partial mapping cannot silently drop an actual access from the graph.
This is a separate allocation-admission obligation, not any memory axiom or
an extra Pre assumed by an existing Kernel correctness theorem. -/
def Covers (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final) : Prop :=
  ∀ id located operation byte value,
    trace.locate id=some located → located.event.memory?=some operation →
    (operation.reads located.layout byte value ∨ operation.writes located.layout byte value) →
    (plan.resolve trace located.stage byte).isSome

end PTX.Model.SequentialMemoryPlan
