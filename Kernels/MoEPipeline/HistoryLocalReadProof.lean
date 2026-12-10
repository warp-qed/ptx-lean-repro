import Kernels.MoEPipeline.HistoryWriteRegionsProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false

theorem history_readonly_byte_resolves {cfg : Config} {profile : MachineProfile}
    (trace : SequentialTrace (stages cfg profile) initial final) (stage : Nat)
    (byte : PhysicalByte) (input : IsReadOnlyInputByte byte) :
    historyMemoryPlan.resolve trace stage byte=some byte := by
  have small : byte.allocation<10 := by unfold IsReadOnlyInputByte at input;omega
  have persistent : byte.allocation≠3 := by unfold IsReadOnlyInputByte at input;omega
  cases byte with
  | mk allocation offset=>
    simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,historyMemoryPlan,
      small,persistent,SequentialAllocationLifetime.activeAt,bind,Option.bind]

/-- A real local read at an actual snapshot index is mapped into the same
common graph and constrained by the stream's one incoming W0. The local
snapshot is not filtered by a local Consistent predicate. -/
theorem actual_history_snapshot_readonly_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (stage : Nat) (snapshot : SequentialSnapshot) (found : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (byte : PhysicalByte) (input : IsReadOnlyInputByte byte)
    (value : SymbolicByte)
    (reading : (snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.reads localId.val byte value) :
    value=initial byte := by
  have actual:= (SequentialTrace.reads_at_stage trace stage snapshot found localId byte value w.rf w.co w.sc).mpr reading
  have located:=SequentialTrace.locate_at_stage trace stage snapshot found localId
  have globalReading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads
      (trace.offset stage+localId.val) byte value :=
    (historyMemoryPlan.graph_reads_at_location trace w.rf w.co w.sc _ _ located byte value).mpr
      ⟨byte,history_readonly_byte_resolves trace stage byte input,actual⟩
  exact actual_history_readonly_input_value cfg profile valid trace complete w checks
    (trace.offset stage+localId.val) byte input value globalReading

#print axioms history_readonly_byte_resolves
#print axioms actual_history_snapshot_readonly_value
end MoEPipeline
