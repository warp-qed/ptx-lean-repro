import Kernels.HopperMatmul.TmaMapSourceProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem EntrySnapshot.prefill_source_maps_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p profile thread (e.execution.oracle thread))
    (a0 b0 a1 : MachineState)
    (da0 : TmaTransfer p thread (e.execution.oracle thread) (initialTmaSpec 0 0)
      (expectResult p thread 0 (prefillEntry p thread (runState p profile thread (e.execution.oracle thread) 4))) a0)
    (db0 : TmaTransfer p thread (e.execution.oracle thread) (initialTmaSpec 0 1) a0 b0)
    (da1 : TmaTransfer p thread (e.execution.oracle thread) (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1)
    (db1 : TmaTransfer p thread (e.execution.oracle thread) (initialTmaSpec 1 1) a1 snapshot.prefill) :
    MachineState.readTensorMap2D (e.execution.oracle thread)
      (expectResult p thread 0 (prefillEntry p thread (runState p profile thread (e.execution.oracle thread) 4))).query=
        .ok (aMap p) ∧
    MachineState.readTensorMap2D (e.execution.oracle thread) a0.query=.ok (bMap p) ∧
    MachineState.readTensorMap2D (e.execution.oracle thread) (expectResult p thread 1 b0).query=.ok (aMap p) ∧
    MachineState.readTensorMap2D (e.execution.oracle thread) a1.query=.ok (bMap p) := by
  let entry:=prefillEntry p thread (runState p profile thread (e.execution.oracle thread) 4)
  have recovered:=entry_parameters_of_enabled_witness p profile initial a b pre e admission complete w laws thread snapshot
  have entryA : entry.registers 20=some (.bits 64 p.mapA):=
    (prefill_entry_parameter p thread _ 0).trans (snapshot.parameterWords.1.trans (by rw [recovered.1]))
  have entryB : entry.registers 21=some (.bits 64 p.mapB):=
    (prefill_entry_parameter p thread _ 1).trans (snapshot.parameterWords.2.1.trans (by rw [recovered.2.1]))
  have readyBefore:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) (e.execution.steps thread) (prefillSteps p thread+6) (complete thread)
    (by
      change (runState p profile thread (e.execution.oracle thread) (prefillSteps p thread+6)).status=.running
      rw [snapshot.readyRun];exact snapshot.readyRunning)
  have prefInThread : snapshot.prefill.events⊆e.execution.threadEvents thread:=by
    intro event member
    have earlierEvent : event∈(runState p profile thread (e.execution.oracle thread) (prefillSteps p thread)).events:=by
      rw [snapshot.prefillRun];exact member
    exact MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p)
      (e.execution.oracle thread) admission.instructions (prefillSteps p thread) (e.execution.steps thread)
      (by omega) event earlierEvent
  have expectSubset : b0.events⊆(expectResult p thread 1 b0).events:=List.subset_append_left _ _
  have b0InThread : b0.events⊆e.execution.threadEvents thread:=
    fun _ member=>prefInThread (db1.events_subset (da1.events_subset (expectSubset member)))
  have a0InThread : a0.events⊆e.execution.threadEvents thread:=fun _ member=>b0InThread (db0.events_subset member)
  have a1InThread : a1.events⊆e.execution.threadEvents thread:=fun _ member=>prefInThread (db1.events_subset member)
  have a0B : a0.registers 21=some (.bits 64 p.mapB):=
    (congrFun da0.registers 21).trans entryB
  have b0A : b0.registers 20=some (.bits 64 p.mapA):=
    (congrFun db0.registers 20).trans ((congrFun da0.registers 20).trans entryA)
  have a1B : a1.registers 21=some (.bits 64 p.mapB):=
    (congrFun da1.registers 21).trans ((congrFun db0.registers 21).trans a0B)
  refine ⟨?_,?_,?_,?_⟩
  · exact da0.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 0
      (initial_tma_map_pointer p thread _ 0 0 entryA) a0InThread
  · exact db0.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 1
      (initial_tma_map_pointer p thread _ 0 1 a0B) b0InThread
  · exact da1.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 0
      (initial_tma_map_pointer p thread _ 1 0 b0A) a1InThread
  · exact db1.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 1
      (initial_tma_map_pointer p thread _ 1 1 a1B) prefInThread

#print axioms EntrySnapshot.prefill_source_maps_of_enabled_laws
end HopperMatmul
