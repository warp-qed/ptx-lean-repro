import Kernels.HopperMatmul.MapRegisterFrameProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem IterationSnapshot.refill_source_maps_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p profile thread (e.execution.oracle thread) index counter tripCount producer entry)
    (registers : ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role))))
    (first second : MachineState)
    (firstEq : first=expectResult p thread (stageIndex counter)
      (refillDispatch counter tripCount producer snapshot.computed.final))
    (da : TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 0) first second)
    (db : TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled) :
    MachineState.readTensorMap2D (e.execution.oracle thread) first.query=.ok (aMap p) ∧
    MachineState.readTensorMap2D (e.execution.oracle thread) second.query=.ok (bMap p) := by
  have firstRegisters (role : Fin 2) :
      first.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role))):=by
    rw [firstEq]
    change (refillDispatch counter tripCount producer snapshot.computed.final).registers (20+role.val)=_
    have n2 : 20+role.val≠2:=by omega
    have n9 : 20+role.val≠9:=by omega
    have n10 : 20+role.val≠10:=by omega
    exact (refill_dispatch_register_frame counter tripCount producer snapshot.computed.final (20+role.val)
      n2 n9 n10).trans ((snapshot.computed.map_register role).trans (registers role))
  have secondB : second.registers 21=some (.bits 64 p.mapB):=
    (congrFun da.registers 21).trans (firstRegisters 1)
  have refilledBefore:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) (e.execution.steps thread)
    (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer) (complete thread)
    (by
      change (runState p profile thread (e.execution.oracle thread)
        (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer)).status=.running
      rw [snapshot.refillRun]
      exact snapshot.refillRunning)
  have refilledInThread : snapshot.refilled.events⊆e.execution.threadEvents thread:=by
    intro event member
    have earlierEvent : event∈(runState p profile thread (e.execution.oracle thread)
        (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer)).events:=by
      rw [snapshot.refillRun]
      exact member
    exact MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p)
      (e.execution.oracle thread) admission.instructions _ (e.execution.steps thread) (by omega) event earlierEvent
  have secondInThread : second.events⊆e.execution.threadEvents thread:=
    fun _ member=>refilledInThread (db.events_subset member)
  refine ⟨?_,?_⟩
  · exact da.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 0
      (refill_tma_map_pointer p thread first 0 (firstRegisters 0)) secondInThread
  · exact db.map_read_of_enabled_laws p profile initial a b pre e admission complete w laws thread _ _ _ 1
      (refill_tma_map_pointer p thread second 1 secondB) refilledInThread

#print axioms IterationSnapshot.refill_source_maps_of_enabled_laws
end HopperMatmul
