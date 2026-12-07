import Kernels.HopperMatmulParam.ReadSlotLoopProof
import Kernels.HopperMatmulParam.GraphMemoryRegimeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem StoreTrace.read_slots
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateReadSlots entry → StateReadSlots final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property event operation actual member memoryHere selected
    change event∈_++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact ih property event operation actual old memoryHere selected
    · rw [List.mem_singleton.mp fresh] at memoryHere
      cases memoryHere
      cases selected

theorem read_slots_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateReadSlots state) :
    StateReadSlots (exitState p thread state) := by
  intro event operation access member memoryHere selected
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation access old memoryHere selected

theorem RawExecutionSnapshot.read_slots
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateReadSlots snapshot.output.final := by
  have address:=read_slots_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (snapshot.loop_read_slots a b pre)
  exact read_slots_exit p thread snapshot.output.written (snapshot.output.trace.read_slots address)

theorem graph_read_slot_kind
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat) (event : Event SymbolicByte)
    (here : (w.graph e).event? id=some event)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (selected : operation.read=some access) :
    ReadSlotKind event access := by
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,actual,inThread,eventHere,memoryHere⟩ | ⟨site,inDomain,rfl,observerHere⟩
  · have same:=Option.some.inj (eventHere.symm.trans here)
    subst actual
    obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
    have member : event∈snapshot.output.final.events := by
      change event∈(runState p profile initial thread (e.execution.oracle thread)
        (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    exact snapshot.read_slots a b pre event operation access member memoryHere selected
  · have same:=Option.some.inj (here.symm.trans observerHere)
    rw [same]
    exact Or.inl (by rfl)

#print axioms graph_read_slot_kind
end HopperMatmulParam
