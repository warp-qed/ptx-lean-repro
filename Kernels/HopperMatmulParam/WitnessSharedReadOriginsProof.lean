import Kernels.HopperMatmulParam.WitnessEntryNonSharedReadsProof
import Kernels.HopperMatmulParam.ComputeActualInputBindingProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Exhaustive source evidence for shared reads, on the given actual graph.
No read, issue, matching edge or acceptance condition is added. -/
def StateSharedReadOrigins (p : Params) (initial : InitialMemory)
    (g : ExecutionGraph SymbolicByte) (state : MachineState) : Prop :=
  ∀ event operation access,event∈state.events → event.memory?=some operation →
    operation.read=some access → ∀ byte value,
      access.atPhysical (memory p initial).layout byte value → byte.allocation=6 →
      ∃ (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n) (slot : Nat),
        g.wgmmaIssue? id=some (point,⟨multiplySpec.n,record⟩) ∧ slot < 9 ∧
        event.origin=.asynchronous point.thread point.instruction 0 slot

section
variable {g : ExecutionGraph SymbolicByte}

theorem nonshared_reads_shared_read_origins
    (p : Params) (initial : InitialMemory) (state : MachineState)
    (property : StateNonSharedReads p initial state) :
    StateSharedReadOrigins p initial g state := by
  intro event operation access member memoryHere selected byte value physical allocation
  exact False.elim (property event operation access member memoryHere selected byte value physical allocation)

theorem shared_read_origins_of_events_equal
    (p : Params) (initial : InitialMemory) (first last : MachineState)
    (same : last.events=first.events) (property : StateSharedReadOrigins p initial g first) :
    StateSharedReadOrigins p initial g last := by
  rw [StateSharedReadOrigins,same]
  exact property

theorem expect_shared_read_origins
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g (expectResult p thread stage state) := by
  intro event operation access member memoryHere selected byte value physical allocation
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical allocation
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem poll_shared_read_origins
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState)
    (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g (pollResult p thread counter success state) := by
  intro event operation access member memoryHere selected byte value physical allocation
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member <;>
    rcases member with old | rfl
  all_goals first
    | exact property event operation access old memoryHere selected byte value physical allocation
    | cases memoryHere

theorem wait_trace_shared_read_origins
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateSharedReadOrigins p initial g entry → StateSharedReadOrigins p initial g final := by
  induction trace with
  | success state answer =>
    intro property
    exact poll_shared_read_origins p initial thread counter true state property
  | retry state count final answer tail ih =>
    intro property
    exact ih (poll_shared_read_origins p initial thread counter false state property)

theorem computed_controls_shared_read_origins
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (property : StateSharedReadOrigins p initial g issued) :
    StateSharedReadOrigins p initial g (computedState p thread issued) := by
  intro event operation access member memoryHere selected byte value physical allocation
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance] at member
  rcases member with old | rfl | rfl | rfl | rfl | rfl | rfl
  · exact property event operation access old memoryHere selected byte value physical allocation
  all_goals cases memoryHere

theorem multiply_shared_read_origins
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O)
    (id : Nat)
    (operationHere : g.wgmmaIssue? id=some
      (⟨(geometry p).threadId thread,state.instruction,0,0⟩,⟨multiplySpec.n,data.record state⟩))
    (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g next := by
  intro event operation access member memoryHere selected byte value physical allocation
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | op | issue) | aRead) | bRead
  · exact property event operation access old memoryHere selected byte value physical allocation
  · subst event;cases memoryHere
  · subst event;cases memoryHere
  · obtain ⟨slot,bound,origin⟩:=MachineState.readWgmmaA_slot_bound state (geometry p) thread
      (memory p initial) O multiplySpec data.a valid.aInputs event aRead
    exact ⟨id,_,data.record state,slot,operationHere,by omega,origin⟩
  · obtain ⟨i,inRange,rfl⟩:=List.mem_map.mp bRead
    refine ⟨id,_,data.record state,8+i.val,operationHere,?_,rfl⟩
    have bound:=i.isLt
    change i.val < 1 at bound
    omega

theorem compute_shared_read_origins
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry)
    (id : Nat)
    (operationHere : g.wgmmaIssue? id=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩))
    (property : StateSharedReadOrigins p initial g entry) :
    StateSharedReadOrigins p initial g snapshot.final := by
  have staged := shared_read_origins_of_events_equal p initial entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 property
  have waited := wait_trace_shared_read_origins snapshot.trace staged
  have inputs := shared_read_origins_of_events_equal p initial snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waited
  exact computed_controls_shared_read_origins p initial thread snapshot.issued
    (multiply_shared_read_origins p initial thread O _ _ snapshot.data snapshot.valid id operationHere inputs)

theorem transfer_shared_read_origins
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (facts : TransferAccessFacts p initial thread state next spec slice stage role
      (fun element=>matrixCopyPayload p initial slice.val role element.val))
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g next := by
  intro event operation access member memoryHere selected byte value physical allocation
  rcases TransferAccessFacts.read_old_or_initial p initial a b pre thread state next spec slice stage role
    facts knownMap event member operation access memoryHere selected byte value physical with old | fresh
  · exact property event operation access old memoryHere selected byte value physical allocation
  · rcases fresh.1 with actual | actual | actual <;> omega
end
#print axioms multiply_shared_read_origins
#print axioms compute_shared_read_origins
#print axioms transfer_shared_read_origins
end HopperMatmulParam.Witness
