import Kernels.HopperMatmulParam.EntryTensorMapsLoopProof
import Kernels.HopperMatmulParam.InputReadonlyProof
import Common.Proof.Execution.State.ExecutionInitialMemory
import Common.PTX.Composition.Sequential
import Common.Proof.Composition.SequentialTensorMapSourceRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem entry_maps_write_result (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (access : MemoryAccess SymbolicByte)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (RealMemory.writeResult (geometry p) thread state access) := by
  intro event operation member memoryHere proxy profile
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation old memoryHere proxy profile
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases memoryHere
    cases proxy

theorem StoreTrace.entry_maps {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {pointer : BitVec 64} {values : Fin 4 → ℝ}
    {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateEntryTensorMaps p initial entry → StateEntryTensorMaps p initial final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact entry_maps_write_result p initial thread _ access (ih property)

theorem entry_maps_exit (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (property : StateEntryTensorMaps p initial state) :
    StateEntryTensorMaps p initial (exitState p thread state) := by
  intro event operation member memoryHere proxy profile
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation old memoryHere proxy profile

theorem RawExecutionSnapshot.entry_maps {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread oracle steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateEntryTensorMaps p initial snapshot.output.final := by
  have address:=entry_maps_of_events_equal p initial snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
    (snapshot.loop_entry_maps a b pre)
  exact entry_maps_exit p initial thread snapshot.output.written (snapshot.output.trace.entry_maps address)

theorem parameter_byte_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (byte : PhysicalByte) (parameter : (kernel p profile initial).entryParameterByte byte) :
    byte.allocation=3 := by
  obtain ⟨offset,layout⟩:=parameter
  change (if p.launch.device=p.launch.device ∧ p.launch.grid=p.launch.grid ∧
    offset.toNat<p.parameterWindow.size then some ⟨3,offset.toNat⟩ else none)=some byte at layout
  split at layout
  · cases layout;rfl
  · cases layout

/-- Universal classification of actual complete executions. Parameter
read-only behavior is derived from the unchanged source and original Pre.
Neither Consistent, an expected matrix result, nor an Oracle restriction is
needed for this operational protocol fact. -/
theorem execution_immutable_entry_tensor_maps
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ExecutionCandidate (kernel p profile initial)) (complete : e.Complete) :
    e.ImmutableEntryTensorMaps := by
  intro event inExecution operation memoryHere
  obtain ⟨thread,inThread⟩:=(e.event_mem event).mp inExecution
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread (e.oracle thread)
    (e.steps thread) (complete thread)
  have member : event∈snapshot.output.final.events := by
    change event∈(runState p profile initial thread (e.oracle thread) (e.steps thread)).events at inThread
    simpa only [snapshot.completedRun] using inThread
  constructor
  · intro proxy
    exact snapshot.entry_maps a b pre event operation member memoryHere proxy profile
  · intro access write byte value written parameter
    have allocation:=parameter_byte_allocation p profile initial byte parameter
    have spaces:=snapshot.write_spaces a b pre event operation access member memoryHere write
    cases space : access.footprint.space <;> simp only [space,WritableSpace] at spaces
    case global device=>
      have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre thread (e.oracle thread)
      have output:=snapshot.global_write_allocation (complete thread) a b pre recovered.2.2.1
        event operation access member memoryHere write ⟨device,space⟩ byte value written
      omega
    case shared owner=>
      have shared:=shared_write_allocation p initial access owner space byte value written
      omega

/-- This stage retains its captured immutable host image and receives only
persistent global data from its predecessor. It uses the existing program,
geometry, environment and unified consistency model. -/
noncomputable def sequentialStage (p : Params) (profile : MachineProfile)
    (privateInitial : InitialMemory) : SequentialStage :=
  ⟨program,geometry p,profile,memory p privateInitial,privateInitial⟩

/-- All incoming maps and all complete actual executions, rather than one
chosen execution, satisfy the immutable-entry tensor-map protocol. Rebasing
the byte-graph initial map preserves operational traces because the captured
launch environment is identical. No consistency transport is asserted here. -/
theorem sequential_entry_tensor_map_protocol
    (p : Params) (profile : MachineProfile) (privateInitial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p privateInitial a b) :
    (sequentialStage p profile privateInitial).entryTensorMapProtocol := by
  intro incoming e complete
  let original : ExecutionCandidate (kernel p profile privateInitial):=
    e.rebaseInitial privateInitial
  have originalComplete : original.Complete:=complete
  have property:=execution_immutable_entry_tensor_maps p profile privateInitial a b pre
    original originalComplete
  exact property

theorem sequential_protocol_supported
    (p : Params) (profile : MachineProfile) (privateInitial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p privateInitial a b) :
    (sequentialStage p profile privateInitial).protocolSupported :=
  (sequentialStage p profile privateInitial).represented_tensor_maps_supported

#print axioms RawExecutionSnapshot.entry_maps
#print axioms parameter_byte_allocation
#print axioms execution_immutable_entry_tensor_maps
#print axioms sequential_entry_tensor_map_protocol
#print axioms sequential_protocol_supported
end HopperMatmulParam
