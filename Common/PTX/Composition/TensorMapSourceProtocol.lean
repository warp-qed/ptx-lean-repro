import Common.PTX.Semantics.Tma2D
namespace PTX.Model

/-- PTX ISA9.4 §9.7.10.28.5: the descriptor object's storage, distinct from
its tensor-data source and shared destination. Matches the runtime guard. -/
def TensorMapSourceSpace : MemorySpace → Prop
  | .global _ | .constant _ | .kernelParam ..=>True
  | _=>False

/-- Actual input-reader provenance. The map is an arbitrary value obtained
by the real call, never a preferred map or a postcondition. Fixed parameters
consume no Oracle query; ordinary descriptor storage consumes exactly one. -/
def MachineState.TensorMapInputSource (environment : MemoryEnvironment) (issuer : ThreadId)
    (oracle : Oracle) (query : Nat) (raw : BitVec 64) (map : TensorMap2D) (nextQuery : Nat) : Prop :=
  (∃ address payload,
    environment.addressing.entryParameterAddress issuer .generic raw=.ok (some address) ∧
    EntryParameters.readTensorMap environment.entryParameters address=some (map,payload) ∧ nextQuery=query) ∨
  (environment.addressing.entryParameterAddress issuer .generic raw=.ok none ∧
    MachineState.readTensorMap2D oracle query=.ok map ∧ nextQuery=query+1)

/-- Source capability of a successful invocation of the one common TMA
interpreter. Keeps the literal input reader,128-byte access constructor,
64-byte alignment, allowed descriptor storage, descriptor event, actual data
builder and next-state event list. It selects no rf/co,barrier match,Oracle
answer,expected output or freshness property. Full CandidateConstraints
remain separate. Used only after a universal operational provenance proof. -/
def MachineState.TmaSourceProvenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : Tma2DInstruction) : Prop :=
  ∃ raw map firstDataQuery access descriptor barrier effects query x y destination,
    s.memoryPointer geometry thread spec.tensorMap=.ok raw ∧
    MachineState.TensorMapInputSource environment (geometry.threadId thread)
      oracle s.query raw map firstDataQuery ∧
    MachineState.makeMemoryAccess environment (geometry.threadId thread) .generic raw
      ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access ∧
    TensorMapSourceSpace access.footprint.space ∧
    s.tensorMapRead geometry thread environment spec map=.ok descriptor ∧
    descriptor=⟨.asynchronous (geometry.threadId thread) s.instruction 1 0,
      .memory ⟨.gpuThread (geometry.threadId thread),.load,
        ⟨.weak,none,.tensormap⟩,some access,none⟩⟩ ∧
    s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery=
      .ok (query,effects) ∧
    next.events=s.events++tma2DEvents (geometry.threadId thread) s.instruction barrier map descriptor effects ∧
    next.query=query

end PTX.Model
