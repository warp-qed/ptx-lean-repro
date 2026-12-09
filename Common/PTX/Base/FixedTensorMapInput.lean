import Common.PTX.Semantics.Memory
import Common.PTX.Base.ParameterTensorMapInput
namespace PTX.Model.MachineState

/-- Ordinary global/constant tensor maps keep their external candidate value.
This is not the path for an entry-parameter object or its ABI aliases. -/
def readTensorMap2D (oracle : Oracle) (query : Nat) : Except MachineFault TensorMap2D:=
  match oracle query with
  | .tensorMap2D map=>.ok map
  | _=>.error .oracleType

/-- Shared source selection for all callers: immutable launch descriptors
are reconstructed from their input bytes and consume no query; ordinary
storage retains the Oracle and advances by one. Missing fixed inputs fail. -/
noncomputable def readTensorMapInput (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64) :
    Except MachineFault (TensorMap2D × Nat):=do
  let parameter←(environment.addressing.entryParameterAddress thread space raw).mapError MachineFault.memory
  match parameter with
  | some address=>
    match EntryParameters.readTensorMap environment.entryParameters address with
    | some (map,_)=>pure (map,query)
    | none=>throw (.memory "missing or malformed kernel launch tensor-map parameter")
  | none=>do
    let map←readTensorMap2D oracle query
    pure (map,query+1)

theorem readTensorMapInput_fixed (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (address : ByteAddress) (map : TensorMap2D) (payload : EncodedScalar)
    (resolved : environment.addressing.entryParameterAddress thread space raw=.ok (some address))
    (input : EntryParameters.readTensorMap environment.entryParameters address=some (map,payload)) :
    readTensorMapInput environment thread oracle query space raw=.ok (map,query):=by
  simp [readTensorMapInput,resolved,input,bind,Except.bind,pure,Except.pure,Except.mapError]

theorem readTensorMapInput_ordinary (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (ordinary : environment.addressing.entryParameterAddress thread space raw=.ok none) :
    readTensorMapInput environment thread oracle query space raw=
      (readTensorMap2D oracle query).map (fun map=>(map,query+1)):=by
  simp only [readTensorMapInput,ordinary,Except.mapError,bind,Except.bind]
  cases readTensorMap2D oracle query <;> rfl
/-- Ordinary-map specialization. Unlike the former unconditional Oracle
claim, this has the actual checked source classification as its premise. -/
theorem readTensorMapInput_ordinary_success (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (map : TensorMap2D) (nextQuery : Nat)
    (ordinary : environment.addressing.entryParameterAddress thread space raw=.ok none)
    (read : readTensorMapInput environment thread oracle query space raw=.ok (map,nextQuery)) :
    readTensorMap2D oracle query=.ok map ∧ nextQuery=query+1:=by
  rw [readTensorMapInput_ordinary environment thread oracle query space raw ordinary] at read
  cases source : readTensorMap2D oracle query with
  | error reason=>simp [source,Except.map] at read
  | ok actual=>
      simp [source,Except.map] at read
      rcases read with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
end PTX.Model.MachineState
