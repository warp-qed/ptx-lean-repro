import Common.PTX.Semantics.Memory
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.PTX.Base.ParameterImageRules
namespace PTX.Model.MachineState

theorem readLoadValue_fixed_oracle_irrelevant (environment : MemoryEnvironment) (thread : ThreadId)
    (first second : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (type : ScalarType) (address : ByteAddress)
    (resolved : environment.addressing.entryParameterAddress thread space raw=.ok (some address)) :
    readLoadValue environment thread first query space raw type=
      readLoadValue environment thread second query space raw type:=by
  by_cases parameter : space=.param
  · subst space; rfl
  · simp [readLoadValue,parameter,resolved,Except.mapError,bind,Except.bind]

theorem readMemoryBytes_fixed_oracle_irrelevant (environment : MemoryEnvironment) (thread : ThreadId)
    (first second : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) (address : ByteAddress)
    (resolved : environment.addressing.entryParameterAddress thread space raw=.ok (some address)) :
    readMemoryBytes environment thread first query space raw size positive=
      readMemoryBytes environment thread second query space raw size positive:=by
  simp [readMemoryBytes,resolved,Except.mapError,bind,Except.bind]

theorem evalLoad_fixed_oracle_irrelevant (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (first second : Oracle)
    (load : ScalarLoad) (raw : BitVec 64) (address : ByteAddress)
    (pointer : s.memoryPointer geometry thread load.address=.ok raw)
    (resolved : environment.addressing.entryParameterAddress (geometry.threadId thread) load.space raw=.ok (some address)) :
    s.evalLoad geometry thread environment first load=s.evalLoad geometry thread environment second load:=by
  simp only [evalLoad,pointer,bind,Except.bind]
  rw [readLoadValue_fixed_oracle_irrelevant environment (geometry.threadId thread)
    first second s.query load.space raw load.type address resolved]
/-- Successful fixed and ordinary byte reads have the requested size; an
absent parameter byte is not fabricated by an Option default. -/
theorem readMemoryBytes_size (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) (payload : EncodedScalar) (nextQuery : Nat)
    (read : readMemoryBytes environment thread oracle query space raw size positive=.ok (payload,nextQuery)) :
    payload.size=size:=by
  cases resolved : environment.addressing.entryParameterAddress thread space raw with
  | error reason=>simp [readMemoryBytes,resolved,Except.mapError,bind,Except.bind] at read
  | ok source=>
    cases source with
    | none=>
      cases bytes : readOracleBytes oracle query size positive with
      | error reason=>simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind] at read
      | ok actual=>
        simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind,pure,Except.pure] at read
        rcases read with ⟨rfl,rfl⟩
        exact (readOracleBytes_sound oracle query size positive actual bytes).1
    | some address=>
      cases bytes : EntryParameters.readBytes environment.entryParameters address size positive with
      | none=>simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind] at read
      | some actual=>
        simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind,pure,Except.pure] at read
        rcases read with ⟨rfl,rfl⟩
        exact (EntryParameters.readBytes_image environment.entryParameters address size positive actual bytes).1

/-- A query is consumed only by an ordinary memory source. -/
def inputQueryIncrement (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) : Nat:=
  match environment.addressing.entryParameterAddress thread space raw with
  | .ok (some _)=>0
  | _=>1

theorem inputNextQuery_eq_add (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (query : Nat) :
    inputNextQuery environment thread space raw query=query+inputQueryIncrement environment thread space raw:=by
  cases resolved : environment.addressing.entryParameterAddress thread space raw with
  | error reason=>simp [inputNextQuery,inputQueryIncrement,resolved]
  | ok source=>cases source <;> simp [inputNextQuery,inputQueryIncrement,resolved]

theorem readMemoryBytes_query (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) (payload : EncodedScalar) (nextQuery : Nat)
    (read : readMemoryBytes environment thread oracle query space raw size positive=.ok (payload,nextQuery)) :
    nextQuery=inputNextQuery environment thread space raw query:=by
  cases resolved : environment.addressing.entryParameterAddress thread space raw with
  | error reason=>simp [readMemoryBytes,resolved,Except.mapError,bind,Except.bind] at read
  | ok source=>
    cases source with
    | none=>
      cases bytes : readOracleBytes oracle query size positive with
      | error reason=>simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind] at read
      | ok actual=>
        simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind,pure,Except.pure] at read
        rcases read with ⟨rfl,rfl⟩
        simp [inputNextQuery,resolved]
    | some address=>
      cases bytes : EntryParameters.readBytes environment.entryParameters address size positive with
      | none=>simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind] at read
      | some actual=>
        simp [readMemoryBytes,resolved,bytes,Except.mapError,bind,Except.bind,pure,Except.pure] at read
        rcases read with ⟨rfl,rfl⟩
        simp [inputNextQuery,resolved]

end PTX.Model.MachineState
