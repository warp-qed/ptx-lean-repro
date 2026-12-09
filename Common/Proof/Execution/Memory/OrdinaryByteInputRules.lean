import Common.PTX.Semantics.Memory
namespace PTX.Model.MachineState
/-- An ordinary-data lookup uses the Oracle and advances its cursor. The
actual source classifier is required; fixed entry bytes are not covered. -/
theorem readMemoryBytes_ordinary_success (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) (payload : EncodedScalar) (nextQuery : Nat)
    (ordinary : environment.addressing.entryParameterAddress thread space raw=.ok none)
    (read : readMemoryBytes environment thread oracle query space raw size positive=
      .ok (payload,nextQuery)) :
    readOracleBytes oracle query size positive=.ok payload ∧ nextQuery=query+1:=by
  rw [readMemoryBytes_ordinary environment thread oracle query space raw size positive ordinary] at read
  cases source : readOracleBytes oracle query size positive with
  | error fault=>simp [source,Except.map] at read
  | ok actual=>
    simp [source,Except.map] at read
    rcases read with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
#print axioms readMemoryBytes_ordinary_success
end PTX.Model.MachineState
