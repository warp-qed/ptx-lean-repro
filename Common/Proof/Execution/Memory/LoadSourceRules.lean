import Common.Proof.Execution.Memory.MemoryDataRules

namespace PTX.Model.MachineState

/-- Only ordinary non-parameter loads obtain a value from the external
Oracle. Fixed entry loads have no such premise or conclusion. -/
theorem readLoadValue_oracle_of_nonparam (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (type : ScalarType) (value : Scalar) (ordinary : space≠.param)
    (source : environment.addressing.entryParameterAddress thread space raw=.ok none)
    (read : readLoadValue environment thread oracle query space raw type=.ok value) :
    oracle query=.scalar value := by
  apply (typed_oracle_value_sound oracle query type value ?_).1
  simpa [readLoadValue,ordinary,source,Except.mapError,bind,Except.bind] using read

#print axioms readLoadValue_oracle_of_nonparam
end PTX.Model.MachineState
