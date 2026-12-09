import Common.Proof.Execution.Memory.LoadSourceRules
import Common.PTX.Base.ParameterImageRules

namespace PTX.Model.MachineState

theorem readLoadValue_parameter_source (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (raw : BitVec 64) (type : ScalarType) (value : Scalar)
    (address : ByteAddress)
    (resolved : environment.addressing.resolve thread .param raw=some address)
    (kind : ∃ device grid,address.space=.kernelParam device grid)
    (read : readLoadValue environment thread oracle query .param raw type=.ok value) :
    ∃ payload,EntryParameters.readValue environment.entryParameters address type=some (value,payload) := by
  rcases kind with ⟨device,grid,kind⟩
  simp only [readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure,kind] at read
  cases source : EntryParameters.readValue environment.entryParameters address type with
  | none=>simp [source] at read
  | some pair=>
    rcases pair with ⟨actual,payload⟩
    have same : actual=value:=by simpa [source] using read
    cases same
    exact ⟨payload,rfl⟩

#print axioms readLoadValue_parameter_source
end PTX.Model.MachineState
