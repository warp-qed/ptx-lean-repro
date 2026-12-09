import Common.PTX.Semantics.Memory
namespace PTX.Model.MachineState
/-- Ordinary-load cursor from the actual resolved operand and input source.
The premise distinguishes ordinary data from immutable parameter aliases. -/
theorem loadNextQuery_of_ordinary (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (load : ScalarLoad)
    (raw : BitVec 64) (nonparam : load.space≠.param)
    (pointer : s.memoryPointer geometry thread load.address=.ok raw)
    (ordinary : environment.addressing.entryParameterAddress (geometry.threadId thread) load.space raw=.ok none) :
    s.loadNextQuery geometry thread environment load=s.query+1:=by
  unfold loadNextQuery
  rw [ite_eq_right nonparam,pointer]
  simp [inputNextQuery,ordinary]
#print axioms loadNextQuery_of_ordinary
end PTX.Model.MachineState
