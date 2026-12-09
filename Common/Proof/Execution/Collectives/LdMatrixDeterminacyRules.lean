import Common.Proof.Execution.Collectives.LdMatrixDataRules

namespace PTX.Model.MachineState
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Successful data evidence for one actual interpreter call is unique,
including an unused row-header address: rawPointer still binds that header.
This is derived from existing Valid fields, not a model constraint. -/
theorem LdMatrixData.valid_unique {spec : LdMatrixInstruction}
    (first second : LdMatrixData spec) (s nextFirst nextSecond : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (validFirst : first.Valid s nextFirst geometry thread environment oracle)
    (validSecond : second.Valid s nextSecond geometry thread environment oracle) :
    first=second := by
  have raw : first.raw=second.raw:=
    Except.ok.inj (validFirst.rawPointer.symm.trans validSecond.rawPointer)
  have address : first.address=second.address:=by
    have resolved:=validFirst.addressResolved
    rw [raw] at resolved
    exact resolved.symm.trans validSecond.addressResolved
  have order : first.order=second.order:=
    Except.ok.inj (validFirst.queryOrder.symm.trans validSecond.queryOrder)
  have values : first.values=second.values:=by
    funext i
    exact Except.ok.inj ((validFirst.values i).symm.trans (validSecond.values i))
  have accesses : first.accesses=second.accesses:=by
    funext i
    have access:=validFirst.accesses i
    rw [values] at access
    exact Except.ok.inj (access.symm.trans (validSecond.accesses i))
  cases first
  cases second
  cases raw
  cases address
  cases order
  cases values
  cases accesses
  rfl

theorem LdMatrixData.valid_next_unique {spec : LdMatrixInstruction}
    (first second : LdMatrixData spec) (s nextFirst nextSecond : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (validFirst : first.Valid s nextFirst geometry thread environment oracle)
    (validSecond : second.Valid s nextSecond geometry thread environment oracle) :
    nextFirst=nextSecond := by
  have data:=LdMatrixData.valid_unique first second s nextFirst nextSecond geometry thread environment oracle
    validFirst validSecond
  rw [validFirst.nextState,validSecond.nextState,data]

#print axioms LdMatrixData.valid_unique
#print axioms LdMatrixData.valid_next_unique
end PTX.Model.MachineState
