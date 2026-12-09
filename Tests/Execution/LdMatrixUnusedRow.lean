import Common.Proof.Execution.Collectives.LdMatrixDataRules
namespace PTX.Model.Tests.LdMatrixUnusedRow
open MachineState

def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨1,1,1⟩,⟨32,1,1⟩,⟨1,1,1⟩⟩
def coord (lane : Fin 32) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨lane,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def owner : CTAId:=(geometry.threadId (coord 31)).cta
def environment : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,
    [⟨.cta owner,.generic,4096,128,by decide,by decide,.shared owner⟩]⟩,
    fun address=>if address.space=.shared owner ∧ address.offset.toNat<128
      then some ⟨0,address.offset.toNat⟩ else none,fun _ => none⟩
def spec : LdMatrixInstruction:=⟨.one,false,.f16,.generic,⟨.immediate (.bits 64 0),0⟩,(fun _=>0),false⟩
def oracle : Oracle:=fun query=>
  match query with
  | 0=>.permutation 2 (EventOrder.identity 2)
  | 1=>.scalar (.packedReal .f16 2 (fun _=>0))
  | 2 | 3=>.scalar (.bits 64 4208)
  | _=>.scalar (.bits 32 0)
noncomputable def access (i : Fin 2) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared owner,BitVec.ofNat 64 (124+2*i.val),2,by decide,by fin_cases i <;> decide⟩,
    realBytes .f16 0⟩
noncomputable def data : LdMatrixData spec :=
  ⟨0,some ⟨.global 0,0⟩,EventOrder.identity 2,fun _ _=>0,access⟩

theorem data_access_valid (i : Fin 2) :
    MachineState.makeMemoryAccess environment (geometry.threadId (coord 31)) .generic
      (BitVec.ofNat 64 (4220+2*i.val)) ⟨2,by decide,realBytes .f16 0⟩ 2=.ok (access i) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) environment (geometry.threadId (coord 31)) .generic
    (BitVec.ofNat 64 (4220+2*i.val)) ⟨2,by decide,realBytes .f16 0⟩ 2
    ⟨.shared owner,BitVec.ofNat 64 (124+2*i.val)⟩
  · fin_cases i <;> rfl
  · decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · intro j
    fin_cases i <;> fin_cases j <;> rfl
  · intro j
    fin_cases i <;> fin_cases j <;> decide

theorem data_valid : data.Valid (MachineState.initial geometry (coord 31))
    (data.next (MachineState.initial geometry (coord 31)) geometry (coord 31))
    geometry (coord 31) environment oracle := by
  refine ⟨rfl,Or.inl rfl,by decide,rfl,rfl,?_,rfl,?_,?_,rfl,rfl⟩
  · intro impossible
    exact False.elim ((by decide :
      ¬(geometry.threadId (coord 31)).lane.val<8*spec.count.registers) impossible)
  · intro i
    fin_cases i
    rfl
  · change ∀ i : Fin 2,ldMatrixDataAccess (MachineState.initial geometry (coord 31)) geometry
      (coord 31) environment oracle spec (fun _ _=>0) i=.ok (access i)
    intro i
    fin_cases i
    · change (MachineState.makeMemoryAccess environment (geometry.threadId (coord 31)) .generic
        4220 ⟨2,by decide,realBytes .f16 0⟩ 2 >>= fun a=>
          if a.footprint.space != .shared owner then
            Except.error (MachineFault.memory "ldmatrix data must belong to the executing CTA")
          else Except.ok a)=.ok (access 0)
      let finish : Except MachineFault (MemoryAccess SymbolicByte) → Except MachineFault (MemoryAccess SymbolicByte) := fun result=>
        result >>= fun a=>if a.footprint.space != .shared owner then
          Except.error (.memory "ldmatrix data must belong to the executing CTA") else Except.ok a
      exact (congrArg finish (data_access_valid 0)).trans rfl
    · change (MachineState.makeMemoryAccess environment (geometry.threadId (coord 31)) .generic
        4222 ⟨2,by decide,realBytes .f16 0⟩ 2 >>= fun a=>
          if a.footprint.space != .shared owner then
            Except.error (MachineFault.memory "ldmatrix data must belong to the executing CTA")
          else Except.ok a)=.ok (access 1)
      let finish : Except MachineFault (MemoryAccess SymbolicByte) → Except MachineFault (MemoryAccess SymbolicByte) := fun result=>
        result >>= fun a=>if a.footprint.space != .shared owner then
          Except.error (.memory "ldmatrix data must belong to the executing CTA") else Except.ok a
      exact (congrArg finish (data_access_valid 1)).trans rfl

/-- With the sm_80+ address rule, lane 31 contributes a result fragment but
does not supply a row for x1. Its generic operand points into global storage. The used data addresses still
resolve to allocated shared bytes and are individually validated. -/
theorem unused_nonshared_row_operand_does_not_fault :
    (MachineState.initial geometry (coord 31)).evalLdMatrix geometry (coord 31) environment oracle spec=
      .ok (data.next (MachineState.initial geometry (coord 31)) geometry (coord 31)) :=
  MachineState.evalLdMatrix_of_data _ _ geometry (coord 31) environment oracle spec data data_valid

theorem supplying_lane_with_nonshared_row_still_rejected :
    (MachineState.initial geometry (coord 7)).evalLdMatrix geometry (coord 7) environment oracle spec=
      .error (.memory "ldmatrix row must belong to the executing CTA") := rfl

/-- The same otherwise unused operand is rejected with the sm_75 rule.
No Oracle answer can make a global address into a valid shared operand. -/
theorem sm75_unused_nonshared_operand_rejected (anyOracle : Oracle) :
    (MachineState.initial geometry (coord 31)).evalLdMatrix geometry (coord 31) environment
      anyOracle {spec with checkAllLaneAddresses:=true}=
      .error (.memory "ldmatrix all-lane address must belong to the executing CTA") := rfl

theorem sm75_unused_shared_operand_checked :
    MachineState.checkLdMatrixAllLaneAddress (MachineState.initial geometry (coord 31))
      geometry (coord 31) environment
      {spec with checkAllLaneAddresses:=true,address:=⟨.immediate (.bits 64 4096),0⟩}
      =.ok () := rfl

theorem sm75_unused_unallocated_shared_operand_rejected :
    MachineState.checkLdMatrixAllLaneAddress (MachineState.initial geometry (coord 31))
      geometry (coord 31) environment
      {spec with checkAllLaneAddresses:=true,space:=.sharedCTA,address:=⟨.immediate (.bits 64 128),0⟩}
      =.error (.memory "unallocated ldmatrix all-lane address") := rfl

#print axioms sm75_unused_nonshared_operand_rejected
#print axioms sm75_unused_shared_operand_checked
#print axioms sm75_unused_unallocated_shared_operand_rejected
#print axioms unused_nonshared_row_operand_does_not_fault
#print axioms supplying_lane_with_nonshared_row_still_rejected
end PTX.Model.Tests.LdMatrixUnusedRow
