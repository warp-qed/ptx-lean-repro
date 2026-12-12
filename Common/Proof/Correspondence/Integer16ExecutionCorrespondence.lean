import Common.Proof.Correspondence.Integer16ShiftSpecification

namespace PTX.Model.MachineState
open Integer16Correspondence
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Actual promoted product execution has the nominal product result when
its two16-bit operands are normalized. Physical producer words and output
mask choices remain arbitrary. No Oracle assumption is introduced. -/
theorem evalScalar_canonical16_product
    (state result : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (part : ProductPart) (signed : Bool) (dst : Register) (first second : Operand)
    (a b : BitVec 16)
    (promoted : profile.retainInteger16 state.pc=true)
    (input0 : profile.maskInteger16Input state.pc 0=true)
    (input1 : profile.maskInteger16Input state.pc 1=true)
    (read0 : state.operand geometry thread first=.ok (.bits 16 a))
    (read1 : state.operand geometry thread second=.ok (.bits 16 b))
    (success : state.evalScalar geometry thread profile oracle
      (.product part signed .w16 dst first second)=.ok result) :
    result.registers dst=some (.bits (productWidth part 16) (productBits part signed a b)) := by
  cases part <;>
    simp [evalScalar,promoted,input0,input1,read0,read1,
      integer16ArithmeticWord,bits,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at success
  case low=>
    rw [←success]
    simp only [writeInteger16,write,put,ite_true]
    rw [integer16Result_preserves_nominal_low_half]
    exact congrArg (fun word : BitVec 16=>some (Scalar.bits 16 word))
      (canonical_product .low signed a b)
  case high=>
    rw [←success]
    simp only [writeInteger16,write,put,ite_true]
    rw [integer16Result_preserves_nominal_low_half]
    exact congrArg (fun word : BitVec 16=>some (Scalar.bits 16 word))
      (canonical_product .high signed a b)
  case wide=>
    rw [←success]
    simp only [write,put,ite_true]
    have equality:=canonical_product .wide signed a b
    simp only [productWidth,BitVec.setWidth_eq] at equality
    exact congrArg (fun word : BitVec 32=>some (Scalar.bits 32 word)) equality

/-- The scalar interpreter consumes the count asu32 and yields the nominal
16-bit shift result under canonical input normalization, independently of
the producer's backing and of output normalization. -/
theorem evalScalar_canonical16_shift
    (state result : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (left signed : Bool) (dst : Register) (source countSource : Operand)
    (a : BitVec 16) (count : BitVec 32)
    (promoted : profile.retainInteger16 state.pc=true)
    (input0 : profile.maskInteger16Input state.pc 0=true)
    (read0 : state.operand geometry thread source=.ok (.bits 16 a))
    (readCount : state.operand geometry thread countSource=.ok (.bits 32 count))
    (success : state.evalScalar geometry thread profile oracle
      (.shift left signed .w16 dst source countSource)=.ok result) :
    result.registers dst=some (.bits 16 (integerShift left signed a count)) := by
  simp [evalScalar,promoted,input0,read0,readCount,integer16ArithmeticWord,bits,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at success
  rw [←success]
  simp only [writeInteger16,write,put,ite_true]
  rw [integer16Result_preserves_nominal_low_half]
  exact congrArg (fun word : BitVec 16=>some (Scalar.bits 16 word))
    (canonical_promoted_shift (profile.integer16Execution state.pc).physicalShiftCount left signed a count)

/-- All six represented comparisons through actual setp execution (without
an additional Boolean combine or second destination) agree on normalized
signed/unsigned operands, including arbitrary retained producer backing. -/
theorem evalScalar_canonical16_compare
    (state result : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (op : IntegerComparison) (signed : Bool) (dst : Register) (first second : Operand)
    (a b : BitVec 16)
    (promoted : profile.retainInteger16 state.pc=true)
    (input0 : profile.maskInteger16Input state.pc 0=true)
    (input1 : profile.maskInteger16Input state.pc 1=true)
    (read0 : state.operand geometry thread first=.ok (.bits 16 a))
    (read1 : state.operand geometry thread second=.ok (.bits 16 b))
    (success : state.evalScalar geometry thread profile oracle
      (.compare op (if signed then .signed .w16 else .unsigned .w16)
        dst none first second none)=.ok result) :
    result.registers dst=some (.predicate (integerCompare op signed a b)) := by
  cases signed <;>
    simp [evalScalar,promoted,input0,input1,read0,read1,integer16ArithmeticWord,
      integer16Signed,bits,combinePredicates,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at success
  all_goals
    rw [←success]
    simp only [write,put,ite_true]
    exact congrArg (fun value=>some (Scalar.predicate value))
      (canonical_compare op _ a b)

#print axioms evalScalar_canonical16_product
#print axioms evalScalar_canonical16_shift
#print axioms evalScalar_canonical16_compare
end PTX.Model.MachineState
