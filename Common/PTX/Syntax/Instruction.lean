import Common.PTX.Semantics.IntegerConversion
import Common.PTX.Base.RealFunctions
import Common.PTX.Execution.Launch

namespace PTX.Model

abbrev Register := Nat

inductive SpecialRegister where
  | tidX | tidY | tidZ
  | ntidX | ntidY | ntidZ
  | ctaidX | ctaidY | ctaidZ
  | nctaidX | nctaidY | nctaidZ
  | laneId | warpId | nwarpId | gridId
  deriving DecidableEq, Repr

def specialRegisterValue (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    SpecialRegister → Option Scalar
  | .tidX => some (.bits 32 (BitVec.ofNat 32 thread.localThread.x.val))
  | .tidY => some (.bits 32 (BitVec.ofNat 32 thread.localThread.y.val))
  | .tidZ => some (.bits 32 (BitVec.ofNat 32 thread.localThread.z.val))
  | .ntidX => some (.bits 32 (BitVec.ofNat 32 geometry.blockDim.x))
  | .ntidY => some (.bits 32 (BitVec.ofNat 32 geometry.blockDim.y))
  | .ntidZ => some (.bits 32 (BitVec.ofNat 32 geometry.blockDim.z))
  | .ctaidX => some (.bits 32 (BitVec.ofNat 32 thread.block.x.val))
  | .ctaidY => some (.bits 32 (BitVec.ofNat 32 thread.block.y.val))
  | .ctaidZ => some (.bits 32 (BitVec.ofNat 32 thread.block.z.val))
  | .nctaidX => some (.bits 32 (BitVec.ofNat 32 geometry.gridDim.x))
  | .nctaidY => some (.bits 32 (BitVec.ofNat 32 geometry.gridDim.y))
  | .nctaidZ => some (.bits 32 (BitVec.ofNat 32 geometry.gridDim.z))
  | .laneId => some (.bits 32 (BitVec.ofNat 32 ((geometry.threadId thread).lane.val)))
  | .warpId | .nwarpId => none
  | .gridId => some (.bits 64 (BitVec.ofNat 64 geometry.launch.grid))

inductive Operand where
  | register (id : Register)
  | immediate (value : Scalar)
  | special (register : SpecialRegister)

structure PredicateOperand where
  register : Register
  negate : Bool

inductive FloatRounding where
  | rn | rz | rm | rp
  deriving DecidableEq, Repr

inductive FloatApproximation where
  | precise | approx | full
  deriving DecidableEq, Repr

/-- Qualifiers are retained. Exact-real evaluation abstracts numerical rounding,
approximation error and FTZ as in the paper; saturation remains semantic. -/
structure FloatMode where
  rounding : Option FloatRounding
  approximation : FloatApproximation
  flushToZero : Bool
  saturate : Bool

inductive ProductPart where
  | low | high | wide
  deriving DecidableEq, Repr

/-- Scalar instruction vocabulary currently implemented by the scalar machine.
Memory and collective instruction vocabulary is added before completing the
unified interpreter; this is not an unsupported-opcode escape hatch. -/
inductive ScalarOpcode where
  | move (type : ScalarType) (dst : Register) (source : Operand)
  | integerConvert (conversion : IntegerConversion) (dst : Register) (source : Operand)
  | integerBinary (op : IntegerBinary) (signed : Bool) (width : IntegerWidth)
      (dst : Register) (a b : Operand)
  | integerUnary (op : IntegerUnary) (width : IntegerWidth)
      (dst : Register) (source : Operand)
  | shift (left signed : Bool) (width : IntegerWidth)
      (dst : Register) (a count : Operand)
  | product (part : ProductPart) (signed : Bool) (width : IntegerWidth)
      (dst : Register) (a b : Operand)
  | integerMad (part : ProductPart) (signed : Bool) (width : IntegerWidth)
      (dst : Register) (a b c : Operand)
  | realUnary (op : RealUnary) (format : FloatFormat) (mode : FloatMode)
      (dst : Register) (source : Operand)
  | realBinary (op : RealBinary) (format : FloatFormat) (mode : FloatMode)
      (dst : Register) (a b : Operand)
  | realFma (format : FloatFormat) (mode : FloatMode)
      (dst : Register) (a b c : Operand)
  | compare (comparison : IntegerComparison) (type : ScalarType)
      (dst : Register) (complement : Option Register) (a b : Operand)
      (combine : Option (PredicateBinary × PredicateOperand))
  | select (type : ScalarType) (dst : Register) (a b : Operand)
      (predicate : PredicateOperand)
  | predicateBinary (op : PredicateBinary) (dst : Register)
      (a b : PredicateOperand)
  | branch (target : Nat)
  | exit

structure ScalarInstruction where
  guard : Option PredicateOperand
  opcode : ScalarOpcode

end PTX.Model
