import Tests.Execution.Integer16

namespace PTX.Model.Tests.Integer16Operations
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- Only the consumer atPC2 normalizes its16-bit data operands.
The producer still retains its extra precision. -/
def normalizedConsumer : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
    integer16Execution:=fun pc=>if pc=2 then .canonicalInputs32 else .retain32}

def highProduct : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.integerBinary .add false .w16 1 (.register 0) (.register 0))⟩,
  ⟨none,.scalar (.product .high false .w16 2 (.register 1) (.register 1))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 3 (.register 2))⟩,
  ⟨none,.scalar .exit⟩]

def equality : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.integerBinary .add false .w16 1 (.register 0) (.immediate (.bits 16 1)))⟩,
  ⟨none,.scalar (.compare .eq (.unsigned .w16) 2 none
    (.register 1) (.immediate (.bits 16 0)) none)⟩,
  ⟨none,.scalar .exit⟩]

/-- The unnormalized physical131070 squared exposes a different high half
from the nominal65534 squared. This is a model-profile boundary. -/
theorem retained_high_product_observes_extra_operand_bits
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run highProduct geometry thread Integer16.retained memory oracle 5).registers 3=
      some (.bits 32 65528) := by cbv

theorem normalized_high_product_uses_nominal_operands
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run highProduct geometry thread normalizedConsumer memory oracle 5).registers 3=
      some (.bits 32 65532) := by cbv

/-- A nominal zero with retained physical65536 can fail an unnormalized
promoted equality test;normalized inputs restore nominal comparison. -/
theorem retained_equality_observes_extra_operand_bits
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run equality geometry thread Integer16.retained memory oracle 4).registers 2=
      some (.predicate false) := by cbv

theorem normalized_equality_uses_nominal_operands
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run equality geometry thread normalizedConsumer memory oracle 4).registers 2=
      some (.predicate true) := by cbv

#print axioms retained_high_product_observes_extra_operand_bits
#print axioms normalized_high_product_uses_nominal_operands
#print axioms retained_equality_observes_extra_operand_bits
#print axioms normalized_equality_uses_nominal_operands

/-- Retained multiplication creates physical0xfffe0001,nominal1.
The following u32 count17 distinguishes nominal16 from full32 clamping. -/
def largeCount : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.product .low false .w16 1 (.register 0) (.register 0))⟩,
  ⟨none,.scalar (.shift false false .w16 2 (.register 1) (.immediate (.bits 32 17)))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 3 (.register 2))⟩,
  ⟨none,.scalar .exit⟩]

def physicalCount : MachineProfile :=
  {signedDivisionRounding:=.towardZero,integer16Execution:=fun _=>.physical32}

def normalizedPhysicalCount : MachineProfile :=
  {signedDivisionRounding:=.towardZero,integer16Execution:=fun pc=>
    if pc=2 then {Integer16Execution.physical32 with canonicalArithmeticInput0:=true}
    else .physical32}

theorem nominal_count_boundary (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run largeCount geometry thread Integer16.retained memory oracle 5).registers 3=
      some (.bits 32 65534) := by cbv

theorem physical_count_preserves_full_shift (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run largeCount geometry thread physicalCount memory oracle 5).registers 3=
      some (.bits 32 32767) := by cbv

theorem normalized_physical_count_removes_high_bits
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run largeCount geometry thread normalizedPhysicalCount memory oracle 5).registers 3=
      some (.bits 32 0) := by cbv

theorem physical_count_complete_without_queries
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run largeCount geometry thread physicalCount memory oracle 5).status=.exited ∧
      (run largeCount geometry thread physicalCount memory oracle 5).query=0 := by
  constructor <;> cbv

#print axioms physical_count_preserves_full_shift
#print axioms physical_count_complete_without_queries
end PTX.Model.Tests.Integer16Operations
