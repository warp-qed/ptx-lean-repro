import Common.PTX.Execution.Unified
namespace PTX.Model.Tests.Integer16
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Profile fixtures describe mathematical execution choices. They are not a
claim that CUDA13.2 emits unmasked instructions on sm80. -/
def narrow : MachineProfile:={signedDivisionRounding:=.towardZero}
def retained : MachineProfile :=
  { signedDivisionRounding:=.towardZero,
    integer16Execution:=fun _=>.retain32 }
def narrowedConsumer : MachineProfile :=
  { signedDivisionRounding:=.towardZero,
    integer16Execution:=fun pc=>if pc=3 then .narrow else .retain32 }

def setup : List Instruction:=[
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.move (.unsigned .w16) 1 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.integerBinary .add false .w16 2 (.register 0) (.register 1))⟩]
def finish : List Instruction:=[
  ⟨none,.scalar (.shift false false .w16 3 (.register 2) (.immediate (.bits 32 1)))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 4 (.register 3))⟩,
  ⟨none,.scalar .exit⟩]
def program : List Instruction:=setup++finish
def converted : List Instruction:=setup++
  [⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w16⟩ 2 (.register 2))⟩]++finish
def overwritten : List Instruction:=setup++
  [⟨none,.scalar (.move (.unsigned .w16) 2 (.immediate (.bits 16 0)))⟩]++finish

theorem logical_narrow_result (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program g t narrow memory oracle 6).registers 4=some (.bits 32 32767) := by
  cbv

/-- Extra precision influences the real shared interpreter's subsequent
right shift; no new Oracle answer or assumed read value is used. -/
theorem retained_precision_is_visible (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program g t retained memory oracle 6).registers 4=some (.bits 32 65535) := by
  cbv

theorem explicit_conversion_removes_extra_precision (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run converted g t retained memory oracle 7).registers 4=some (.bits 32 32767) := by
  cbv

theorem static_consumer_boundary_removes_extra_precision (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program g t narrowedConsumer memory oracle 6).registers 4=some (.bits 32 32767) := by
  cbv

theorem overwrite_does_not_reuse_stale_backing (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run overwritten g t retained memory oracle 7).registers 4=some (.bits 32 0) := by
  cbv

theorem retained_execution_exits_without_queries (g : LaunchGeometry) (t : ThreadCoord g)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program g t retained memory oracle 6).status=.exited ∧
      (run program g t retained memory oracle 6).query=0 := ⟨rfl,rfl⟩


/-- Retained precision does not change which16bit half mul.hi selects. -/
theorem high_product_keeps_declared_bit_position :
    (product16Retained .high false 65535 65535).setWidth 16=65534 := rfl

/-- The memory instruction type fixes canonical signed input extension. -/
theorem signed_input_backing_preserves_logical_low_half :
    canonicalInteger16Word (.signed .w16) (.bits 16 65535)=some 4294967295 := rfl

#print axioms retained_precision_is_visible
#print axioms explicit_conversion_removes_extra_precision
#print axioms overwrite_does_not_reuse_stale_backing
end PTX.Model.Tests.Integer16
