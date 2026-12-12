import Tests.Execution.Integer16
import Common.Proof.Values.Integer16MaskingRules

namespace PTX.Model.Tests.Integer16Masking
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- PC3 canonicalizes its operands but keeps its32bit result. Other PCs
retain precision. The profile cannot inspect data,thread or Oracle. -/
def maskedInputs : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
   integer16Execution:=fun pc=>if pc=3 then .canonicalInputs32 else .retain32}

def maskedResult : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
   integer16Execution:=fun pc=>if pc=3 then .canonicalResult32 else .retain32}

def setupCode : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.integerBinary .add false .w16 1 (.register 0) (.register 0))⟩,
  ⟨none,.scalar (.shift false false .w16 2 (.register 1) (.immediate (.bits 32 16)))⟩]

def program : List Instruction := setupCode++[
  ⟨none,.scalar (.integerBinary .add false .w16 3 (.register 1) (.register 1))⟩,
  ⟨none,.scalar (.shift false false .w16 4 (.register 3) (.immediate (.bits 32 2)))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 5 (.register 2))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 6 (.register 4))⟩,
  ⟨none,.scalar .exit⟩]

/-- Producer precision remains observable as1 at r5,while the separately
masked consumer inputs produce a retained131068 and r6=32767. -/
theorem independent_input_mask_visible (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program geometry thread maskedInputs memory oracle 8).registers 5=some (.bits 32 1) ∧
    (run program geometry thread maskedInputs memory oracle 8).registers 6=some (.bits 32 32767) := by
  constructor <;> cbv

theorem all_retained_has_different_consumer_result
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program geometry thread Integer16.retained memory oracle 8).registers 6=
      some (.bits 32 65535) := by
  cbv

/-- A result mask acts after promoted arithmetic and leaves its producer
unchanged;this differs from independently masking just the inputs. -/
theorem independent_result_mask_visible (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program geometry thread maskedResult memory oracle 8).registers 5=some (.bits 32 1) ∧
    (run program geometry thread maskedResult memory oracle 8).registers 6=some (.bits 32 16383) := by
  constructor <;> cbv

def onlyFirstInput : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
   integer16Execution:=fun pc=>if pc=3 then
      {Integer16Execution.retain32 with canonicalArithmeticInput0:=true}
    else .retain32}

/-- Only operand0 is canonicalized:65534+131070=196604. -/
theorem input_positions_are_independent (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program geometry thread onlyFirstInput memory oracle 8).registers 6=
      some (.bits 32 49151) := by
  cbv

def truncated : List Instruction := setupCode++[
  ⟨none,.scalar (.integerBinary .add false .w16 3 (.register 1) (.register 1))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w16⟩ 3 (.register 3))⟩,
  ⟨none,.scalar (.shift false false .w16 4 (.register 3) (.immediate (.bits 32 2)))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 6 (.register 4))⟩,
  ⟨none,.scalar .exit⟩]

theorem explicit_conversion_still_truncates (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run truncated geometry thread maskedInputs memory oracle 8).registers 6=
      some (.bits 32 16383) := by
  cbv

def signedProgram : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.integerBinary .add true .w16 1 (.register 0) (.register 0))⟩,
  ⟨none,.scalar (.shift false false .w16 2 (.register 1) (.immediate (.bits 32 16)))⟩,
  ⟨none,.scalar (.integerConvert ⟨false,.w16,false,.w32⟩ 3 (.register 2))⟩,
  ⟨none,.scalar .exit⟩]
def signedInputs : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
   integer16Execution:=fun pc=>if pc=1 then .canonicalInputs32 else .retain32}

theorem input_mask_sign_extends_signed16 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run signedProgram geometry thread signedInputs memory oracle 5).registers 3=
      some (.bits 32 65535) := by
  cbv

theorem masked_execution_exits_without_queries
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run program geometry thread maskedInputs memory oracle 8).status=.exited ∧
      (run program geometry thread maskedInputs memory oracle 8).query=0 := by
  constructor <;> cbv

def wideProgram : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 65535)))⟩,
  ⟨none,.scalar (.move (.unsigned .w32) 1 (.immediate (.bits 32 65536)))⟩,
  ⟨none,.scalar (.integerMad .wide false .w16 2 (.register 0) (.register 0) (.register 1))⟩,
  ⟨none,.scalar .exit⟩]
def allMasks : MachineProfile :=
  {signedDivisionRounding:=.towardZero,
   integer16Execution:=fun _=>
     {Integer16Execution.canonicalInputs32 with canonicalArithmeticResult:=true}}

/-- A mad.wide.u16 accumulator and result are DECLARED32bit:neither may
be truncated by a16bit input/result masking choice. -/
theorem wide_accumulator_and_result_are_not_masked
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run wideProgram geometry thread allMasks memory oracle 4).registers 2=
      some (.bits 32 4294901761) := by
  cbv

def countProgram : List Instruction := [
  ⟨none,.scalar (.move (.unsigned .w16) 0 (.immediate (.bits 16 1)))⟩,
  ⟨none,.scalar (.shift true false .w16 1 (.register 0) (.immediate (.bits 32 65537)))⟩,
  ⟨none,.scalar .exit⟩]

theorem shift_count_remains_u32 (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) :
    (run countProgram geometry thread allMasks memory oracle 3).registers 1=
      some (.bits 16 0) := by
  cbv

#print axioms wide_accumulator_and_result_are_not_masked
#print axioms shift_count_remains_u32

#print axioms independent_input_mask_visible
#print axioms independent_result_mask_visible
#print axioms input_positions_are_independent
#print axioms explicit_conversion_still_truncates
#print axioms input_mask_sign_extends_signed16
#print axioms masked_execution_exits_without_queries
end PTX.Model.Tests.Integer16Masking
