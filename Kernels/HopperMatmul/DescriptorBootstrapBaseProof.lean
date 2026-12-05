import Kernels.HopperMatmul.WitnessExecutionProof
import Common.PTX.TmaElementForwardRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A launch instance of the UNCHANGED original kernel and original Pre.
This is a core-semantic investigation,not a replacement verified variant. -/
def params : Params:={demoParams with slices:=2}

def inputBuffer (role : Fin 2) : Buffer:=if role.val=0 then .a else .b

def elementCount (role : Fin 2) : Nat:=if role.val=0 then 560 else 16

def alternativeMap (role : Fin 2) : TensorMap2D:=
  ⟨.f32,params.pointer (inputBuffer role),16,(if role.val=0 then 35 else 1),64,
    16,(if role.val=0 then 35 else 1),1,.none⟩

theorem original_pre_instance (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (other : InitialMemory) :
    Pre params (initialFor params a b other) a b:=by
  constructor
  · decide
  · decide
  · intro buffer;cases buffer <;> decide
  · intro buffer;cases buffer <;> decide
  · intro first second distinct
    cases first <;> cases second
    all_goals first | exact False.elim (distinct rfl) | decide
  · intro byte;simp [initialFor,byte.isLt] <;> rfl
  · intro byte;simp [initialFor,byte.isLt] <;> rfl
  · intro byte;simp [initialFor,byte.isLt] <;> rfl
  · intro byte;simp [initialFor,byte.isLt] <;> rfl
  · intro byte;simp [initialFor,byte.isLt] <;> rfl

theorem alternative_maps_valid (role : Fin 2) : (alternativeMap role).valid:=by
  fin_cases role <;> decide

theorem alternative_maps_supported (role : Fin 2) : (alternativeMap role).element.transportSupported=true:=by
  fin_cases role <;> rfl

theorem alternative_transaction_sum : (alternativeMap 0).transferBytes+(alternativeMap 1).transferBytes=2304:=by decide

theorem alternative_width (role : Fin 2) : (alternativeMap role).element.bytes=4:=rfl

/-- Descriptor properties and address arithmetic only. This does not assert
an actual candidate,a data race,or satisfaction of the original22 constraints. -/
theorem alternative_A1_reaches_B0 : (alternativeMap 0).sharedByte (BitVec.ofNat 64 2048) 512=BitVec.ofNat 64 4096:=by decide

theorem alternative_elements (role : Fin 2) : (alternativeMap role).elements=elementCount role:=by
  fin_cases role <;> decide

theorem alternative_initial_source : ∀ (role : Fin 2) (element : Fin (elementCount role)),
    (alternativeMap role).sourceByte 0 0 (element.val%(alternativeMap role).boxWidth)
      (element.val/(alternativeMap role).boxWidth)=some ((params.pointer (inputBuffer role)).toNat+4*element.val):=by decide

theorem alternative_later_oob : ∀ (role : Fin 2) (element : Fin (elementCount role)),
    (alternativeMap role).sourceByte 16 0 (element.val%(alternativeMap role).boxWidth)
      (element.val/(alternativeMap role).boxWidth)=none:=by decide

theorem alternative_source_bounds : ∀ (role : Fin 2) (element : Fin (elementCount role)),
    4*element.val+4≤params.byteLength (inputBuffer role) ∧ (params.pointer (inputBuffer role)).toNat%4=0:=by decide

theorem alternative_shared_bounds : ∀ (stage role : Fin 2) (element : Fin (elementCount role)),
    let destination:=BitVec.ofNat 64 (tileOffset stage role)
    let raw:=(alternativeMap role).sharedByte destination element.val
    raw.toNat%4=0 ∧ raw.toNat+4≤4624 ∧ destination.toNat+element.val*4+4≤2^64:=by decide

#print axioms alternative_elements
#print axioms alternative_initial_source
#print axioms alternative_later_oob
#print axioms alternative_source_bounds
#print axioms alternative_shared_bounds

#print axioms original_pre_instance
#print axioms alternative_maps_valid
#print axioms alternative_maps_supported
#print axioms alternative_transaction_sum
#print axioms alternative_width
#print axioms alternative_A1_reaches_B0
end HopperMatmul.DescriptorBootstrap
