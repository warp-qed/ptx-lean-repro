import Kernels.HopperMatmulParam.WitnessTmaCallProof
import Kernels.HopperMatmulParam.TmaSourceCoordinateProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem original_map_element_count (p : Params) (role : Fin 2) :
    (inputMap p role).elements=roleElementCount role := by
  fin_cases role <;>
    norm_num [inputMap,roleElementCount,aMap,bMap,tileMap,
      TensorMap2D.elements,TensorMap2D.rows]

/-- Forward construction of the actual original-map element evaluator, using
only the existing A/B layout checks. The supplied Oracle answers are choices
for an existence witness, never restrictions on Pre or arbitrary executions. -/
theorem original_tma_elements_exist
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage role : Fin 2)
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ effects : List (Event SymbolicByte),
      state.tma2DElements (geometry p) thread (memory p initial) O spec (inputMap p role)
        (16*(slice.val:Int)) 0 (BitVec.ofNat 64 (tileOffset stage role)) state.query=
        .ok (state.query+roleElementCount role,effects) := by
  fin_cases role
  · have actual:=actual_a_tma_elements p initial a b pre thread state O state.query spec space
      slice stage payload two answers
    simpa only [inputMap,roleElementCount,Fin.val_zero,↓reduceIte,a_buffer_start_bytes,tileOffset] using actual
  · have actual:=actual_b_tma_elements p initial a b pre thread state O state.query spec space
      slice stage payload two answers
    simpa only [inputMap,roleElementCount,Fin.val_one,show (1:Nat)≠0 by decide,↓reduceIte,
      b_buffer_start_bytes,tileOffset] using actual

/-- Each of the four source prefill calls can be evaluated constructively in
the unchanged general TMA backend. This assembles descriptor, element data,
barrier address and actual events of the SAME call; phase and consistency
are deliberately not asserted by mere evaluation success. -/
theorem initial_original_tma_exists
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (stage role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (payload : Fin (roleElementCount role) → EncodedScalar)
    (two : ∀ element,(payload element).size=2)
    (answers : ∀ element,O (state.query+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ next,TmaTransfer p initial thread O (initialTmaSpec stage role) state next ∧
      next.query=state.query+roleElementCount role := by
  have bound : stage.val<p.slices.toNat:=Nat.lt_of_lt_of_le stage.isLt pre.atLeastTwoSlices
  let slice : Fin p.slices.toNat:=⟨stage.val,bound⟩
  have pointer : state.memoryPointer (geometry p) thread (initialTmaSpec stage role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)):=by
    simp [initialTmaSpec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      register,bind,pure,Except.bind,Except.pure]
  obtain ⟨descriptor,descriptorRead⟩:=actual_descriptor_read p initial a b pre thread state
    (initialTmaSpec stage role) role (inputMap p role) pointer
  obtain ⟨effects,elementData⟩:=original_tma_elements_exist p initial a b pre thread state O
    (initialTmaSpec stage role) rfl slice stage role payload two answers
  have valid : (inputMap p role).valid:=by
    fin_cases role
    · exact a_map_valid p initial a b pre
    · exact b_map_valid p initial a b pre
  have supported : (inputMap p role).element.transportSupported=true:=by
    fin_cases role <;> rfl
  have signed:=signed_tile_coordinate p initial a b pre stage.val bound
  have coordinate : (BitVec.ofNat 32 (16*stage.val)).toInt%
      (16/(inputMap p role).element.bytes)=0:=by
    rw [signed]
    have half : (inputMap p role).element.bytes=2:=by fin_cases role <;> rfl
    rw [half]
    omega
  have small : (BitVec.ofNat 64 (tileOffset stage role)).toNat<2^32:=by
    fin_cases stage <;> fin_cases role <;> decide
  have aligned : (BitVec.ofNat 64 (tileOffset stage role)).toNat%128=0:=by
    fin_cases stage <;> fin_cases role <;> decide
  have elements : state.tma2DElements (geometry p) thread (memory p initial) O
      (initialTmaSpec stage role) (inputMap p role)
      (BitVec.ofNat 32 (16*stage.val)).toInt 0 (BitVec.ofNat 64 (tileOffset stage role)) state.query=
      .ok (state.query+roleElementCount role,effects):=by
    simpa only [signed,slice] using elementData
  have evaluated:=actual_tma_from_pieces p initial thread state O (initialTmaSpec stage role) stage
    (inputMap p role) (BitVec.ofNat 32 (16*stage.val))
    (BitVec.ofNat 64 (tileOffset stage role)) descriptor
    (state.query+roleElementCount role) state.query effects
    (by
      intro raw actualPointer
      have same:=Except.ok.inj (actualPointer.symm.trans pointer)
      subst raw
      exact fixed_descriptor_input p initial a b pre thread O state.query role) supported valid
    rfl rfl coordinate rfl rfl rfl
    (initial_tma_coordinates p thread state stage role).2.2 small aligned
    (initial_tma_completion_address p initial thread state stage role (inputMap p role))
    descriptorRead elements
  refine ⟨_,tma_transfer_of_eval p initial thread O _ state _ evaluated,?_⟩
  rfl

#print axioms original_map_element_count
#print axioms original_tma_elements_exist
#print axioms initial_original_tma_exists
end HopperMatmulParam.Witness
