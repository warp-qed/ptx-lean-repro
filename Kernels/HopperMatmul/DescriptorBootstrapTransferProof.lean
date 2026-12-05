import Kernels.HopperMatmul.DescriptorBootstrapElementProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def wordZero : EncodedScalar:=⟨4,by decide,fun _=>.bits 0⟩

private theorem forward_element_fold
    (step : (Nat×List (List (Event SymbolicByte))) → Nat →
      Except MachineFault (Nat×List (List (Event SymbolicByte))))
    (base stride count : Nat)
    (each : ∀ index,index<count → ∀ reversed,∃ next,
      step (base+index*stride,reversed) index=.ok (base+(index+1)*stride,next)) :
    ∃ reversed,(List.range count).foldlM step (base,[])=.ok (base+count*stride,reversed):=by
  have history : ∀ length,length≤count → ∃ reversed,
      (List.range length).foldlM step (base,[])=.ok (base+length*stride,reversed):=by
    intro length bound
    induction length with
    | zero=>exact ⟨[],by simp [pure,Except.pure]⟩
    | succ length ih=>
      obtain ⟨reversed,previous⟩:=ih (by omega)
      obtain ⟨next,actual⟩:=each length (by omega) reversed
      refine ⟨next,?_⟩
      rw [List.range_succ,List.foldlM_append,previous]
      simp only [List.foldlM_cons,List.foldlM_nil,bind,pure,Except.bind,Except.pure,actual]
  exact history count (Nat.le_refl _)

theorem alternative_initial_elements_exists
    (initial : InitialMemory) (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8)
    (pre : Pre params initial a b) (thread : ThreadCoord (geometry params)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA) (role : Fin 2)
    (answers : ∀ element : Fin (elementCount role),O (state.query+1+element.val)=.bytes wordZero.size wordZero.bytes) :
    ∃ effects,state.tma2DElements (geometry params) thread (memory params) O spec (alternativeMap role)
      0 0 (BitVec.ofNat 64 (tileOffset 0 role))=.ok (state.query+1+elementCount role,effects):=by
  obtain ⟨reversed,foldHere⟩:=forward_element_fold
    (state.tmaElementStep (geometry params) thread (memory params) O spec (alternativeMap role)
      0 0 (BitVec.ofNat 64 (tileOffset 0 role))) (state.query+1) 1 (elementCount role) (by
      intro index inside reversed
      let element : Fin (elementCount role):=⟨index,inside⟩
      obtain ⟨read,write,actual⟩:=alternative_initial_element_exists initial a b pre thread state O spec space
        role element (state.query+1+index*1) reversed wordZero rfl
        (by simpa only [Nat.mul_one] using answers element)
      refine ⟨Witness.tmaPiece params thread state index read write::reversed,?_⟩
      simpa only [Nat.mul_one,Nat.add_assoc] using actual)
  refine ⟨reversed.reverse.flatten,?_⟩
  simp only [MachineState.tma2DElements,alternative_elements,foldHere,Nat.mul_one,
    bind,pure,Except.bind,Except.pure]

theorem alternative_later_elements_exists
    (thread : ThreadCoord (geometry params)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA) (role : Fin 2) :
    ∃ effects,state.tma2DElements (geometry params) thread (memory params) O spec (alternativeMap role)
      16 0 (BitVec.ofNat 64 (tileOffset 1 role))=.ok (state.query+1,effects):=by
  obtain ⟨reversed,foldHere⟩:=forward_element_fold
    (state.tmaElementStep (geometry params) thread (memory params) O spec (alternativeMap role)
      16 0 (BitVec.ofNat 64 (tileOffset 1 role))) (state.query+1) 0 (elementCount role) (by
      intro index inside reversed
      let element : Fin (elementCount role):=⟨index,inside⟩
      obtain ⟨write,actual⟩:=alternative_later_element_exists thread state O spec space role element
        (state.query+1+index*0) reversed
      refine ⟨[⟨.asynchronous ((geometry params).threadId thread) state.instruction 0 (2*index+2),
        .memory ⟨.gpuThread ((geometry params).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed,?_⟩
      simpa only [Nat.mul_zero,Nat.add_zero] using actual)
  refine ⟨reversed.reverse.flatten,?_⟩
  simp only [MachineState.tma2DElements,alternative_elements,foldHere,Nat.mul_zero,Nat.add_zero,
    bind,pure,Except.bind,Except.pure]

/-- Actual complete TMA instruction evaluation with the alternative
validated map. This is still only operational evidence; none of the22
consistency constraints is added,removed,or asserted here. -/
theorem alternative_tma_exists
    (initial : InitialMemory) (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8)
    (pre : Pre params initial a b) (thread : ThreadCoord (geometry params)) (state : MachineState) (O : Oracle)
    (stage role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (params.pointer (tensorMapBuffer role))))
    (mapAnswer : O state.query=.tensorMap2D (alternativeMap role))
    (answers : stage.val=0 → ∀ element : Fin (elementCount role),
      O (state.query+1+element.val)=.bytes wordZero.size wordZero.bytes) :
    ∃ next,TmaTransfer params thread O (initialTmaSpec stage role) state next ∧
      next.query=state.query+1+(if stage.val=0 then elementCount role else 0):=by
  have pointer : state.memoryPointer (geometry params) thread (initialTmaSpec stage role).tensorMap=
      .ok (params.pointer (tensorMapBuffer role)):=by
    simp [initialTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      register,bind,pure,Except.bind,Except.pure]
  obtain ⟨descriptor,descriptorRead⟩:=Witness.actual_descriptor_read params initial a b pre thread state
    (initialTmaSpec stage role) role (alternativeMap role) pointer
  have elements : ∃ effects,state.tma2DElements (geometry params) thread (memory params) O
      (initialTmaSpec stage role) (alternativeMap role) (BitVec.ofNat 32 (16*stage.val)).toInt 0
      (BitVec.ofNat 64 (tileOffset stage role))=
      .ok (state.query+1+(if stage.val=0 then elementCount role else 0),effects):=by
    fin_cases stage
    · simpa using alternative_initial_elements_exists initial a b pre thread state O (initialTmaSpec 0 role)
        rfl role (answers rfl)
    · simpa using alternative_later_elements_exists thread state O (initialTmaSpec 1 role) rfl role
  obtain ⟨effects,elementData⟩:=elements
  have coordinate : (BitVec.ofNat 32 (16*stage.val)).toInt%(16/(alternativeMap role).element.bytes)=0:=by
    rw [alternative_width]
    fin_cases stage <;> decide
  have small : (BitVec.ofNat 64 (tileOffset stage role)).toNat<2^32:=by
    fin_cases stage <;> fin_cases role <;> decide
  have aligned : (BitVec.ofNat 64 (tileOffset stage role)).toNat%128=0:=by
    fin_cases stage <;> fin_cases role <;> decide
  have evaluated:=Witness.actual_tma_from_pieces params thread state O (initialTmaSpec stage role) stage
    (alternativeMap role) (BitVec.ofNat 32 (16*stage.val)) (BitVec.ofNat 64 (tileOffset stage role))
    descriptor (state.query+1+(if stage.val=0 then elementCount role else 0)) effects mapAnswer
    (alternative_maps_supported role) (alternative_maps_valid role) rfl rfl coordinate rfl rfl rfl
    (initial_tma_coordinates params thread state stage role).2.2 small aligned
    (initial_tma_completion_address params thread state stage role (alternativeMap role)) descriptorRead elementData
  exact ⟨_,tma_transfer_of_eval params thread O _ state _ evaluated,rfl⟩

#print axioms alternative_initial_elements_exists
#print axioms alternative_later_elements_exists
#print axioms alternative_tma_exists
end HopperMatmul.DescriptorBootstrap
