import Kernels.HopperMatmul.WitnessTmaElementProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Finite induction through the existing element evaluator. No control or
memory semantics is replaced by this proof of successful evaluation. -/
private theorem forward_element_fold
    (step : (Nat×List (List (Event SymbolicByte))) → Nat →
      Except MachineFault (Nat×List (List (Event SymbolicByte))))
    (base count : Nat)
    (each : ∀ index,index<count → ∀ reversed,∃ next,
      step (base+index,reversed) index=.ok (base+index+1,next)) :
    ∃ reversed,(List.range count).foldlM step (base,[])=.ok (base+count,reversed) := by
  have history : ∀ length,length≤count → ∃ reversed,
      (List.range length).foldlM step (base,[])=.ok (base+length,reversed) := by
    intro length bound
    induction length with
    | zero=>exact ⟨[],by simp [pure,Except.pure]⟩
    | succ length ih=>
      obtain ⟨reversed,previous⟩:=ih (by omega)
      obtain ⟨next,actual⟩:=each length (by omega) reversed
      refine ⟨next,?_⟩
      rw [List.range_succ,List.foldlM_append,previous]
      simp only [List.foldlM_cons,List.foldlM_nil,bind,pure,Except.bind,Except.pure,actual,Nat.add_assoc]
  exact history count (Nat.le_refl _)

theorem actual_a_tma_elements (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage : Fin 2)
    (payload : Fin 1024 → EncodedScalar) (two : ∀ element,(payload element).size=2)
    (answers : ∀ element : Fin 1024,O (state.query+1+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ effects : List (Event SymbolicByte),
      state.tma2DElements (geometry p) thread (memory p) O spec (aMap p)
        (16*(slice.val:Int)) 0 (descriptorDecodeBytes (aBufferStart stage))=
        .ok (state.query+1+1024,effects) := by
  obtain ⟨reversed,foldHere⟩:=forward_element_fold
    (state.tmaElementStep (geometry p) thread (memory p) O spec (aMap p)
      (16*(slice.val:Int)) 0 (descriptorDecodeBytes (aBufferStart stage)))
    (state.query+1) 1024 (by
      intro index inside reversed
      let element : Fin 1024:=⟨index,inside⟩
      obtain ⟨read,write,step⟩:=a_tma_element_exists p initial a b pre thread state O spec space
        slice stage element (state.query+1+index) reversed (payload element)
        (two element) (answers element)
      exact ⟨tmaPiece p thread state index read write::reversed,step⟩)
  refine ⟨reversed.reverse.flatten,?_⟩
  have elements : (aMap p).elements=1024:=by norm_num [aMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
  simp only [MachineState.tma2DElements,elements,foldHere,bind,pure,Except.bind,Except.pure]

#print axioms actual_a_tma_elements

theorem actual_b_tma_elements (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (O : Oracle)
    (spec : Tma2DInstruction) (space : spec.destinationSpace=.sharedCTA)
    (slice : Fin p.slices.toNat) (stage : Fin 2)
    (payload : Fin 128 → EncodedScalar) (two : ∀ element,(payload element).size=2)
    (answers : ∀ element : Fin 128,O (state.query+1+element.val)=
      .bytes (payload element).size (payload element).bytes) :
    ∃ effects : List (Event SymbolicByte),
      state.tma2DElements (geometry p) thread (memory p) O spec (bMap p)
        (16*(slice.val:Int)) 0 (descriptorDecodeBytes (bBufferStart stage))=
        .ok (state.query+1+128,effects) := by
  obtain ⟨reversed,foldHere⟩:=forward_element_fold
    (state.tmaElementStep (geometry p) thread (memory p) O spec (bMap p)
      (16*(slice.val:Int)) 0 (descriptorDecodeBytes (bBufferStart stage)))
    (state.query+1) 128 (by
      intro index inside reversed
      let element : Fin 128:=⟨index,inside⟩
      obtain ⟨read,write,step⟩:=b_tma_element_exists p initial a b pre thread state O spec space
        slice stage element (state.query+1+index) reversed (payload element)
        (two element) (answers element)
      exact ⟨tmaPiece p thread state index read write::reversed,step⟩)
  refine ⟨reversed.reverse.flatten,?_⟩
  have elements : (bMap p).elements=128:=by norm_num [bMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
  simp only [MachineState.tma2DElements,elements,foldHere,bind,pure,Except.bind,Except.pure]

#print axioms actual_b_tma_elements

end HopperMatmul.Witness
