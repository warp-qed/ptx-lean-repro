import Common.Proof.Execution.Collectives.TmaDataRules
namespace PTX.Model.MachineState

/-- A successful suffix retains all already-emitted element events. This is
a proof about the existing evaluator's fold, with no extra ordering rule. -/
theorem tma_fold_events_preserved
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    (elements : List Nat) (acc result : Nat×List (List (Event SymbolicByte)))
    (h : elements.foldlM (s.tmaElementStep geometry thread environment oracle spec map x y destination)
      acc=.ok result) : ∀ event∈acc.2.flatten,event∈result.2.flatten := by
  induction elements generalizing acc with
  | nil=>
    simp only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq] at h
    cases h
    exact fun _ member=>member
  | cons element elements ih=>
    rw [List.foldlM_cons] at h
    cases hs : s.tmaElementStep geometry thread environment oracle spec map x y destination acc element with
    | error fault=>simp [hs,bind,Except.bind] at h
    | ok mid=>
      simp only [hs,bind,Except.bind] at h
      have retained:=ih mid h
      obtain ⟨piece,emitted⟩:=tmaElementStep_emits_one_piece s geometry thread environment oracle spec map
        x y destination acc.1 mid.1 element acc.2 mid.2 hs
      intro event member
      apply retained event
      rw [emitted,List.flatten_cons]
      exact List.mem_append_right _ member

/-- Each selected element of a successful actual fold has a successful
element-step and all of that step's events remain in the final fold. -/
theorem tma_fold_selected_element
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    (elements : List Nat) (acc result : Nat×List (List (Event SymbolicByte)))
    (h : elements.foldlM (s.tmaElementStep geometry thread environment oracle spec map x y destination)
      acc=.ok result) (selected : Nat) (member : selected∈elements) :
    ∃ query reversed nextQuery piece,
      s.tmaElementStep geometry thread environment oracle spec map x y destination
        (query,reversed) selected=.ok (nextQuery,piece::reversed) ∧
      ∀ event∈piece,event∈result.2.flatten := by
  induction elements generalizing acc with
  | nil=>simp at member
  | cons element elements ih=>
    rw [List.foldlM_cons] at h
    cases hs : s.tmaElementStep geometry thread environment oracle spec map x y destination acc element with
    | error fault=>simp [hs,bind,Except.bind] at h
    | ok mid=>
      simp only [hs,bind,Except.bind] at h
      rcases List.mem_cons.mp member with equal | later
      · subst selected
        obtain ⟨piece,emitted⟩:=tmaElementStep_emits_one_piece s geometry thread environment oracle spec map
          x y destination acc.1 mid.1 element acc.2 mid.2 hs
        refine ⟨acc.1,acc.2,mid.1,piece,?_,?_⟩
        · change s.tmaElementStep geometry thread environment oracle spec map x y destination acc element=_
          rw [hs]
          exact congrArg Except.ok (Prod.ext rfl emitted)
        · intro event inPiece
          apply tma_fold_events_preserved s geometry thread environment oracle spec map x y destination
            elements mid result h event
          rw [emitted,List.flatten_cons]
          exact List.mem_append_left _ inPiece
      · exact ih mid h later

/-- Forward element reachability for a complete successful 2D transfer.
This complements event-to-element provenance without changing the model. -/
theorem tma2DElements_has_actual_element
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat}
    (query : Nat) (events : List (Event SymbolicByte))
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery=.ok (query,events))
    (element : Nat) (bound : element<map.elements) :
    ∃ q reversed n piece,
      s.tmaElementStep geometry thread environment oracle spec map x y destination
        (q,reversed) element=.ok (n,piece::reversed) ∧ piece⊆events := by
  rw [tma2DElements_decomposition] at h
  cases hf : (List.range map.elements).foldlM
      (s.tmaElementStep geometry thread environment oracle spec map x y destination) (firstDataQuery,[]) with
  | error fault=>simp [hf,bind,Except.bind] at h
  | ok result=>
    simp only [hf,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨queryEq,eventsEq⟩:=h
    obtain ⟨q,reversed,n,piece,step,retained⟩:=
      tma_fold_selected_element s geometry thread environment oracle spec map x y destination
        (List.range map.elements) (firstDataQuery,[]) result hf element (List.mem_range.mpr bound)
    refine ⟨q,reversed,n,piece,step,?_⟩
    intro event member
    rw [←eventsEq]
    simpa only [List.mem_flatten,List.mem_reverse] using retained event member

#print axioms tma_fold_events_preserved
#print axioms tma_fold_selected_element
#print axioms tma2DElements_has_actual_element
end PTX.Model.MachineState
