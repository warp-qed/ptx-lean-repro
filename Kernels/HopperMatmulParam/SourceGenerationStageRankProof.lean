import Kernels.HopperMatmulParam.SourceGenerationProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Two-stage source order: one barrier receives even tiles and the other
receives odd tiles. The count is derived for every finite trip count. -/
theorem generation_range_filter_stage (tiles : Nat) (stage : Fin 2) :
    (List.range' 0 tiles).filter (fun tile=>decide (tile%2=stage.val))=
      (List.range' 0 ((tiles+1-stage.val)/2)).map (fun phase=>2*phase+stage.val) := by
  induction tiles with
  | zero=>
    have size : (0+1-stage.val)/2=0 := by have bound:=stage.isLt;omega
    simp [size]
  | succ tiles ih=>
    rw [List.range'_1_concat,List.filter_append,ih]
    by_cases same : tiles%2=stage.val
    · have step : (tiles+1+1-stage.val)/2=(tiles+1-stage.val)/2+1 := by
        have bound:=stage.isLt
        omega
      have value : 2*((tiles+1-stage.val)/2)+stage.val=tiles := by
        have bound:=stage.isLt
        omega
      rw [step,List.range'_1_concat,List.map_append]
      simp [same,value]
    · have step : (tiles+1+1-stage.val)/2=(tiles+1-stage.val)/2 := by
        have bound:=stage.isLt
        omega
      simp [same,step]

theorem generation_stage_rank (tiles tile : Nat) (stage : Fin 2)
    (inside : tile < tiles) (parity : tile%2=stage.val) :
    ((List.range' 0 tiles).filter (fun g=>decide (g%2=stage.val)))[tile/2]?=some tile := by
  rw [generation_range_filter_stage]
  have rankBound : tile/2 < (tiles+1-stage.val)/2 := by
    have bound:=stage.isLt
    omega
  have value : (List.range' 0 ((tiles+1-stage.val)/2))[tile/2]?=some (tile/2) := by
    rw [List.getElem?_eq_getElem (by simpa using rankBound)]
    simp
  rw [List.getElem?_map,value]
  simp only [Option.map_some]
  congr 1
  omega

/-- A sequence annotated by 0,...,T-1 has no ambiguous generation label.
Membership already determines the label's exact source-list position. -/
theorem annotated_generation_position {α : Type} (entries : List (Nat×α)) (tiles tile : Nat)
    (value : α) (generations : entries.map Prod.fst=List.range' 0 tiles)
    (member : (tile,value)∈entries) :
    entries[tile]?=some (tile,value) := by
  obtain ⟨index,here⟩:=List.mem_iff_getElem?.mp member
  have bound : index < entries.length := (List.getElem?_eq_some_iff.mp here).1
  have mapped : (entries.map Prod.fst)[index]?=some tile := by
    simp [List.getElem?_map,here]
  have sizes : entries.length=tiles := by simpa using congrArg List.length generations
  rw [generations,List.getElem?_eq_getElem (by simpa [sizes] using bound)] at mapped
  have exactIndex : index=tile := by
    simpa using (Option.some.inj mapped)
  simpa only [exactIndex] using here

/-- Erasing generation annotations after filtering to a stage retains the
tile at source ordinal tile/2. This is a list identity, not a new phase rule. -/
theorem annotated_generation_stage_rank {α : Type} (entries : List (Nat×α))
    (tiles tile : Nat) (value : α) (stage : Fin 2)
    (generations : entries.map Prod.fst=List.range' 0 tiles)
    (member : (tile,value)∈entries) (inside : tile < tiles) (parity : tile%2=stage.val) :
    ((entries.filter (fun entry=>decide (entry.1%2=stage.val))).map Prod.snd)[tile/2]?=some value := by
  let filtered:=entries.filter (fun entry=>decide (entry.1%2=stage.val))
  have mapped : filtered.map Prod.fst=
      (List.range' 0 tiles).filter (fun g=>decide (g%2=stage.val)) := by
    rw [←generations,List.filter_map]
    rfl
  have target : (filtered.map Prod.fst)[tile/2]?=some tile := by
    rw [mapped]
    exact generation_stage_rank tiles tile stage inside parity
  cases here : filtered[tile/2]? with
  | none=>simp [List.getElem?_map,here] at target
  | some entry=>
    have label : entry.1=tile := by
      simpa [List.getElem?_map,here] using target
    have inFiltered : entry∈filtered := List.mem_iff_getElem?.mpr ⟨tile/2,here⟩
    have inEntries : entry∈entries := (List.mem_filter.mp inFiltered).1
    have atValue:=annotated_generation_position entries tiles tile value generations member
    have atEntry:=annotated_generation_position entries tiles entry.1 entry.2 generations inEntries
    rw [label] at atEntry
    have equal:=Option.some.inj (atEntry.symm.trans atValue)
    change (filtered.map Prod.snd)[tile/2]?=some value
    rw [List.getElem?_map,here]
    simp only [Option.map_some]
    exact congrArg (fun item : Nat×α=>some item.2) equal

#print axioms generation_range_filter_stage
#print axioms generation_stage_rank
#print axioms annotated_generation_position
#print axioms annotated_generation_stage_rank
end HopperMatmulParam
