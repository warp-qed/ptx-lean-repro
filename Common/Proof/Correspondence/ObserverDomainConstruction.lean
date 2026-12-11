import Common.PTX.Observation.Observation
import Mathlib.Data.List.Dedup
namespace PTX.Model.GlobalObservationDomain

/-- Select one actual virtual representative for each physical byte from a
finite covering list. Physical aliases are deduplicated, not prohibited. -/
noncomputable def ofCandidates (layout : Layout) (candidates : List GlobalObservationSite)
    (global : ∀ site∈candidates,∃ device,site.address.space=.global device)
    (resolved : ∀ site∈candidates,layout site.address=some site.physical)
    (covers : ∀ device offset physical,layout ⟨.global device,offset⟩=some physical →
      physical∈candidates.map GlobalObservationSite.physical) : GlobalObservationDomain layout := by
  classical
  let bytes := (candidates.map GlobalObservationSite.physical).dedup
  have memberSource (byte : PhysicalByte) (member : byte∈bytes) :
      ∃ site∈candidates,site.physical=byte :=
    List.mem_map.mp (List.mem_dedup.mp member)
  let pick (byte : PhysicalByte) : GlobalObservationSite :=
    if member : byte∈bytes then Classical.choose (memberSource byte member)
    else ⟨⟨.global 0,0⟩,byte⟩
  have picked (byte : PhysicalByte) (member : byte∈bytes) :
      pick byte∈candidates ∧ (pick byte).physical=byte := by
    simp only [pick,dite_eq_left member]
    exact Classical.choose_spec (memberSource byte member)
  have mapSame : ∀ list : List PhysicalByte,
      (∀ byte∈list,(pick byte).physical=byte) →
      list.map (fun byte=>(pick byte).physical)=list := by
    intro list
    induction list with
    | nil => intro _;rfl
    | cons head tail ih =>
      intro valid
      simp only [List.map_cons]
      rw [valid head List.mem_cons_self,ih (fun byte member=>valid byte (List.mem_cons_of_mem _ member))]
  have same : (bytes.map pick).map GlobalObservationSite.physical=bytes := by
    rw [List.map_map]
    exact mapSame bytes (fun byte member=>(picked byte member).2)
  refine ⟨bytes.map pick,?_,?_,?_,?_⟩
  · intro site member
    obtain ⟨byte,known,rfl⟩ := List.mem_map.mp member
    exact global _ (picked byte known).1
  · intro site member
    obtain ⟨byte,known,rfl⟩ := List.mem_map.mp member
    exact resolved _ (picked byte known).1
  · rw [same]
    exact List.nodup_dedup _
  · intro device offset physical mapped
    rw [same]
    exact List.mem_dedup.mpr (covers device offset physical mapped)

#print axioms ofCandidates
end PTX.Model.GlobalObservationDomain
