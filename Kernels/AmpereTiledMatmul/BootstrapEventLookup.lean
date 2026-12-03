import Kernels.AmpereTiledMatmul.BootstrapIdentityConstraints
import Common.PTX.UniformEventLookupRules
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

noncomputable def blockEvents (cta : Fin 2) : List (Event SymbolicByte) :=
  (List.finRange 32).flatMap (threadSequence cta)

theorem thread_sequence_length (cta : Fin 2) (lane : Fin 32) :
    (threadSequence cta lane).length=(if cta.val=0 then 12 else 39) :=
  (congrArg List.length (closed_events cta lane)).symm.trans (closed_event_length cta lane)

theorem block_events_length (cta : Fin 2) :
    (blockEvents cta).length=32*(if cta.val=0 then 12 else 39) := by
  have equal : (fun lane : Fin 32=>(closedState cta lane).events)=threadSequence cta :=
    funext (closed_events cta)
  unfold blockEvents
  rw [←equal]
  exact lane_events_length cta

theorem raw_event_blocks (profile : MachineProfile) :
    (execution profile).events=blockEvents 0++blockEvents 1 := by
  rw [execution_events]
  change (List.finRange 2).flatMap blockEvents=_
  rw [show List.finRange 2=[0,1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem graph_event_blocks (profile : MachineProfile) :
    (graph profile).events=
      [⟨.boundary params.launch,.boundary .kernelStart⟩]++
      (blockEvents 0++(blockEvents 1++
        ([⟨.boundary params.launch,.boundary .kernelEnd⟩]++(observed profile).observerEvents))) := by
  change [⟨.boundary params.launch,.boundary .kernelStart⟩]++
    (execution profile).events++[⟨.boundary params.launch,.boundary .kernelEnd⟩]++
    (observed profile).observerEvents=_
  rw [raw_event_blocks]
  simp only [List.append_assoc]

theorem graph_cta_zero_lookup (profile : MachineProfile) (lane : Fin 32)
    (offset : Nat) (within : offset<12) :
    (graph profile).event? (1+(12*lane.val+offset))=(threadSequence 0 lane)[offset]? := by
  have len0 : (blockEvents 0).length=384 := block_events_length 0
  change (graph profile).events[1+(12*lane.val+offset)]?=_
  rw [graph_event_blocks,List.getElem?_append_right (by simp)]
  simp only [List.length_singleton,Nat.add_sub_cancel_left]
  have bound : 12*lane.val+offset<(blockEvents 0).length := by
    rw [len0]
    have hi:=lane.isLt
    omega
  rw [List.getElem?_append_left bound]
  exact flatMap_finRange_getElem?_of_uniform 32 12 (threadSequence 0)
    (thread_sequence_length 0) lane offset within

theorem graph_cta_one_lookup (profile : MachineProfile) (lane : Fin 32)
    (offset : Nat) (within : offset<39) :
    (graph profile).event? (1+(384+(39*lane.val+offset)))=
      (threadSequence 1 lane)[offset]? := by
  have len0 : (blockEvents 0).length=384 := block_events_length 0
  have len1 : (blockEvents 1).length=1248 := block_events_length 1
  change (graph profile).events[1+(384+(39*lane.val+offset))]?=_
  rw [graph_event_blocks,List.getElem?_append_right (by simp)]
  simp only [List.length_singleton,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by rw [len0];omega),len0]
  simp only [Nat.add_sub_cancel_left]
  have bound : 39*lane.val+offset<(blockEvents 1).length := by
    rw [len1]
    have hi:=lane.isLt
    omega
  rw [List.getElem?_append_left bound]
  exact flatMap_finRange_getElem?_of_uniform 32 39 (threadSequence 1)
    (thread_sequence_length 1) lane offset within

def activeEventId (lane : Fin 32) (slot : Nat) : Nat := 1+(384+(39*lane.val+slot))
def idleEventId (lane : Fin 32) (slot : Nat) : Nat := 1+(12*lane.val+slot)

theorem active_event_lookup (profile : MachineProfile) (lane : Fin 32)
    (slot : Nat) (within : slot<39) :
    (graph profile).event? (activeEventId lane slot)=(threadSequence 1 lane)[slot]? :=
  graph_cta_one_lookup profile lane slot within

theorem idle_event_lookup (profile : MachineProfile) (lane : Fin 32)
    (slot : Nat) (within : slot<12) :
    (graph profile).event? (idleEventId lane slot)=(threadSequence 0 lane)[slot]? :=
  graph_cta_zero_lookup profile lane slot within

#print axioms thread_sequence_length
#print axioms block_events_length
#print axioms raw_event_blocks
#print axioms graph_event_blocks
#print axioms graph_cta_zero_lookup
#print axioms graph_cta_one_lookup
#print axioms active_event_lookup
#print axioms idle_event_lookup
end AmpereTiledMatmul.ParameterDependencyForward
