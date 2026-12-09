import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore

namespace PTX.Model
set_option maxHeartbeats 4000000

theorem sameWarpgroup.symm {first second : ThreadId} (same : sameWarpgroup first second) :
    sameWarpgroup second first := ⟨same.1.symm,same.2.symm⟩

theorem sameWarpgroup.trans {first middle last : ThreadId}
    (left : sameWarpgroup first middle) (right : sameWarpgroup middle last) :
    sameWarpgroup first last := ⟨left.1.trans right.1,left.2.trans right.2⟩

namespace ExecutionGraph

/-- Existing collective participation rules provide one actual issue with
the same generation in every thread of the warpgroup. This extracts an
already required group member, without inventing a source instruction or
assuming equal application loop counters. -/
theorem WgmmaGroupRules.same_generation_in_thread
    (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry) (matching : WgmmaMatching)
    (rules : graph.WgmmaGroupRules geometry matching)
    (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : graph.wgmmaIssue? id=some (point,⟨n,record⟩))
    (target : ThreadId) (same : sameWarpgroup target point.thread) :
    target∈geometry.threads ∧
      ∃ (other : Nat) (otherPoint : ProgramPoint) (otherRecord : WgmmaIssueRecord n),
        graph.wgmmaIssue? other=some (otherPoint,⟨n,otherRecord⟩) ∧
        otherPoint.thread=target ∧ matching.generation other=matching.generation id := by
  obtain ⟨group,valid,launched⟩:=rules.complete id point n record found
  let lane:=wgmmaThreadLane target
  have participant:=valid lane
  have actualThread : (group.point lane).thread=target :=
    warpgroup_lane_identifies_thread _ _ (participant.2.1.trans same.symm) participant.2.2.1
  refine ⟨?_,group.id lane,group.point lane,group.record lane,
    participant.1,actualThread,participant.2.2.2.1⟩
  rw [←actualThread]
  exact launched lane

/-- Presence of an actual WGMMA generation in a thread, with source point
and record retained existentially. Generation numbers may contain gaps. -/
def wgmmaGenerationPresent (graph : ExecutionGraph SymbolicByte) (matching : WgmmaMatching)
    (thread : ThreadId) (generation : Nat) : Prop :=
  ∃ (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n),
    graph.wgmmaIssue? id=some (point,⟨n,record⟩) ∧
    point.thread=thread ∧ matching.generation id=generation

/-- Complete participation gives equality of generation sets across a
warpgroup. This does not assume a zero starting generation, consecutive
generation numbers, equal source trip counts or a data-result equation. -/
theorem WgmmaGroupRules.generation_presence_iff
    (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry) (matching : WgmmaMatching)
    (rules : graph.WgmmaGroupRules geometry matching) (first second : ThreadId)
    (same : sameWarpgroup first second) (generation : Nat) :
    graph.wgmmaGenerationPresent matching first generation ↔
      graph.wgmmaGenerationPresent matching second generation := by
  constructor
  · rintro ⟨id,point,n,record,found,thread,number⟩
    obtain ⟨launched,other,otherPoint,otherRecord,here,target,phase⟩:=
      rules.same_generation_in_thread graph geometry matching id point n record found second (by
        rw [thread]
        exact same.symm)
    exact ⟨other,otherPoint,n,otherRecord,here,target,phase.trans number⟩
  · rintro ⟨id,point,n,record,found,thread,number⟩
    obtain ⟨launched,other,otherPoint,otherRecord,here,target,phase⟩:=
      rules.same_generation_in_thread graph geometry matching id point n record found first (by
        rw [thread]
        exact same)
    exact ⟨other,otherPoint,n,otherRecord,here,target,phase.trans number⟩

#print axioms WgmmaGroupRules.same_generation_in_thread
#print axioms WgmmaGroupRules.generation_presence_iff
end ExecutionGraph
#print axioms sameWarpgroup.symm
#print axioms sameWarpgroup.trans
end PTX.Model
