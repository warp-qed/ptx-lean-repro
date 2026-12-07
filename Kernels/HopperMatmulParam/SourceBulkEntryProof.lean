import Kernels.HopperMatmulParam.SourceBulkIterationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def prefillCopyIssueLog (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  if producerFlag p thread then
    [sourceCopyIssueAt p thread 0 0 14,sourceCopyIssueAt p thread 0 1 15,
     sourceCopyIssueAt p thread 1 0 17,sourceCopyIssueAt p thread 1 1 18]
  else []

/-- Exact initial issue inventory from the fixed ABI and four actual
transfers; nonproducer threads emit no phantom copy issue. -/
theorem EntrySnapshot.bulk_issue_projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (snapshot : EntrySnapshot p initial profile thread O) :
    bulkIssueEvents snapshot.ready.events=prefillCopyIssueLog p thread := by
  have fixed:=actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
  · have maps:=snapshot.prefill_descriptor_pointers p profile initial a b pre thread O
      a0 b0 a1 da0 db0 da1 db1
    have entryClock :
        (prefillEntry p thread (runState p profile initial thread O 4)).instruction=13 := by
      rw [fixed,prefill_entry_producer_clock p thread (fixedEntry p thread) flag]
      rfl
    have firstClock :
        (expectResult p thread 0
          (prefillEntry p thread (runState p profile initial thread O 4))).instruction=14 := by
      change (prefillEntry p thread (runState p profile initial thread O 4)).instruction+1=14
      omega
    have secondClock : a0.instruction=15 := by rw [da0.instruction,firstClock]
    have thirdClock : (expectResult p thread 1 b0).instruction=17 := by
      change b0.instruction+1=17
      rw [db0.instruction,secondClock]
    have fourthClock : a1.instruction=18 := by rw [da1.instruction,thirdClock]
    rw [EntrySnapshot.ready,loop_ready_bulk_issue_projection,
      db1.initial_bulk_issue_projection a b pre a1 snapshot.prefill 1 1 maps.2.2.2,
      da1.initial_bulk_issue_projection a b pre (expectResult p thread 1 b0) a1 1 0 maps.2.2.1,
      expect_bulk_issue_projection,
      db0.initial_bulk_issue_projection a b pre a0 b0 0 1 maps.2.1,
      da0.initial_bulk_issue_projection a b pre _ a0 0 0 maps.1,
      expect_bulk_issue_projection,prefill_entry_bulk_issue_projection,fixed,
      fixed_entry_bulk_issue_projection]
    simp only [prefillCopyIssueLog,flag,ite_true,sourceCopyIssueAt,List.nil_append,
      List.append_assoc,List.singleton_append]
    rw [←fixed,firstClock,secondClock,thirdClock,fourthClock]
    rfl
  · rw [EntrySnapshot.ready,loop_ready_bulk_issue_projection,unchanged,
      prefill_entry_bulk_issue_projection,fixed,fixed_entry_bulk_issue_projection]
    simp [prefillCopyIssueLog,flag]

#print axioms EntrySnapshot.bulk_issue_projection
end HopperMatmulParam
