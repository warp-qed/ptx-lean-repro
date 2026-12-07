import Kernels.HopperMatmulParam.SharedCopyGraphSourceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ATileWrites.mono
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {instruction : Nat} {destination : BitVec 64} {slice : Nat} {bound : slice < p.slices.toNat}
    {a : Matrix 64 (inner p)} {first last : List (Event SymbolicByte)}
    (writes : ATileWrites p initial thread instruction destination slice bound a first)
    (included : first⊆last) :
    ATileWrites p initial thread instruction destination slice bound a last := by
  intro row k
  obtain ⟨payload,access,size,two,made,member,values⟩:=writes row k
  exact ⟨payload,access,size,two,made,included member,values⟩

theorem BTileWrites.mono
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {instruction : Nat} {destination : BitVec 64} {slice : Nat} {bound : slice < p.slices.toNat}
    {b : Matrix (inner p) 8} {first last : List (Event SymbolicByte)}
    (writes : BTileWrites p initial thread instruction destination slice bound b first)
    (included : first⊆last) :
    BTileWrites p initial thread instruction destination slice bound b last := by
  intro column k
  obtain ⟨payload,access,size,two,made,member,values⟩:=writes column k
  exact ⟨payload,access,size,two,made,included member,values⟩

theorem source_copy_site_initial
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (log : List SourceIteration) (site : SourceCopySite)
    (member : site∈generationCopySiteLog p thread tripCount log) (early : site.1 < 2) :
    (site.1=0 ∧ site.2.2=14+site.2.1.val) ∨
      (site.1=1 ∧ site.2.2=17+site.2.1.val) := by
  obtain ⟨entry,entryMember,oneOfTwo⟩:=List.mem_flatMap.mp member
  have fields : site.1=entry.1 ∧ site.2.2=entry.2.1.instruction+1+site.2.1.val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at oneOfTwo
    rcases oneOfTwo with rfl | rfl <;> exact ⟨rfl,rfl⟩
  simp only [generationArrivalLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at entryMember
  rcases entryMember with (equal | equal) | refill
  · subst entry
    left
    exact ⟨fields.1,by simpa only [sourceArrivalAt] using fields.2⟩
  · subst entry
    right
    exact ⟨fields.1,by simpa only [sourceArrivalAt] using fields.2⟩
  · obtain ⟨shifted,inShifted,selected⟩:=List.mem_filterMap.mp refill
    split at selected
    · have equal:=Option.some.inj selected
      subst entry
      have tileEq:=fields.1
      change site.1=shifted.1.toNat+2 at tileEq
      omega
    · cases selected

/-- Actual input-matrix writes for one source-tagged copy, on the same
complete execution and exact copy clock. It asserts no consumer read value. -/
structure SourceCopyMatrixWrites
    (p : Params) (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (events : List (Event SymbolicByte)) (site : SourceCopySite) where
  bound : site.1 < p.slices.toNat
  aWrites : site.2.1=0 → ATileWrites p initial (coord p 0) site.2.2
    (BitVec.ofNat 64 (tileOffset (generationStage site.1) 0)) site.1 bound a events
  bWrites : site.2.1=1 → BTileWrites p initial (coord p 0) site.2.2
    (BitVec.ofNat 64 (tileOffset (generationStage site.1) 1)) site.1 bound b events

theorem source_copy_matrix_writes
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    SourceCopyMatrixWrites p initial a b (e.execution.threadEvents (coord p 0)) site := by
  have siteBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory site member
  by_cases early : site.1 < 2
  · have producer : producerFlag p (coord p 0)=true :=
      (producer_iff_thread_zero p (coord p 0)).mpr rfl
    obtain ⟨a0,b0,a1,da0,db0,da1,db1,a0Writes,b0Writes,a1Writes,b1Writes⟩:=
      snapshot.entry.prefill_matrix_writes_of_candidate p profile initial a b pre e admitted
        complete w constraints (coord p 0) producer
    have fixed:=actual_fixed_entry p profile initial a b pre (coord p 0) (e.execution.oracle (coord p 0))
    change runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4=fixedEntry p (coord p 0) at fixed
    have entryClock : (prefillEntry p (coord p 0)
        (runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4)).instruction=13 := by
      rw [fixed,prefill_entry_producer_clock p (coord p 0) (fixedEntry p (coord p 0)) producer]
      rfl
    have firstClock : (expectResult p (coord p 0) 0 (prefillEntry p (coord p 0)
        (runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4))).instruction=14 := by
      change (prefillEntry p (coord p 0) (runState p profile initial (coord p 0)
        (e.execution.oracle (coord p 0)) 4)).instruction+1=14
      omega
    have secondClock : a0.instruction=15 := by rw [da0.instruction,firstClock]
    have thirdClock : (expectResult p (coord p 0) 1 b0).instruction=17 := by
      change b0.instruction+1=17
      rw [db0.instruction,secondClock]
    have fourthClock : a1.instruction=18 := by rw [da1.instruction,thirdClock]
    have prefInThread:=snapshot.entry.prefill_events_in_thread p profile initial e admitted complete (coord p 0)
    have expectSubset : b0.events⊆(expectResult p (coord p 0) 1 b0).events := List.subset_append_left _ _
    have b0InThread : b0.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>prefInThread (db1.events_subset (da1.events_subset (expectSubset member)))
    have a0InThread : a0.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>b0InThread (db0.events_subset member)
    have a1InThread : a1.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>prefInThread (db1.events_subset member)
    rcases source_copy_site_initial p (coord p 0) p.slices inventory.log site member early with
      ⟨tile,clock⟩ | ⟨tile,clock⟩
    all_goals
      refine ⟨siteBound,?_,?_⟩
      · intro role
        rw [role] at clock
        simp only [Fin.val_zero,Nat.add_zero] at clock
        first
        | simpa [tile,clock,generationStage,firstClock] using a0Writes.mono a0InThread
        | simpa [tile,clock,generationStage,thirdClock] using a1Writes.mono a1InThread
      · intro role
        rw [role] at clock
        simp only [Fin.val_one] at clock
        first
        | simpa [tile,clock,generationStage,secondClock] using b0Writes.mono b0InThread
        | simpa [tile,clock,generationStage,fourthClock] using b1Writes.mono prefInThread
  · obtain ⟨counter,clock,inLog,enabled,tile,issueClock⟩:=
      source_copy_site_refill p (coord p 0) p.slices inventory.log site member (by omega)
    have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
    have before:=inventory.trace.member_counter_bound (by simpa using positive) (counter,clock) inLog
    have data:=SourceMapControlIteration.refill_matrix_data_of_candidate p profile initial a b pre
      e admitted complete w constraints (coord p 0) p.slices true (counter,clock)
      (inventory.actual _ inLog) rfl before
    obtain ⟨index,entry,iteration,cta,copies⟩:=data
    obtain ⟨bound,first,second,firstEq,da,db,aWrites,bWrites⟩:=copies (by simp [enabled])
    have firstClock : first.instruction=clock+7 := by
      rw [firstEq]
      change (refillDispatch counter p.slices true iteration.computed.final).instruction+1=_
      rw [iteration.refill_cta_clock (by simp [enabled]),cta]
    have secondClock : second.instruction=clock+8 := by rw [da.instruction,firstClock]
    have refilledInThread:=iteration.refill_events_in_thread p profile initial e admitted complete
      (coord p 0) index counter p.slices true entry
    have secondInThread : second.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>refilledInThread (db.events_subset member)
    have stage : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      omega
    have refillStage : generationStage (counter.toNat+2)=stageIndex counter := by
      simpa only [tile] using stage
    refine ⟨siteBound,?_,?_⟩
    · intro role
      have actualClock : site.2.2=first.instruction := by
        rw [role] at issueClock
        simp only [Fin.val_zero,Nat.add_zero] at issueClock
        omega
      simpa only [tile,refillStage,actualClock] using aWrites.mono secondInThread
    · intro role
      have actualClock : site.2.2=second.instruction := by
        rw [role] at issueClock
        simp only [Fin.val_one] at issueClock
        omega
      simpa only [tile,refillStage,actualClock] using bWrites.mono refilledInThread

#print axioms source_copy_site_initial
#print axioms source_copy_matrix_writes
end HopperMatmulParam
