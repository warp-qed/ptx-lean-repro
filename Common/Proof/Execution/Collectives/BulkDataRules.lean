import Common.PTX.Semantics.BulkCopy
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Execution.Memory.FixedInputRules
namespace PTX.Model.MachineState
private theorem except_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f) = .error fault := rfl
private theorem except_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α) = .error fault := rfl
private theorem except_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩


private theorem plan_indices (nextQuery : Nat → Nat → Nat) (xs : List Nat)
    (query : Nat) (reversed : List (Nat × Nat)) :
    ((xs.foldl (fun accumulator chunk=>(nextQuery accumulator.1 chunk,(chunk,accumulator.1)::accumulator.2))
      (query,reversed)).2.map Prod.fst)=xs.reverse++reversed.map Prod.fst:=by
  induction xs generalizing query reversed with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.foldl_cons]
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem bulkCopyQueryPlan_indices (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : BulkCopyInstruction) (source : BitVec 64) (chunks : Nat) :
    (s.bulkCopyQueryPlan geometry thread environment spec source chunks).2.map Prod.fst=List.range chunks:=by
  unfold bulkCopyQueryPlan
  simp only [List.map_reverse]
  rw [plan_indices (fun query chunk=>inputNextQuery environment (geometry.threadId thread)
    spec.route.source (source+BitVec.ofNat 64 (16*chunk)) query) (List.range chunks) s.query []]
  simp

theorem bulkCopyChunks_decomposition (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunks : Nat) :
    s.bulkCopyChunks geometry thread environment oracle spec source destination chunks =
      (do
        let pieces ← (s.bulkCopyQueryPlan geometry thread environment spec source chunks).2.mapM
          fun (chunk,query)=>s.bulkCopyChunk geometry thread environment oracle spec source destination chunk query
        pure ((s.bulkCopyQueryPlan geometry thread environment spec source chunks).1,pieces.flatten)):=rfl

theorem bulkCopyChunk_event_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunk : Nat) (firstQuery : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery =
      .ok events) :
    ∃ payload read write nextQuery,
      readMemoryBytes environment (geometry.threadId thread) oracle firstQuery spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide)=.ok (payload,nextQuery) ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.destination
        (destination+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok write ∧
      events =
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk),
          .memory ⟨.gpuThread (geometry.threadId thread),.load,
            spec.semantics.attributes,some read,none⟩⟩,
         ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk+1),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            spec.semantics.attributes,none,some write⟩⟩] := by
  classical
  unfold bulkCopyChunk at h
  repeat' first
    | contradiction
    | simp only [except_error_bind,except_throw] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 4
    · assumption
    · assumption
    · assumption
    · rfl


private theorem except_mapM_success_members {α β : Type}
    (f : α → Except MachineFault β) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at h
    subst ys
    exact ⟨rfl,by simp⟩
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error fault => simp [ha,bind,Except.bind] at h
    | ok b =>
      cases hb : xs.mapM f with
      | error fault => simp [ha,hb,bind,Except.bind] at h
      | ok bs =>
        simp only [ha,hb,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
        subst ys
        obtain ⟨hlen,hmem⟩ := ih bs hb
        refine ⟨by simp [hlen],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a,by simp,ha⟩
        · obtain ⟨x,hx,hfx⟩ := hmem y hy
          exact ⟨x,by simp [hx],hfx⟩

theorem bulkCopyChunks_effect_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunks query : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,events)) :
    ∀ event ∈ events,∃ chunk firstQuery piece,chunk<chunks ∧
      s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery=.ok piece ∧
      event∈piece:=by
  rw [bulkCopyChunks_decomposition] at h
  obtain ⟨pieces,hpieces,h⟩:=except_bind_success _ _ _ h
  have result : (s.bulkCopyQueryPlan geometry thread environment spec source chunks).1=query ∧ pieces.flatten=events:=by
    simpa only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] using h
  rcases result with ⟨_,rfl⟩
  obtain ⟨_,hmem⟩:=except_mapM_success_members _ _ _ hpieces
  intro event hevent
  obtain ⟨piece,hpiece,hevent⟩:=List.mem_flatten.mp hevent
  obtain ⟨⟨chunk,firstQuery⟩,member,evaluated⟩:=hmem piece hpiece
  have index : chunk∈List.range chunks:=by
    rw [←bulkCopyQueryPlan_indices s geometry thread environment spec source chunks]
    exact List.mem_map.mpr ⟨(chunk,firstQuery),member,rfl⟩
  exact ⟨chunk,firstQuery,piece,List.mem_range.mp index,evaluated,hevent⟩

private theorem flatten_length_two (pieces : List (List α))
    (h : ∀ piece ∈ pieces,piece.length=2) : pieces.flatten.length=2*pieces.length:=by
  induction pieces with
  | nil=>rfl
  | cons piece pieces ih=>
    have head:=h piece (by simp)
    have tail : ∀ p∈pieces,p.length=2:=by intro p hp;exact h p (by simp [hp])
    simp [List.flatten_cons,head,ih tail]
    omega

theorem bulkCopyChunks_effect_count
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunks query : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,events)) :
    events.length=2*chunks:=by
  rw [bulkCopyChunks_decomposition] at h
  obtain ⟨pieces,hpieces,h⟩:=except_bind_success _ _ _ h
  have result : (s.bulkCopyQueryPlan geometry thread environment spec source chunks).1=query ∧ pieces.flatten=events:=by
    simpa only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] using h
  rcases result with ⟨_,rfl⟩
  obtain ⟨lengths,hmem⟩:=except_mapM_success_members _ _ _ hpieces
  have pieceLength : ∀ piece∈pieces,piece.length=2:=by
    intro piece member
    obtain ⟨⟨chunk,firstQuery⟩,_,evaluated⟩:=hmem piece member
    obtain ⟨payload,read,write,_,_,_,_,shape⟩:=bulkCopyChunk_event_provenance
      s geometry thread environment oracle spec source destination chunk firstQuery piece evaluated
    rw [shape];rfl
  have planLength : (s.bulkCopyQueryPlan geometry thread environment spec source chunks).2.length=chunks:=by
    have same:=congrArg List.length (bulkCopyQueryPlan_indices s geometry thread environment spec source chunks)
    simpa using same
  rw [flatten_length_two pieces pieceLength,lengths,planLength]

/-- The actual per-chunk read and write transport the same sixteen symbolic
bytes. This is independent of any expected Post or final-memory witness. -/
theorem bulkCopyChunk_transferred_bytes
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunk : Nat) (firstQuery : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery =
      .ok events) :
    ∃ payload read write,
      (∃ nextQuery,readMemoryBytes environment (geometry.threadId thread) oracle firstQuery spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide)=.ok (payload,nextQuery)) ∧ payload.size = 16 ∧
      read.footprint.size = 16 ∧ write.footprint.size = 16 ∧
      HEq read.payload write.payload ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.destination
        (destination+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok write := by
  obtain ⟨payload,read,write,nextQuery,hbytes,hr,hw,_⟩ :=
    bulkCopyChunk_event_provenance s geometry thread environment oracle spec
      source destination chunk firstQuery events h
  have hsize:=readMemoryBytes_size environment (geometry.threadId thread) oracle firstQuery spec.route.source
    (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide) payload nextQuery hbytes
  obtain ⟨_,_,_,_,hrs,hrb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.source
      (source+BitVec.ofNat 64 (16*chunk)) payload 16 read hr
  obtain ⟨_,_,_,_,hws,hwb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.destination
      (destination+BitVec.ofNat 64 (16*chunk)) payload 16 write hw
  exact ⟨payload,read,write,⟨nextQuery,hbytes⟩,hsize,hrs.trans hsize,hws.trans hsize,
    hrb.trans hwb.symm,hr,hw⟩

end PTX.Model.MachineState
