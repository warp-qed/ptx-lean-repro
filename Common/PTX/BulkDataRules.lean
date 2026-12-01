import Common.PTX.BulkCopy
import Common.PTX.MemoryAccessRules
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


theorem bulkCopyChunks_decomposition (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunks : Nat) :
    s.bulkCopyChunks geometry thread environment oracle spec source destination chunks =
      (do
        let pieces ← (List.range chunks).mapM fun chunk =>
          s.bulkCopyChunk geometry thread environment oracle spec source destination chunk
        pure pieces.flatten) := rfl

theorem bulkCopyChunk_event_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunk : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk =
      .ok events) :
    ∃ payload read write,
      readOracleBytes oracle (s.query+chunk) 16 (by decide) = .ok payload ∧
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
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 3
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
    (chunks : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks =
      .ok events) :
    ∀ event ∈ events, ∃ chunk piece, chunk < chunks ∧
      s.bulkCopyChunk geometry thread environment oracle spec source destination chunk =
        .ok piece ∧ event ∈ piece := by
  rw [bulkCopyChunks_decomposition] at h
  obtain ⟨pieces,hpieces,h⟩ := except_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq] at h
  cases h
  obtain ⟨_,hmem⟩ := except_mapM_success_members _ _ _ hpieces
  intro event hevent
  obtain ⟨piece,hpiece,hevent⟩ := List.mem_flatten.mp hevent
  obtain ⟨chunk,hchunk,hresult⟩ := hmem piece hpiece
  exact ⟨chunk,piece,List.mem_range.mp hchunk,hresult,hevent⟩

private theorem flatten_length_two (pieces : List (List α))
    (h : ∀ piece ∈ pieces, piece.length = 2) :
    pieces.flatten.length = 2 * pieces.length := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
    have hhead := h piece (by simp)
    have htail : ∀ p ∈ pieces, p.length = 2 := by
      intro p hp; exact h p (by simp [hp])
    simp [List.flatten_cons,hhead,ih htail]
    omega

theorem bulkCopyChunks_effect_count
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunks : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks =
      .ok events) :
    events.length = 2*chunks := by
  rw [bulkCopyChunks_decomposition] at h
  obtain ⟨pieces,hpieces,h⟩ := except_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq] at h
  cases h
  obtain ⟨hlen,hmem⟩ := except_mapM_success_members _ _ _ hpieces
  have hp : ∀ piece ∈ pieces, piece.length = 2 := by
    intro piece hpiece
    obtain ⟨chunk,_,hchunk⟩ := hmem piece hpiece
    obtain ⟨payload,read,write,_,_,_,hevents⟩ :=
      bulkCopyChunk_event_provenance s geometry thread environment oracle spec
        source destination chunk piece hchunk
    rw [hevents]; rfl
  rw [flatten_length_two pieces hp,hlen,List.length_range]


/-- The actual per-chunk read and write transport the same sixteen symbolic
bytes. This is independent of any expected Post or final-memory witness. -/
theorem bulkCopyChunk_transferred_bytes
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunk : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk =
      .ok events) :
    ∃ payload read write,
      oracle (s.query+chunk) = .bytes payload.size payload.bytes ∧ payload.size = 16 ∧
      read.footprint.size = 16 ∧ write.footprint.size = 16 ∧
      HEq read.payload write.payload ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.destination
        (destination+BitVec.ofNat 64 (16*chunk)) payload 16 = .ok write := by
  obtain ⟨payload,read,write,hbytes,hr,hw,_⟩ :=
    bulkCopyChunk_event_provenance s geometry thread environment oracle spec
      source destination chunk events h
  obtain ⟨hsize,horacle⟩ := readOracleBytes_sound oracle (s.query+chunk) 16 (by decide) payload hbytes
  obtain ⟨_,_,_,_,hrs,hrb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.source
      (source+BitVec.ofNat 64 (16*chunk)) payload 16 read hr
  obtain ⟨_,_,_,_,hws,hwb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.destination
      (destination+BitVec.ofNat 64 (16*chunk)) payload 16 write hw
  exact ⟨payload,read,write,horacle,hsize,hrs.trans hsize,hws.trans hsize,
    hrb.trans hwb.symm,hr,hw⟩

end PTX.Model.MachineState
