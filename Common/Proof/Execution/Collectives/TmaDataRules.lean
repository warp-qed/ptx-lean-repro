import Common.Proof.Execution.Collectives.TmaExecutionRules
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


private theorem except_ok_bind {α β : Type} (a : α) (f : α → Except MachineFault β) :
    (Except.ok a >>= f) = f a := rfl

theorem tma2DElements_decomposition (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} :
    s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery =
      (do
        let (query,reversed) ← (List.range map.elements).foldlM
          (s.tmaElementStep geometry thread environment oracle spec map x y destination)
          (firstDataQuery,[])
        pure (query,reversed.reverse.flatten)) := rfl

theorem tmaElementStep_oob_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (hoob : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = none)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    ∃ access, makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
      (map.sharedByte destination element)
      ⟨map.element.bytes,map.element.bytes_positive,fun _ => .bits 0⟩ = .ok access ∧
      nextQuery = query ∧
      nextReversed =
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            ⟨.weak,none,.async⟩,none,some access⟩⟩]::reversed := by
  classical
  unfold tmaElementStep at h
  simp only [hoob] at h
  repeat' first
    | contradiction
    | simp only [except_ok_bind,except_error_bind,except_throw,pure,Except.pure] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?_,?_,?_,?_⟩
    rotate_left 1
    · assumption
    · rfl
    · rfl


theorem tmaElementStep_inbounds_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element address : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (hin : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = some address)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    ∃ payload read write,
      readMemoryBytes environment (geometry.threadId thread) oracle query .global (BitVec.ofNat 64 address)
        map.element.bytes map.element.bytes_positive = .ok (payload,nextQuery) ∧
      makeMemoryAccess environment (geometry.threadId thread) .global
        (BitVec.ofNat 64 address) payload = .ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
        (map.sharedByte destination element) payload = .ok write ∧
      nextQuery = inputNextQuery environment (geometry.threadId thread) .global (BitVec.ofNat 64 address) query ∧
      nextReversed =
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+1),
          .memory ⟨.gpuThread (geometry.threadId thread),.load,
            ⟨.weak,none,.async⟩,some read,none⟩⟩,
         ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            ⟨.weak,none,.async⟩,none,some write⟩⟩]::reversed := by
  classical
  unfold tmaElementStep at h
  simp only [hin] at h
  repeat' first
    | contradiction
    | simp only [except_ok_bind,except_error_bind,except_throw,pure,Except.pure] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    cases h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 3
    · assumption
    · assumption
    · assumption
    · apply readMemoryBytes_query
      assumption
    · rfl

theorem tmaElementStep_oob_oracle_independent
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (left right : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query element : Nat)
    (reversed : List (List (Event SymbolicByte)))
    (hoob : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = none) :
    s.tmaElementStep geometry thread environment left spec map x y destination
      (query,reversed) element =
    s.tmaElementStep geometry thread environment right spec map x y destination
      (query,reversed) element := by
  simp only [tmaElementStep,hoob]



def tmaReadCount (map : TensorMap2D) (x y : Int) (elements : List Nat) : Nat :=
  (elements.map fun element =>
    (map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)).isSome.toNat).sum

def tmaQueryCount (environment : MemoryEnvironment) (thread : ThreadId)
    (map : TensorMap2D) (x y : Int) (elements : List Nat) : Nat:=
  (elements.map fun element=>match map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
    | none=>0
    | some address=>inputQueryIncrement environment thread .global (BitVec.ofNat 64 address)).sum

theorem tmaElementStep_accounting
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    nextQuery = query + tmaQueryCount environment (geometry.threadId thread) map x y [element] ∧
    nextReversed.flatten.length = reversed.flatten.length+1+
      (map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)).isSome.toNat := by
  cases hs : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none =>
    obtain ⟨access,_,hq,he⟩ := tmaElementStep_oob_provenance s geometry thread environment
      oracle spec map x y destination query nextQuery element reversed nextReversed hs h
    simp only [tmaQueryCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hs,Nat.add_zero,Option.isSome_none,Bool.toNat_false]
    rw [hq,he]
    simp [List.flatten_cons,Nat.add_comm]
  | some address =>
    obtain ⟨payload,read,write,_,_,_,hq,he⟩ := tmaElementStep_inbounds_provenance
      s geometry thread environment oracle spec map x y destination query nextQuery
      element address reversed nextReversed hs h
    simp only [tmaQueryCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hs,Nat.add_zero,Option.isSome_some,Bool.toNat_true]
    rw [hq,inputNextQuery_eq_add,he]
    simp [List.flatten_cons]

private theorem tma_foldlM_accounting
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (elements : List Nat)
    (query nextQuery : Nat) (reversed nextReversed : List (List (Event SymbolicByte)))
    (h : elements.foldlM
      (s.tmaElementStep geometry thread environment oracle spec map x y destination)
      (query,reversed) = .ok (nextQuery,nextReversed)) :
    nextQuery = query+tmaQueryCount environment (geometry.threadId thread) map x y elements ∧
      nextReversed.flatten.length =
        reversed.flatten.length+elements.length+tmaReadCount map x y elements := by
  induction elements generalizing query reversed with
  | nil =>
    simp only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [tmaReadCount,tmaQueryCount]
  | cons element elements ih =>
    rw [List.foldlM_cons] at h
    cases hstep : s.tmaElementStep geometry thread environment oracle spec map x y destination
        (query,reversed) element with
    | error fault => simp [hstep,bind,Except.bind] at h
    | ok mid =>
      simp only [hstep,except_ok_bind] at h
      obtain ⟨hq,he⟩ := tmaElementStep_accounting s geometry thread environment oracle spec map
        x y destination query mid.1 element reversed mid.2 hstep
      obtain ⟨hnext,hsize⟩ := ih mid.1 mid.2 h
      have hcount : tmaReadCount map x y (element::elements) =
          (map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth)).isSome.toNat+
            tmaReadCount map x y elements := by simp [tmaReadCount,tmaQueryCount]
      have hqueries : tmaQueryCount environment (geometry.threadId thread) map x y (element::elements)=
          tmaQueryCount environment (geometry.threadId thread) map x y [element]+
            tmaQueryCount environment (geometry.threadId thread) map x y elements:=by simp [tmaQueryCount]
      rw [hcount,hqueries]
      simp only [List.length_cons]
      constructor <;> omega

theorem tma2DElements_accounting
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat)
    (events : List (Event SymbolicByte))
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery =
      .ok (query,events)) :
    query = firstDataQuery+tmaQueryCount environment (geometry.threadId thread) map x y (List.range map.elements) ∧
      events.length = map.elements+tmaReadCount map x y (List.range map.elements) := by
  rw [tma2DElements_decomposition] at h
  obtain ⟨mid,hfold,h⟩ := except_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨hq,he⟩ := tma_foldlM_accounting s geometry thread environment oracle spec map
    x y destination (List.range map.elements) firstDataQuery mid.1 [] mid.2 hfold
  refine ⟨hq,?_⟩
  simpa [List.length_flatten,List.map_reverse] using he


private theorem tma_oob_fold_oracle_independent
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (left right : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (elements : List Nat)
    (acc : Nat × List (List (Event SymbolicByte)))
    (hoob : ∀ element ∈ elements,
      map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = none) :
    elements.foldlM (s.tmaElementStep geometry thread environment left spec map x y destination) acc =
    elements.foldlM (s.tmaElementStep geometry thread environment right spec map x y destination) acc := by
  induction elements generalizing acc with
  | nil => rfl
  | cons element elements ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    have he := tmaElementStep_oob_oracle_independent s geometry thread environment
      left right spec map x y destination acc.1 element acc.2 (hoob element (by simp))
    rw [he]
    cases hs : s.tmaElementStep geometry thread environment right spec map x y destination acc element with
    | error fault => rfl
    | ok mid =>
      simp only [except_ok_bind]
      apply ih
      intro e he
      exact hoob e (by simp [he])

theorem tma2DElements_oob_oracle_independent
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (left right : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat}
    (hoob : ∀ element < map.elements,
      map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = none) :
    s.tma2DElements geometry thread environment left spec map x y destination firstDataQuery =
    s.tma2DElements geometry thread environment right spec map x y destination firstDataQuery := by
  rw [tma2DElements_decomposition,tma2DElements_decomposition]
  have hfold := tma_oob_fold_oracle_independent s geometry thread environment left right spec map
    x y destination (List.range map.elements) (firstDataQuery,[])
      (fun element he => hoob element (List.mem_range.mp he))
  rw [hfold]



theorem tmaElementStep_inbounds_transferred_bytes
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element address : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (hin : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = some address)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    ∃ payload read write,
      readMemoryBytes environment (geometry.threadId thread) oracle query .global (BitVec.ofNat 64 address)
         map.element.bytes map.element.bytes_positive=.ok (payload,nextQuery) ∧ payload.size = map.element.bytes ∧
      read.footprint.size = map.element.bytes ∧ write.footprint.size = map.element.bytes ∧
      HEq read.payload write.payload ∧
      makeMemoryAccess environment (geometry.threadId thread) .global
        (BitVec.ofNat 64 address) payload = .ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
        (map.sharedByte destination element) payload = .ok write := by
  obtain ⟨payload,read,write,hbytes,hr,hw,_,_⟩ :=
    tmaElementStep_inbounds_provenance s geometry thread environment oracle spec map
      x y destination query nextQuery element address reversed nextReversed hin h
  have hsize:=readMemoryBytes_size environment (geometry.threadId thread) oracle query .global
    (BitVec.ofNat 64 address) map.element.bytes map.element.bytes_positive payload nextQuery hbytes
  obtain ⟨_,_,_,_,hrs,hrb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) .global
      (BitVec.ofNat 64 address) payload payload.size read hr
  obtain ⟨_,_,_,_,hws,hwb,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.destinationSpace
      (map.sharedByte destination element) payload payload.size write hw
  exact ⟨payload,read,write,hbytes,hsize,hrs.trans hsize,hws.trans hsize,
    hrb.trans hwb.symm,hr,hw⟩

theorem tmaElementStep_oob_zero_payload
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (hoob : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) = none)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    ∃ access, access.footprint.size = map.element.bytes ∧
      HEq access.payload (fun _ : Fin map.element.bytes => SymbolicByte.bits 0) ∧
      nextQuery = query ∧
      nextReversed =
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            ⟨.weak,none,.async⟩,none,some access⟩⟩]::reversed := by
  obtain ⟨access,ha,hq,he⟩ := tmaElementStep_oob_provenance s geometry thread environment
    oracle spec map x y destination query nextQuery element reversed nextReversed hoob h
  obtain ⟨_,_,_,_,hsize,hbytes,_⟩ :=
    makeMemoryAccess_sound environment (geometry.threadId thread) spec.destinationSpace
      (map.sharedByte destination element)
      ⟨map.element.bytes,map.element.bytes_positive,fun _ => .bits 0⟩
      map.element.bytes access ha
  exact ⟨access,hsize,hbytes,hq,he⟩

theorem evalTma2D_query_and_event_count
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction)
    (h : s.evalTma2D geometry thread environment oracle spec = .ok next) :
    ∃ map x y firstDataQuery,
      (∃ descriptorAddress,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      next.query = firstDataQuery+tmaQueryCount environment (geometry.threadId thread) map x y (List.range map.elements) ∧
      next.events.length =
        s.events.length+4+map.elements+tmaReadCount map x y (List.range map.elements) := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,hm,_,he,hevents,hq⟩ :=
    evalTma2D_event_provenance s next geometry thread environment oracle spec h
  obtain ⟨hc,hs⟩ := tma2DElements_accounting s geometry thread environment oracle spec map
    x y destination query effects he
  refine ⟨map,x,y,firstDataQuery,hm,hq.trans hc,?_⟩
  rw [hevents,List.length_append,tma2DEvents_length,hs]
  omega



theorem tmaElementStep_emits_one_piece
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,nextReversed)) :
    ∃ piece, nextReversed = piece::reversed := by
  cases hs : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none =>
    obtain ⟨_,_,_,he⟩ := tmaElementStep_oob_provenance s geometry thread environment
      oracle spec map x y destination query nextQuery element reversed nextReversed hs h
    exact ⟨_,he⟩
  | some address =>
    obtain ⟨_,_,_,_,_,_,_,he⟩ := tmaElementStep_inbounds_provenance
      s geometry thread environment oracle spec map x y destination query nextQuery
      element address reversed nextReversed hs h
    exact ⟨_,he⟩

private theorem tma_fold_event_origin
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (elements : List Nat)
    (acc final : Nat × List (List (Event SymbolicByte)))
    (h : elements.foldlM
      (s.tmaElementStep geometry thread environment oracle spec map x y destination) acc = .ok final) :
    ∀ event ∈ final.2.flatten, event ∈ acc.2.flatten ∨
      ∃ element query reversed nextQuery piece,
        element ∈ elements ∧
        s.tmaElementStep geometry thread environment oracle spec map x y destination
          (query,reversed) element = .ok (nextQuery,piece::reversed) ∧ event ∈ piece := by
  induction elements generalizing acc with
  | nil =>
    simp only [List.foldlM_nil,pure,Except.pure,Except.ok.injEq] at h
    cases h
    intro event he
    exact Or.inl he
  | cons element elements ih =>
    rw [List.foldlM_cons] at h
    cases hs : s.tmaElementStep geometry thread environment oracle spec map x y destination acc element with
    | error fault => simp [hs,bind,Except.bind] at h
    | ok mid =>
      simp only [hs,except_ok_bind] at h
      intro event he
      rcases ih mid h event he with hmid | ⟨e,q,r,n,p,hel,hex,hm⟩
      · obtain ⟨piece,hpiece⟩ := tmaElementStep_emits_one_piece s geometry thread environment
          oracle spec map x y destination acc.1 mid.1 element acc.2 mid.2 hs
        rw [hpiece,List.flatten_cons] at hmid
        rcases List.mem_append.mp hmid with hp | hold
        · refine Or.inr ⟨element,acc.1,acc.2,mid.1,piece,by simp,?_,hp⟩
          simpa only [← hpiece] using hs
        · exact Or.inl hold
      · exact Or.inr ⟨e,q,r,n,p,by simp [hel],hex,hm⟩

theorem tma2DElements_event_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat)
    (events : List (Event SymbolicByte))
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery =
      .ok (query,events)) :
    ∀ event ∈ events, ∃ element q reversed n piece,
      element < map.elements ∧
      s.tmaElementStep geometry thread environment oracle spec map x y destination
        (q,reversed) element = .ok (n,piece::reversed) ∧ event ∈ piece := by
  rw [tma2DElements_decomposition] at h
  obtain ⟨mid,hfold,h⟩ := except_bind_success _ _ _ h
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  intro event he
  have hm : event ∈ mid.2.flatten := by simpa [List.mem_flatten] using he
  rcases tma_fold_event_origin s geometry thread environment oracle spec map x y destination
      (List.range map.elements) (firstDataQuery,[]) mid hfold event hm with hnil | hstep
  · simp at hnil
  · obtain ⟨e,q,r,n,p,hel,hex,hevent⟩ := hstep
    exact ⟨e,q,r,n,p,List.mem_range.mp hel,hex,hevent⟩


end PTX.Model.MachineState

namespace PTX.Model.MachineState

private theorem tma_constructor_access_shape
    (environment : MemoryEnvironment) (thread : ThreadId) (space : AddressSpace)
    (raw : BitVec 64) (payload : EncodedScalar) (bytes : Nat)
    (access : MemoryAccess SymbolicByte)
    (hp : payload.size=bytes)
    (h : makeMemoryAccess environment thread space raw payload payload.size = .ok access) :
    access.footprint.size=bytes ∧ access.footprint.base.toNat % bytes=0 := by
  obtain ⟨address,_,_,hb,hs,_,_,_,ha,_⟩ :=
    makeMemoryAccess_sound environment thread space raw payload payload.size access h
  exact ⟨hs.trans hp,by simpa [hb,hp] using ha⟩

theorem tmaElementStep_access_shape
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed : List (List (Event SymbolicByte))) (piece : List (Event SymbolicByte))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element = .ok (nextQuery,piece::reversed))
    (he : event ∈ piece) (hm : event.memory?=some operation)
    (ha : operation.read=some access ∨ operation.write=some access) :
    access.footprint.size=map.element.bytes ∧
      access.footprint.base.toNat % map.element.bytes=0 := by
  cases hs : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none =>
    obtain ⟨write,hw,_,hpiece⟩ := tmaElementStep_oob_provenance
      s geometry thread environment oracle spec map x y destination query nextQuery element
      reversed (piece::reversed) hs h
    have hp := (List.cons.inj hpiece).1
    rw [hp] at he
    have heq := List.mem_singleton.mp he
    subst event
    cases hm
    rcases ha with ha | ha
    · cases ha
    · cases ha
      exact tma_constructor_access_shape environment (geometry.threadId thread)
        spec.destinationSpace (map.sharedByte destination element) _ map.element.bytes _ rfl hw
  | some address =>
    obtain ⟨payload,read,write,hpayload,hr,hw,_,hpiece⟩ :=
      tmaElementStep_inbounds_provenance s geometry thread environment oracle spec map x y destination
        query nextQuery element address reversed (piece::reversed) hs h
    have hsize := readMemoryBytes_size environment (geometry.threadId thread) oracle query .global
      (BitVec.ofNat 64 address) map.element.bytes map.element.bytes_positive payload nextQuery hpayload
    have hp := (List.cons.inj hpiece).1
    rw [hp] at he
    rcases List.mem_cons.mp he with he | he
    · subst event
      cases hm
      rcases ha with ha | ha
      · cases ha
        exact tma_constructor_access_shape environment (geometry.threadId thread) .global
          (BitVec.ofNat 64 address) payload map.element.bytes _ hsize hr
      · cases ha
    · have heq := List.mem_singleton.mp he
      subst event
      cases hm
      rcases ha with ha | ha
      · cases ha
      · cases ha
        exact tma_constructor_access_shape environment (geometry.threadId thread)
          spec.destinationSpace (map.sharedByte destination element) payload map.element.bytes _ hsize hw

theorem tma2DElements_access_shape
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery = .ok (query,events))
    (he : event ∈ events) (hm : event.memory?=some operation)
    (ha : operation.read=some access ∨ operation.write=some access) :
    access.footprint.size=map.element.bytes ∧
      access.footprint.base.toNat % map.element.bytes=0 := by
  obtain ⟨element,q,reversed,n,piece,_,hstep,hin⟩ :=
    tma2DElements_event_provenance s geometry thread environment oracle spec map x y destination query events h event he
  exact tmaElementStep_access_shape s geometry thread environment oracle spec map x y destination q n element
    reversed piece event operation access hstep hin hm ha

#print axioms tmaElementStep_access_shape
#print axioms tma2DElements_access_shape
end PTX.Model.MachineState

namespace PTX.Model.MachineState

theorem tmaElementStep_memory_form
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) (query nextQuery element : Nat)
    (reversed : List (List (Event SymbolicByte))) (piece : List (Event SymbolicByte))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (h : s.tmaElementStep geometry thread environment oracle spec map x y destination
      (query,reversed) element=.ok (nextQuery,piece::reversed))
    (he : event ∈ piece) (hm : event.memory?=some operation) :
    ∃ payload : EncodedScalar,payload.size=map.element.bytes ∧
      ((∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
        makeMemoryAccess environment (geometry.threadId thread) .global raw payload payload.size=.ok access ∧
        operation=⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.async⟩,some access,none⟩) ∨
       (∃ access : MemoryAccess SymbolicByte,
        makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
          (map.sharedByte destination element) payload payload.size=.ok access ∧
        operation=⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩)) := by
  cases hs : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none =>
    obtain ⟨access,ha,_,hp⟩ := tmaElementStep_oob_provenance s geometry thread environment oracle spec map
      x y destination query nextQuery element reversed (piece::reversed) hs h
    have hp := (List.cons.inj hp).1
    rw [hp] at he
    have heq := List.mem_singleton.mp he
    subst event
    cases hm
    exact ⟨⟨map.element.bytes,map.element.bytes_positive,fun _ => .bits 0⟩,rfl,Or.inr ⟨access,ha,rfl⟩⟩
  | some address =>
    obtain ⟨payload,read,write,hpayload,hr,hw,_,hp⟩ := tmaElementStep_inbounds_provenance
      s geometry thread environment oracle spec map x y destination query nextQuery element
      address reversed (piece::reversed) hs h
    have hsize := readMemoryBytes_size environment (geometry.threadId thread) oracle query .global
      (BitVec.ofNat 64 address) map.element.bytes map.element.bytes_positive payload nextQuery hpayload
    have hp := (List.cons.inj hp).1
    rw [hp] at he
    rcases List.mem_cons.mp he with he | he
    · subst event
      cases hm
      exact ⟨payload,hsize,Or.inl ⟨BitVec.ofNat 64 address,read,hr,rfl⟩⟩
    · have heq := List.mem_singleton.mp he
      subst event
      cases hm
      exact ⟨payload,hsize,Or.inr ⟨write,hw,rfl⟩⟩

theorem tma2DElements_memory_form
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery=.ok (query,events))
    (he : event ∈ events) (hm : event.memory?=some operation) :
    ∃ (element : Nat) (payload : EncodedScalar),
      element< map.elements ∧ payload.size=map.element.bytes ∧
      ((∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
        makeMemoryAccess environment (geometry.threadId thread) .global raw payload payload.size=.ok access ∧
        operation=⟨.gpuThread (geometry.threadId thread),.load,⟨.weak,none,.async⟩,some access,none⟩) ∨
       (∃ access : MemoryAccess SymbolicByte,
        makeMemoryAccess environment (geometry.threadId thread) spec.destinationSpace
          (map.sharedByte destination element) payload payload.size=.ok access ∧
        operation=⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.async⟩,none,some access⟩)) := by
  obtain ⟨element,q,reversed,n,piece,hel,hstep,hin⟩ :=
    tma2DElements_event_provenance s geometry thread environment oracle spec map x y destination query events h event he
  obtain ⟨payload,hsize,hform⟩ := tmaElementStep_memory_form s geometry thread environment oracle spec map x y destination
    q n element reversed piece event operation hstep hin hm
  exact ⟨element,payload,hel,hsize,hform⟩

theorem tma2DElements_memory_wellFormed
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (h : s.tma2DElements geometry thread environment oracle spec map x y destination firstDataQuery=.ok (query,events))
    (he : event ∈ events) (hm : event.memory?=some operation) : operation.wellFormed := by
  obtain ⟨_,_,_,_,hform⟩ := tma2DElements_memory_form s geometry thread environment oracle spec map x y destination
    query events event operation h he hm
  rcases hform with ⟨raw,access,_,rfl⟩ | ⟨access,_,rfl⟩
  all_goals simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]

#print axioms tmaElementStep_memory_form
#print axioms tma2DElements_memory_form
#print axioms tma2DElements_memory_wellFormed
end PTX.Model.MachineState
