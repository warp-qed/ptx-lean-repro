import Kernels.AmpereTiledMatmul.ActualAccessAllocationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def nonStoreWriteProfile : Opcode → Bool
  | .scalar _ | .load _ | .cpAsync _ | .ldMatrix _ | .mma16816 _=>true
  | .barrier spec=>foundationFullCTABarrierForm spec
  | .asyncCommit .copy | .asyncWait ⟨.copy,0,.full⟩=>true
  | _=>false

/-- A relational fact about actual events, allowing all shared copy writes.
No new ordinary global write is emitted in this segment. -/
def GlobalWritesFrom (p : Params) (before after : MachineState) : Prop :=
  ∀ event operation access,event∈after.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.global p.launch.device →
      event∈before.events

theorem GlobalWritesFrom.refl (p : Params) (s : MachineState) : GlobalWritesFrom p s s := by
  intro event operation access member _ _ _
  exact member

theorem GlobalWritesFrom.trans (p : Params) {first middle last : MachineState}
    (earlier : GlobalWritesFrom p first middle) (later : GlobalWritesFrom p middle last) :
    GlobalWritesFrom p first last := by
  intro event operation access member memory write global
  exact earlier event operation access (later event operation access member memory write global) memory write global

theorem global_writes_from_events_eq (p : Params) (before after : MachineState)
    (events : after.events=before.events) : GlobalWritesFrom p before after := by
  intro event operation access member _ _ _
  rw [events] at member
  exact member

theorem made_shared_access_space (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (encoded : EncodedScalar) (alignment : Nat)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .sharedCTA raw encoded alignment=.ok access) :
    access.footprint.space=.shared ((geometry p).threadId thread).cta := by
  obtain ⟨address,resolved,space,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
      .sharedCTA raw encoded alignment access made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate raw⟩:=rfl
  have addressEq:=Option.some.inj (resolved.symm.trans expected)
  exact space.trans (congrArg ByteAddress.space addressEq)

theorem evalOpcode_global_writes_inherited (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : nonStoreWriteProfile opcode=true)
    (h : s.evalOpcode (geometry p) thread profile (memory p) O opcode=.ok next) :
    GlobalWritesFrom p s next := by
  have prior (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (access : MemoryAccess SymbolicByte) (he : event∈s.events)
      (_ : event.memory?=some operation) (_ : operation.write=some access) := he
  cases opcode with
  | scalar opcode=>
    intro event operation access he hm hw hglobal
    exact prior event operation access
      (MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
        event operation he hm) hm hw
  | load spec=>
    obtain ⟨raw,value,encoded,read,_,_,_,_,_,_,_,_,_,hn⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw hglobal
    rw [hn] at he
    simp only [MachineState.writeMemoryValue_events] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
      cases hw
  | store spec=>simp [nonStoreWriteProfile] at supported
  | cpAsync spec=>
    obtain ⟨source,destination,count,read,write,query,_,_,_,_,data,events,_⟩:=
      MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) thread
        (memory p) O spec h
    have hwrite : write.footprint.space=.shared ((geometry p).threadId thread).cta := by
      rcases data with ⟨_,_,_,made⟩ | ⟨positive,payload,actual,_,_,_,_,made⟩
      · exact made_shared_access_space p thread destination _ spec.size.bytes write made
      · exact made_shared_access_space p thread destination _ spec.size.bytes write made
    intro event operation access he hm hw hglobal
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · cases read <;> simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,
        or_false] at fresh
      all_goals rcases fresh with fresh | fresh
      all_goals try solve | subst event;cases hm
      all_goals try solve | subst event;cases hm;cases hw;rw [hwrite] at hglobal;cases hglobal
      all_goals rcases fresh with fresh | fresh
      all_goals subst event;cases hm
      all_goals try cases hw
  | ldMatrix spec=>
    obtain ⟨d,valid⟩:=MachineState.evalLdMatrix_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw hglobal
    rw [valid.nextState,d.emitted_events] at he
    rcases List.mem_append.mp he with earlier | fresh
    · rcases List.mem_append.mp earlier with old | control
      · exact prior event operation access old hm hw
      · simp only [List.mem_singleton] at control
        subst event
        cases hm
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp fresh
      cases hm
      cases hw
  | mma16816 spec=>
    obtain ⟨d,valid⟩:=MachineState.evalMma16816_data_provenance s next (geometry p) thread O spec h
    intro event operation access he hm hw hglobal
    rw [valid.2.2.2.2.2.2,d.emitted_event] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
  | barrier spec=>
    have hf : foundationFullCTABarrierForm spec=true:=supported
    obtain ⟨hmode,hcount⟩:=full_cta_barrier_form_implies spec hf
    rcases spec with ⟨mode,resource,count,aligned⟩
    cases hmode
    cases hcount
    obtain ⟨v,_,_,rfl⟩:=MachineState.full_cta_barrier_success s next (geometry p) thread resource aligned h
    intro event operation access he hm hw hglobal
    change event∈s.events++[_,_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl <;> cases hm
  | asyncCommit family=>
    cases family <;> simp only [nonStoreWriteProfile,Bool.false_eq_true] at supported
    simp [MachineState.evalOpcode] at h
    subst next
    intro event operation access he hm hw hglobal
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm
  | asyncWait spec=>
    rcases spec with ⟨family,pending,extent⟩
    cases family <;> cases extent <;> cases pending <;>
      simp only [nonStoreWriteProfile,Bool.false_eq_true] at supported
    simp [MachineState.evalOpcode] at h
    subst next
    intro event operation access he hm hw hglobal
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm
  | _=>simp [nonStoreWriteProfile] at supported

#print axioms GlobalWritesFrom.trans
#print axioms made_shared_access_space
#print axioms evalOpcode_global_writes_inherited
end AmpereTiledMatmul.Verification
