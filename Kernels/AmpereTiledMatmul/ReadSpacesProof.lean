import Kernels.AmpereTiledMatmul.SharedReadCompleteClassificationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def readSpaceProfile : Opcode → Bool
  | .load spec=>spec.space==.param
  | .scalar _ | .store _ | .cpAsync _ | .ldMatrix _ | .mma16816 _=>true
  | .barrier spec=>foundationFullCTABarrierForm spec
  | .asyncCommit .copy | .asyncWait ⟨.copy,0,.full⟩=>true
  | _=>false

theorem program_read_space_profile :
    program.all (fun instruction=>readSpaceProfile instruction.opcode)=true := rfl

def StateReadSpaces (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation → operation.read=some access →
    access.footprint.space=.kernelParam p.launch.device p.launch.grid ∨
    access.footprint.space=.global p.launch.device ∨
    access.footprint.space=.shared ((geometry p).threadId thread).cta

theorem made_parameter_access_space (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .param raw payload alignment=.ok access) :
    access.footprint.space=.kernelParam p.launch.device p.launch.grid := by
  obtain ⟨address,resolved,space,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .param raw=
      some ⟨.kernelParam p.launch.device p.launch.grid,AddressWidth.b64.truncate raw⟩:=rfl
  have same:=Option.some.inj (resolved.symm.trans expected)
  exact space.trans (congrArg ByteAddress.space same)

theorem evalOpcode_preserves_read_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : readSpaceProfile opcode=true) (before : StateReadSpaces p thread s)
    (h : s.evalOpcode (geometry p) thread profile (memory p) O opcode=.ok next) :
    StateReadSpaces p thread next := by
  have prior (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (access : MemoryAccess SymbolicByte) (he : event∈s.events)
      (hm : event.memory?=some operation) (hw : operation.read=some access) :=
    before event operation access he hm hw
  cases opcode with
  | scalar opcode=>
    intro event operation access he hm hw
    exact prior event operation access
      (MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
        event operation he hm) hm hw
  | load spec=>
    obtain ⟨raw,value,encoded,read,_,_,_,_,_,_,made,_,_,hn⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O spec h
    have param : spec.space=.param:=by simpa [readSpaceProfile] using supported
    rw [param] at made
    have space:=made_parameter_access_space p thread raw encoded encoded.size read made
    intro event operation access he hm hw
    rw [hn] at he
    simp only [MachineState.writeMemoryValue_events] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm;cases hw
      exact Or.inl space
  | store spec=>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn⟩:=
      MachineState.evalStore_data_provenance s next (geometry p) thread (memory p) spec h
    intro event operation access he hm hw
    rw [hn] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm;cases hw
  | cpAsync spec=>
    obtain ⟨source,destination,count,read,write,query,_,_,_,_,data,events,_⟩:=
      MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · rcases data with ⟨_,rfl,_,_⟩ | ⟨_,payload,actual,_,made,rfl,_,_⟩
      · simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at fresh
        rcases fresh with rfl | rfl <;> cases hm
        cases hw
      · have global:=made_global_read_space p thread source payload spec.size.bytes actual made
        simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at fresh
        rcases fresh with (rfl | rfl) | rfl
        · cases hm
        · cases hm;cases hw;exact Or.inr (Or.inl global)
        · cases hm;cases hw
  | ldMatrix spec=>
    obtain ⟨d,valid⟩:=MachineState.evalLdMatrix_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw
    rw [valid.nextState,d.emitted_events] at he
    rcases List.mem_append.mp he with earlier | fresh
    · rcases List.mem_append.mp earlier with old | control
      · exact prior event operation access old hm hw
      · simp only [List.mem_singleton] at control
        subst event;cases hm
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp fresh
      cases hm;cases hw
      obtain ⟨_,_,_,_,_,shared⟩:=MachineState.ldMatrixDataAccess_provenance s (geometry p) thread
        (memory p) O spec d.values i (d.accesses i) (valid.accesses i)
      exact Or.inr (Or.inr shared)
  | mma16816 spec=>
    obtain ⟨d,valid⟩:=MachineState.evalMma16816_data_provenance s next (geometry p) thread O spec h
    intro event operation access he hm hw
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
    intro event operation access he hm hw
    change event∈s.events++[_,_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl <;> cases hm
  | asyncCommit family=>
    cases family <;> simp only [readSpaceProfile,Bool.false_eq_true] at supported
    simp [MachineState.evalOpcode] at h
    subst next
    intro event operation access he hm hw
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm
  | asyncWait spec=>
    rcases spec with ⟨family,pending,extent⟩
    cases family <;> cases extent <;> cases pending <;>
      simp only [readSpaceProfile,Bool.false_eq_true] at supported
    simp [MachineState.evalOpcode] at h
    subst next
    intro event operation access he hm hw
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm
  | _=>simp [readSpaceProfile] at supported

theorem step_preserves_read_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : readSpaceProfile instruction.opcode=true) (before : StateReadSpaces p thread s) :
    StateReadSpaces p thread (s.step (geometry p) thread profile (memory p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateReadSpaces p thread
      (match s.evalOpcode (geometry p) thread profile (memory p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_read_spaces p profile thread O s next opcode supported before he
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>
        simpa only [hg,StateReadSpaces,MachineState.advance] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg,StateReadSpaces,MachineState.advance] using before
        | true=>
          simp only [hg]
          cases heval : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_read_spaces p profile thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_read_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : StateReadSpaces p thread s) :
    StateReadSpaces p thread (MachineState.tick program (geometry p) thread profile (memory p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_read_space_profile instruction member
      exact step_preserves_read_spaces p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- Every finite actual thread history writes only global or own-CTA shared memory. -/
theorem run_read_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    StateReadSpaces p thread (runState p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation access he hm hw
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateReadSpaces p thread
      (MachineState.tick program (geometry p) thread profile (memory p) O
        (runState p profile thread O steps))
    exact tick_preserves_read_spaces p profile thread O _ ih
#print axioms run_read_spaces
end AmpereTiledMatmul.Verification
