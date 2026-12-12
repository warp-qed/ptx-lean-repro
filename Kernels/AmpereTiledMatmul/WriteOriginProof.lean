import Kernels.AmpereTiledMatmul.WriteSpacesProof
import Kernels.AmpereTiledMatmul.SharedWriteClassificationProof

namespace AmpereTiledMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Source-derived write classification. Every non-global write is a real
cp.async effect of this thread with generic proxy. This is an invariant of
all actual prefixes, with no completion, consistency or value assumption. -/
def StateWriteOrigins (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation → operation.write=some access →
    access.footprint.space=.global p.launch.device ∨
      ∃ instruction,event.origin=.asynchronous ((geometry p).threadId thread) instruction 0 1 ∧
        access.footprint.space=.shared ((geometry p).threadId thread).cta ∧ operation.attributes.proxy=.generic

theorem evalOpcode_preserves_write_origins (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : writeProfile opcode=true) (before : StateWriteOrigins p thread s)
    (h : s.evalOpcode (geometry p) thread profile (memory p) O opcode=.ok next) :
    StateWriteOrigins p thread next := by
  have prior (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
      (access : MemoryAccess SymbolicByte) (he : event∈s.events)
      (hm : event.memory?=some operation) (hw : operation.write=some access) :=
    before event operation access he hm hw
  cases opcode with
  | scalar opcode=>
    intro event operation access he hm hw
    exact prior event operation access
      (MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
        event operation he hm) hm hw
  | load spec=>
    obtain ⟨raw,value,encoded,read,_,_,_,_,_,_,_,_,_,hn⟩:=
      MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw
    rw [hn] at he
    simp only [MachineState.writeMemoryValue_events] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
      cases hw
  | store spec=>
    obtain ⟨raw,value,encoded,write,_,_,_,_,_,_,_,_,haccess,_,_,_,hn⟩:=
      MachineState.evalStore_data_provenance s next (geometry p) thread (memory p) spec h
    have hs : spec.space=.global := by simpa [writeProfile] using supported
    intro event operation access he hm hw
    rw [hn] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
      cases hw
      have resolved := MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
        spec.space raw encoded encoded.size write haccess
      obtain ⟨address,hr,hsame,_,_,_,_,_,_,_,_⟩:=resolved
      have expected : (memory p).addressing.resolve ((geometry p).threadId thread) spec.space raw=
          some ⟨.global p.launch.device,raw⟩:=by
        rw [hs]
        simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
          truncate64,geometry,LaunchGeometry.threadId]
      have same:=Option.some.inj (hr.symm.trans expected)
      subst address
      exact Or.inl hsame
  | cpAsync spec=>
    obtain ⟨source,destination,count,read,write,query,_,_,_,_,data,events,_⟩:=
      MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) thread
        (memory p) O spec h
    have shape:=Verification.copy_evidence_destination_shape p thread s O spec source destination count read write query data
    intro event operation access he hm hw
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · obtain ⟨same,sameAccess⟩:=Verification.actual_copy_write_event p thread s.instruction read write
        event operation access fresh hm hw
      subst event
      cases hm
      subst access
      exact Or.inr ⟨s.instruction,rfl,shape.1,rfl⟩
  | ldMatrix spec=>
    obtain ⟨d,valid⟩:=MachineState.evalLdMatrix_data_provenance s next (geometry p) thread (memory p) O spec h
    intro event operation access he hm hw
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
    intro event operation access he hm hw
    rw [valid.2.2.2.2.2.2,d.emitted_event] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
  | barrier spec=>
    have hf : foundationFullCTABarrierForm spec=true:=supported
    obtain ⟨hmode,_⟩:=full_cta_barrier_form_implies spec hf
    rcases spec with ⟨mode,resource,count,aligned⟩
    cases hmode
    obtain ⟨v,countNat,_,_,rfl⟩:=MachineState.sync_barrier_success s next (geometry p) thread resource count aligned h
    intro event operation access he hm hw
    change event∈s.events++[_,_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl <;> cases hm
  | asyncCommit family=>
    cases family <;> simp only [writeProfile,Bool.false_eq_true] at supported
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
      simp only [writeProfile,Bool.false_eq_true] at supported
    simp [MachineState.evalOpcode] at h
    subst next
    intro event operation access he hm hw
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event;cases hm
  | _=>simp [writeProfile] at supported

theorem step_preserves_write_origins (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : writeProfile instruction.opcode=true) (before : StateWriteOrigins p thread s) :
    StateWriteOrigins p thread (s.step (geometry p) thread profile (memory p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateWriteOrigins p thread
      (match s.evalOpcode (geometry p) thread profile (memory p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_write_origins p profile thread O s next opcode supported before he
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>
        simpa only [hg,StateWriteOrigins,MachineState.advance] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg,StateWriteOrigins,MachineState.advance] using before
        | true=>
          simp only [hg]
          cases heval : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_write_origins p profile thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_write_origins (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : StateWriteOrigins p thread s) :
    StateWriteOrigins p thread (MachineState.tick program (geometry p) thread profile (memory p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_write_profile instruction member
      exact step_preserves_write_origins p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- Every finite actual thread history writes only global or own-CTA shared memory. -/
theorem run_write_origins (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    StateWriteOrigins p thread (runState p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation access he hm hw
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateWriteOrigins p thread
      (MachineState.tick program (geometry p) thread profile (memory p) O
        (runState p profile thread O steps))
    exact tick_preserves_write_origins p profile thread O _ ih
#print axioms step_preserves_write_origins
#print axioms tick_preserves_write_origins
#print axioms run_write_origins

#print axioms evalOpcode_preserves_write_origins
end AmpereTiledMatmul

