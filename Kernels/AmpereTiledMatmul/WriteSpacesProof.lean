import Kernels.AmpereTiledMatmul.Proof
import Common.PTX.ScalarStateRules

namespace AmpereTiledMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Only the instruction forms actually present in this kernel. -/
def writeProfile : Opcode → Bool
  | .scalar _ | .load _ | .cpAsync _ | .ldMatrix _ | .mma16816 _=>true
  | .store spec=>spec.space==.global
  | .barrier spec=>foundationFullCTABarrierForm spec
  | .asyncCommit .copy | .asyncWait ⟨.copy,0,.full⟩=>true
  | _=>false

theorem program_write_profile :
    program.all (fun instruction=>writeProfile instruction.opcode)=true := rfl

/-- A statement about actual interpreter events. No parameter value, Pre,
consistency, race freedom, or speculative scheduling is assumed. -/
def StateWriteSpaces (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access →
    access.footprint.space=.global p.launch.device ∨
      access.footprint.space=.shared ((geometry p).threadId thread).cta

theorem made_access_space (p : Params) (thread : ThreadCoord (geometry p))
    (space : AddressSpace) (raw : BitVec 64) (encoded : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (allowed : space=.global ∨ space=.sharedCTA)
    (h : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      space raw encoded alignment=.ok access) :
    access.footprint.space=.global p.launch.device ∨
      access.footprint.space=.shared ((geometry p).threadId thread).cta := by
  obtain ⟨address,hr,hs,_,_,_,_,_,_,_,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
      space raw encoded alignment access h
  rcases allowed with rfl | rfl
  · have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .global raw=
        some ⟨.global p.launch.device,raw⟩ := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        truncate64,geometry,LaunchGeometry.threadId]
    have eq:=Option.some.inj (hr.symm.trans expected)
    subst address
    exact Or.inl hs
  · have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .sharedCTA raw=
        some ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate raw⟩ := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace]
    have eq:=Option.some.inj (hr.symm.trans expected)
    subst address
    exact Or.inr hs

theorem evalOpcode_preserves_write_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : writeProfile opcode=true) (before : StateWriteSpaces p thread s)
    (h : s.evalOpcode (geometry p) thread profile (memory p) O opcode=.ok next) :
    StateWriteSpaces p thread next := by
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
    have space:=made_access_space p thread spec.space raw encoded encoded.size write (Or.inl hs) haccess
    intro event operation access he hm hw
    rw [hn] at he
    change event∈s.events++[_] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · simp only [List.mem_singleton] at fresh
      subst event
      cases hm
      cases hw
      exact space
  | cpAsync spec=>
    obtain ⟨source,destination,count,read,write,query,_,_,_,_,data,events,_⟩:=
      MachineState.evalCpAsync_inputs_and_data_provenance s next (geometry p) thread
        (memory p) O spec h
    have hwrite :
        write.footprint.space=.global p.launch.device ∨
          write.footprint.space=.shared ((geometry p).threadId thread).cta := by
      rcases data with ⟨_,_,_,made⟩ | ⟨positive,payload,actual,_,_,_,_,made⟩
      · exact made_access_space p thread .sharedCTA destination _ spec.size.bytes write (Or.inr rfl) made
      · exact made_access_space p thread .sharedCTA destination _ spec.size.bytes write (Or.inr rfl) made
    intro event operation access he hm hw
    rw [events] at he
    rcases List.mem_append.mp he with old | fresh
    · exact prior event operation access old hm hw
    · cases read <;> simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,
        or_false] at fresh
      all_goals rcases fresh with fresh | fresh
      all_goals try solve | subst event;cases hm
      all_goals try solve | subst event;cases hm;cases hw;exact hwrite
      all_goals rcases fresh with fresh | fresh
      all_goals subst event;cases hm
      all_goals try cases hw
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

theorem step_preserves_write_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : writeProfile instruction.opcode=true) (before : StateWriteSpaces p thread s) :
    StateWriteSpaces p thread (s.step (geometry p) thread profile (memory p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateWriteSpaces p thread
      (match s.evalOpcode (geometry p) thread profile (memory p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_write_spaces p profile thread O s next opcode supported before he
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>
        simpa only [hg,StateWriteSpaces,MachineState.advance] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg,StateWriteSpaces,MachineState.advance] using before
        | true=>
          simp only [hg]
          cases heval : s.evalOpcode (geometry p) thread profile (memory p) O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_write_spaces p profile thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_write_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : StateWriteSpaces p thread s) :
    StateWriteSpaces p thread (MachineState.tick program (geometry p) thread profile (memory p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_write_profile instruction member
      exact step_preserves_write_spaces p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- Every finite actual thread history writes only global or own-CTA shared memory. -/
theorem run_write_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    StateWriteSpaces p thread (runState p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation access he hm hw
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateWriteSpaces p thread
      (MachineState.tick program (geometry p) thread profile (memory p) O
        (runState p profile thread O steps))
    exact tick_preserves_write_spaces p profile thread O _ ih
#print axioms step_preserves_write_spaces
#print axioms tick_preserves_write_spaces
#print axioms run_write_spaces

#print axioms program_write_profile
#print axioms made_access_space
#print axioms evalOpcode_preserves_write_spaces
end AmpereTiledMatmul

namespace AmpereTiledMatmul
open PTX.Model
theorem graph_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte),
      event∈e.execution.threadEvents thread ∧ (e.toGraph rf co sc).event? id=some event ∧
      event.memory?=some op) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event∈e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      exact Or.inl ⟨thread,event,ht,rfl,hm⟩
    · subst event;cases hm
    · obtain ⟨site,hs,hevent⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩


#print axioms graph_memory_cases
end AmpereTiledMatmul

namespace AmpereTiledMatmul
open PTX.Model

/-- Space/allocation separation holds before establishing any input values. -/
theorem writable_byte_not_parameter (p : Params) (thread : ThreadCoord (geometry p))
    (access : MemoryAccess SymbolicByte)
    (spaces : access.footprint.space=.global p.launch.device ∨
      access.footprint.space=.shared ((geometry p).threadId thread).cta)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : access.atPhysical (memory p).layout byte value) : byte.allocation≠3 := by
  obtain ⟨address,hvalue,hlayout⟩:=h
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  rcases spaces with hs | hs
  · have ha:=hc.1.trans hs
    simp only [memory,ha] at hlayout
    split at hlayout
    · split at hlayout
      · cases hlayout;simp
      · split at hlayout
        · cases hlayout;simp
        · split at hlayout
          · cases hlayout;simp
          · cases hlayout
    · cases hlayout
  · have ha:=hc.1.trans hs
    simp only [memory,ha] at hlayout
    split at hlayout
    · cases hlayout
      change 4+((geometry p).threadId thread).cta.block≠3
      omega
    · cases hlayout

theorem parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨operation,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  rcases graph_memory_cases p profile initial e rf co sc id operation hm with
    ⟨thread,event,ht,he,hmem⟩ | ⟨site,hs,rfl,he⟩
  · have hspaces:=run_write_spaces p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) event operation access ht hmem hwrite
    exact writable_byte_not_parameter p thread access hspaces ⟨3,offset⟩ value
      ⟨address,hvalue,hlayout⟩ rfl
  · cases hwrite

theorem parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact parameter_unwritten p profile initial e rf co sc offset w v hw
  · exact parameter_unwritten p profile initial e rf co sc offset w v hw

/-- Deliberately conditional: noMixedSizeRace is an explicit obligation on the
SAME witness graph, not a new Pre field and not an established Ampere theorem. -/
theorem parameter_bytes_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  obtain ⟨value,encoded,hsize,id,ho,ht,he,hid,hreads⟩:=
    complete_parameter_read_in_graph p profile initial e admission complete w.rf w.co w.sc thread slot
  refine ⟨value,encoded,hsize,ho,ht,he,?_⟩
  intro i
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i)
    (parameter_untainted p profile initial e w.rf w.co w.sc (w.cause e) _ id)
    (fun write written=>parameter_unwritten p profile initial e w.rf w.co w.sc _ write written)

#print axioms writable_byte_not_parameter
#print axioms parameter_unwritten
#print axioms parameter_untainted
#print axioms parameter_bytes_of_enabled_witness
end AmpereTiledMatmul

