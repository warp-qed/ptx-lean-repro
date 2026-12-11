import Common.Proof.Values.CodecSizeRules
import Kernels.FlashAttention.Proof
import Common.Proof.Execution.State.ScalarStateRules
namespace FlashAttention
open PTX.Model

def dataProfile : Opcode → Bool
  | .scalar _=>true
  | .load spec=>spec.space==.param || (spec.space==.global && spec.type==.float .f32)
  | .store spec=>spec.space==.global && spec.type==.float .f32
  | _=>false

theorem program_data_profile : program.all (fun instruction=>dataProfile instruction.opcode)=true := rfl

def MemoryRegime (p : Params) (operation : MemoryOperation SymbolicByte) : Prop :=
  operation.attributes.proxy=.generic ∧
    ((operation.kind=.load ∧ operation.write=none ∧
      ∃ access,operation.read=some access ∧
        access.footprint.space=.kernelParam p.launch.device p.launch.grid) ∨
    (∀ access,operation.read=some access ∨ operation.write=some access →
      access.footprint.space=.global p.launch.device ∧
        access.footprint.size=4 ∧ access.footprint.base.toNat%4=0))

def StateMemoryRegime (p : Params) (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → MemoryRegime p operation

theorem global_access_regime {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (hfour : encoded.size=4)
    (h : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread)
      .global raw encoded=.ok access) :
    access.footprint.space=.global p.launch.device ∧
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0 := by
  obtain ⟨address,hr,hs,hbase,hsize,_,_,_,halign,_,_⟩:=
    MachineState.makeMemoryAccess_sound (memory (initial:=initial) p) ((geometry p).threadId thread)
      .global raw encoded encoded.size access h
  have expected : (memory (initial:=initial) p).addressing.resolve ((geometry p).threadId thread) .global raw=
      some ⟨.global p.launch.device,raw⟩ := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  have ha : address=⟨.global p.launch.device,raw⟩:=Option.some.inj (hr.symm.trans expected)
  subst address
  refine ⟨hs,hsize.trans hfour,?_⟩
  rw [hbase,←hfour]
  exact halign

theorem parameter_access_space {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread)
      .param raw encoded=.ok access) :
    access.footprint.space=.kernelParam p.launch.device p.launch.grid := by
  obtain ⟨address,hr,hs,_,_,_,_,_,_,_,_⟩:=
    MachineState.makeMemoryAccess_sound (memory (initial:=initial) p) ((geometry p).threadId thread)
      .param raw encoded encoded.size access h
  have expected : (memory (initial:=initial) p).addressing.resolve ((geometry p).threadId thread) .param raw=
      some ⟨.kernelParam p.launch.device p.launch.grid,raw⟩ := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  have ha : address=⟨.kernelParam p.launch.device p.launch.grid,raw⟩:=
    Option.some.inj (hr.symm.trans expected)
  subst address
  exact hs

theorem load_regime {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (s next : MachineState) (load : ScalarLoad)
    (supported : dataProfile (.load load)=true)
    (h : s.evalLoad (geometry p) thread (memory (initial:=initial) p) O load=.ok next) :
    ∃ access,
      next.events=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.load,load.attributes,some access,none⟩⟩] ∧
      MemoryRegime p ⟨.gpuThread ((geometry p).threadId thread),.load,load.attributes,some access,none⟩ := by
  obtain ⟨raw,value,encoded,access,_,_,ht,he,_,hproxy,haccess,_,_,hn⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p) O load h
  refine ⟨access,by rw [hn,MachineState.writeMemoryValue_events];rfl,hproxy,?_⟩
  have forms : load.space=.param ∨ load.space=.global ∧ load.type=.float .f32 := by
    simpa [dataProfile] using supported
  rcases forms with hparam | ⟨hglobal,hfloat⟩
  · apply Or.inl
    refine ⟨rfl,rfl,access,rfl,?_⟩
    rw [hparam] at haccess
    exact parameter_access_space (initial:=initial) p thread raw encoded access haccess
  · apply Or.inr
    rw [hfloat] at ht he
    have hfour : encoded.size=4:=encoded_size_of_memoryBytes (.float .f32) value encoded he 4 rfl
    rw [hglobal] at haccess
    have facts:=global_access_regime (initial:=initial) p thread raw encoded access hfour haccess
    intro other hfacet
    rcases hfacet with hr | hw
    · have heq : access=other:=Option.some.inj hr
      subst other
      exact facts
    · cases hw

theorem store_regime {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (store : ScalarStore)
    (supported : dataProfile (.store store)=true)
    (h : s.evalStore (geometry p) thread (memory (initial:=initial) p) store=.ok next) :
    ∃ access,
      next.events=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,store.attributes,none,some access⟩⟩] ∧
      MemoryRegime p ⟨.gpuThread ((geometry p).threadId thread),.store,store.attributes,none,some access⟩ := by
  obtain ⟨raw,value,encoded,access,_,_,ht,he,_,hproxy,_,_,haccess,_,_,_,hn⟩:=
    MachineState.evalStore_data_provenance s next (geometry p) thread (memory (initial:=initial) p) store h
  refine ⟨access,by rw [hn];rfl,hproxy,Or.inr ?_⟩
  have forms : store.space=.global ∧ store.type=.float .f32 := by
    simpa [dataProfile] using supported
  rw [forms.2] at ht he
  have hfour : encoded.size=4:=encoded_size_of_memoryBytes (.float .f32) value encoded he 4 rfl
  rw [forms.1] at haccess
  have facts:=global_access_regime (initial:=initial) p thread raw encoded access hfour haccess
  intro other hfacet
  rcases hfacet with hr | hw
  · cases hr
  · have heq : access=other:=Option.some.inj hw
    subst other
    exact facts

theorem evalOpcode_preserves_memory_regime {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (before : StateMemoryRegime p s)
    (h : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode=.ok next) :
    StateMemoryRegime p next := by
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next (geometry p) thread profile O opcode h
    intro event operation he hm
    exact before event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨access,hnext,hregime⟩:=load_regime (initial:=initial) p thread O s next spec supported h
    intro event operation he hm
    rw [hnext] at he
    rcases List.mem_append.mp he with old | fresh
    · exact before event operation old hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq := Option.some.inj hm
      subst operation
      exact hregime
  | store spec=>
    obtain ⟨access,hnext,hregime⟩:=store_regime (initial:=initial) p thread s next spec supported h
    intro event operation he hm
    rw [hnext] at he
    rcases List.mem_append.mp he with old | fresh
    · exact before event operation old hm
    · simp only [List.mem_singleton] at fresh
      subst event
      have heq := Option.some.inj hm
      subst operation
      exact hregime
  | _=>simp [dataProfile] at supported

#print axioms program_data_profile
#print axioms global_access_regime
#print axioms parameter_access_space
#print axioms load_regime
#print axioms store_regime
#print axioms evalOpcode_preserves_memory_regime
end FlashAttention

namespace FlashAttention
open PTX.Model

theorem step_preserves_memory_regime {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (before : StateMemoryRegime p s) :
    StateMemoryRegime p (s.step (geometry p) thread profile (memory (initial:=initial) p) O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateMemoryRegime p
      (match s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_memory_regime (initial:=initial) p profile thread O s next opcode supported before he
  cases hs : s.status with
  | running=>
    simp only [MachineState.step,hs]
    cases guard with
    | none=>exact body
    | some predicate=>
      cases hg : s.predicate predicate with
      | error fault=>
        simpa only [hg,StateMemoryRegime,MachineState.advance] using before
      | ok take=>
        cases take with
        | false=>simpa only [hg,StateMemoryRegime,MachineState.advance] using before
        | true=>
          simp only [hg]
          cases heval : s.evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_memory_regime (initial:=initial) p profile thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_regime {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (before : StateMemoryRegime p s) :
    StateMemoryRegime p (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp program_data_profile instruction member
      exact step_preserves_memory_regime (initial:=initial) p profile thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- All arbitrary finite executions, even failed prefixes: actual global data
accesses remain aligned f32, and parameter accesses are read-only. This uses
the real interpreter and no oracle/Pre value or memory-consistency assumption. -/
theorem run_memory_regime {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :
    StateMemoryRegime p (runState (initial:=initial) p profile thread O steps) := by
  induction steps with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateMemoryRegime p
      (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O
        (runState (initial:=initial) p profile thread O steps))
    exact tick_preserves_memory_regime (initial:=initial) p profile thread O _ ih
#print axioms step_preserves_memory_regime
#print axioms tick_preserves_memory_regime
#print axioms run_memory_regime
end FlashAttention
