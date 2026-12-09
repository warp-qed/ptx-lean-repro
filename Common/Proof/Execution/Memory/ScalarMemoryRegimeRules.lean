import Common.Proof
import Common.Proof.Values.CodecSizeRules
namespace PTX.Model.ScalarMemoryRegime
open PTX.Model

/-- A proof profile, not a new admission or consistency policy. -/
def dataProfile : Opcode → Bool
  | .scalar _=>true
  | .load spec=>spec.space==.param || (spec.space==.global && spec.type.memoryBytes==some 4)
  | .store spec=>spec.space==.global && spec.type.memoryBytes==some 4
  | _=>false

def MemoryRegime (K : KernelLaunch) (operation : MemoryOperation SymbolicByte) : Prop :=
  operation.attributes.proxy=.generic ∧
    ((operation.kind=.load ∧ operation.write=none ∧
      ∃ access,operation.read=some access ∧
        access.footprint.space=.kernelParam K.geometry.launch.device K.geometry.launch.grid) ∨
    (∀ access,operation.read=some access ∨ operation.write=some access →
      access.footprint.space=.global K.geometry.launch.device ∧
        access.footprint.size=4 ∧ access.footprint.base.toNat%4=0))
def StateMemoryRegime (K : KernelLaunch) (s : MachineState) : Prop :=
  ∀ event operation,event∈s.events → event.memory?=some operation → MemoryRegime K operation

theorem global_access_regime (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (hfour : encoded.size=4)
    (h : MachineState.makeMemoryAccess K.memory (K.geometry.threadId thread) .global raw encoded=.ok access) :
    access.footprint.space=.global K.geometry.launch.device ∧
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0 := by
  obtain ⟨address,resolve,space,base,size,_,_,_,aligned,_⟩:=
    MachineState.makeMemoryAccess_sound K.memory (K.geometry.threadId thread)
      .global raw encoded encoded.size access h
  have projected:=congrArg (Option.map ByteAddress.space) resolve
  change some (MemorySpace.global K.geometry.launch.device)=some address.space at projected
  refine ⟨space.trans (Option.some.inj projected).symm,size.trans hfour,?_⟩
  rw [base,←hfour]
  exact aligned

theorem parameter_access_space (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (raw : BitVec 64) (encoded : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess K.memory (K.geometry.threadId thread) .param raw encoded=.ok access) :
    access.footprint.space=.kernelParam K.geometry.launch.device K.geometry.launch.grid := by
  obtain ⟨address,resolve,space,_,_,_,_,_,_,_⟩:=
    MachineState.makeMemoryAccess_sound K.memory (K.geometry.threadId thread)
      .param raw encoded encoded.size access h
  have projected:=congrArg (Option.map ByteAddress.space) resolve
  change some (MemorySpace.kernelParam K.geometry.launch.device K.geometry.launch.grid)=some address.space at projected
  exact space.trans (Option.some.inj projected).symm

theorem load_regime (K : KernelLaunch) (thread : ThreadCoord K.geometry) (O : Oracle)
    (s next : MachineState) (load : ScalarLoad)
    (supported : dataProfile (.load load)=true)
    (h : s.evalLoad K.geometry thread K.memory O load=.ok next) :
    ∃ access,
      next.events=s.events++[⟨.program ⟨K.geometry.threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread (K.geometry.threadId thread),.load,load.attributes,some access,none⟩⟩] ∧
      MemoryRegime K ⟨.gpuThread (K.geometry.threadId thread),.load,load.attributes,some access,none⟩ := by
  obtain ⟨raw,value,encoded,access,_,_,_,encoding,_,proxy,actual,_,_,state⟩:=
    MachineState.evalLoad_data_provenance s next K.geometry thread K.memory O load h
  refine ⟨access,by rw [state];simp only [MachineState.writeMemoryValue_events];rfl,proxy,?_⟩
  have forms : load.space=.param ∨ load.space=.global ∧ load.type.memoryBytes=some 4 := by
    simpa [dataProfile] using supported
  rcases forms with param | ⟨global,bytes⟩
  · left
    refine ⟨rfl,rfl,access,rfl,?_⟩
    rw [param] at actual
    exact parameter_access_space K thread raw encoded access actual
  · right
    have four:=encoded_size_of_memoryBytes load.type value encoded encoding 4 bytes
    rw [global] at actual
    have shape:=global_access_regime K thread raw encoded access four actual
    intro other facet
    rcases facet with read | write
    · have same : access=other:=Option.some.inj read
      subst other;exact shape
    · cases write

theorem store_regime (K : KernelLaunch) (thread : ThreadCoord K.geometry)
    (s next : MachineState) (store : ScalarStore)
    (supported : dataProfile (.store store)=true)
    (h : s.evalStore K.geometry thread K.memory store=.ok next) :
    ∃ access,
      next.events=s.events++[⟨.program ⟨K.geometry.threadId thread,s.instruction,0,0⟩,
        .memory ⟨.gpuThread (K.geometry.threadId thread),.store,store.attributes,none,some access⟩⟩] ∧
      MemoryRegime K ⟨.gpuThread (K.geometry.threadId thread),.store,store.attributes,none,some access⟩ := by
  obtain ⟨raw,value,encoded,access,_,_,_,encoding,_,proxy,_,_,actual,_,_,_,state⟩:=
    MachineState.evalStore_data_provenance s next K.geometry thread K.memory store h
  refine ⟨access,by rw [state];rfl,proxy,Or.inr ?_⟩
  have forms : store.space=.global ∧ store.type.memoryBytes=some 4 := by
    simpa [dataProfile] using supported
  have four:=encoded_size_of_memoryBytes store.type value encoded encoding 4 forms.2
  rw [forms.1] at actual
  have shape:=global_access_regime K thread raw encoded access four actual
  intro other facet
  rcases facet with read | write
  · cases read
  · have same : access=other:=Option.some.inj write
    subst other;exact shape

#print axioms global_access_regime
#print axioms parameter_access_space
#print axioms load_regime
#print axioms store_regime
theorem evalOpcode_preserves_memory_regime (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s next : MachineState) (opcode : Opcode)
    (supported : dataProfile opcode=true) (before : StateMemoryRegime K s)
    (h : s.evalOpcode K.geometry thread K.profile K.memory O opcode=.ok next) :
    StateMemoryRegime K next := by
  cases opcode with
  | scalar opcode=>
    have frame:=MachineState.evalScalar_no_new_memory s next K.geometry thread K.profile O opcode h
    intro event operation he hm
    exact before event operation (frame event operation he hm) hm
  | load spec=>
    obtain ⟨access,hnext,hregime⟩:=load_regime K thread O s next spec supported h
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
    obtain ⟨access,hnext,hregime⟩:=store_regime K thread s next spec supported h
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

#print axioms global_access_regime
#print axioms parameter_access_space
#print axioms load_regime
#print axioms store_regime
#print axioms evalOpcode_preserves_memory_regime
end PTX.Model.ScalarMemoryRegime

namespace PTX.Model.ScalarMemoryRegime
open PTX.Model

theorem step_preserves_memory_regime (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState) (instruction : Instruction)
    (supported : dataProfile instruction.opcode=true) (before : StateMemoryRegime K s) :
    StateMemoryRegime K (s.step K.geometry thread K.profile K.memory O instruction) := by
  rcases instruction with ⟨guard,opcode⟩
  have body : StateMemoryRegime K
      (match s.evalOpcode K.geometry thread K.profile K.memory O opcode with
       | .ok next=>next | .error fault=>{s with status:=.fault fault}) := by
    cases he : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
    | error fault=>exact before
    | ok next=>exact evalOpcode_preserves_memory_regime K thread O s next opcode supported before he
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
          cases heval : s.evalOpcode K.geometry thread K.profile K.memory O opcode with
          | error fault=>exact before
          | ok next=>
            exact evalOpcode_preserves_memory_regime K thread O s next opcode supported before heval
  | exited=>simpa only [MachineState.step,hs] using before
  | fault fault=>simpa only [MachineState.step,hs] using before

theorem tick_preserves_memory_regime (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (s : MachineState)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true)
    (before : StateMemoryRegime K s) :
    StateMemoryRegime K (MachineState.tick K.program K.geometry thread K.profile K.memory O s) := by
  cases hs : s.status with
  | running=>
    simp only [MachineState.tick,hs]
    cases hf : K.program[s.pc]? with
    | none=>exact before
    | some instruction=>
      have member : instruction∈K.program:=List.mem_iff_getElem?.mpr ⟨s.pc,hf⟩
      have supported:=List.all_eq_true.mp accepted instruction member
      exact step_preserves_memory_regime K thread O s instruction supported before
  | exited=>simpa only [MachineState.tick,hs] using before
  | fault fault=>simpa only [MachineState.tick,hs] using before

/-- All arbitrary finite executions, even failed prefixes: actual global data
accesses remain aligned f32, and parameter accesses are read-only. This uses
the real interpreter and no oracle/Pre value or memory-consistency assumption. -/
theorem run_memory_regime (K : KernelLaunch)
    (thread : ThreadCoord K.geometry) (O : Oracle) (steps : Nat)
    (accepted : K.program.all (fun instruction=>dataProfile instruction.opcode)=true) :
    StateMemoryRegime K (MachineState.run K.program K.geometry thread K.profile K.memory O steps) := by
  induction steps with
  | zero=>
    intro event operation he hm
    change event∈[⟨.program ⟨K.geometry.threadId thread,0,0,0⟩,.threadStart⟩] at he
    simp only [List.mem_singleton] at he
    subst event
    cases hm
  | succ steps ih=>
    change StateMemoryRegime K
      (MachineState.tick K.program K.geometry thread K.profile K.memory O
        (MachineState.run K.program K.geometry thread K.profile K.memory O steps))
    exact tick_preserves_memory_regime K thread O _ accepted ih
#print axioms step_preserves_memory_regime
#print axioms tick_preserves_memory_regime
#print axioms run_memory_regime
end PTX.Model.ScalarMemoryRegime
