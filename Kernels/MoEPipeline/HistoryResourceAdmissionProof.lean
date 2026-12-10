import Common.PTX.MemoryModel.ExecutionContext
import Common.Proof.Composition.SequentialMemoryAdmissionRules
import Kernels.MoEPipeline.Proof
import Kernels.MoEPipeline.HistoryResourcePlan
import Common.Proof.Composition.SequentialTraceBoundaryRules
import Common.PTX.Composition.SequentialMemoryAdmission

namespace MoEPipeline
open PTX.Model

/-- Exactly the physical allocation classes of the actual nine-buffer arena
and the actual launch-private ABI;this is a proved layout property,not Pre. -/
def IsHistoryStorageByte (byte : PhysicalByte) : Prop :=
  (∃ buffer : Buffer,byte.allocation=allocation buffer) ∨ byte.allocation=3

theorem Arena.global_layout_storage (arena : Arena) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : arena.globalLayout address=some byte) :
    ∃ buffer : Buffer,byte.allocation=allocation buffer := by
  cases space : address.space with
  | global device=>
    simp only [Arena.globalLayout,space] at resolved
    split at resolved
    · obtain ⟨buffer,_,_,same⟩:=arena.locate_sound address.offset.toNat byte resolved
      exact ⟨buffer,congrArg PhysicalByte.allocation same⟩
    · cases resolved
  | _=>simp [Arena.globalLayout,space] at resolved

/-- A proof about the literal actual memory-map construction used by all
three kernels. It introduces no replacement interpreter or expected value. -/
private theorem parameter_overlay_storage (arena : Arena) (launch : LaunchId) (length : Nat)
    (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (match address.space with
      | .kernelParam device grid=>
          if device=launch.device ∧ grid=launch.grid ∧ address.offset.toNat<length
          then some (PhysicalByte.mk 3 address.offset.toNat) else none
      | _=>arena.globalLayout address)=some byte) : IsHistoryStorageByte byte := by
  cases space : address.space with
  | kernelParam device grid=>
    simp only [space] at resolved
    split at resolved
    · exact Or.inr (congrArg PhysicalByte.allocation (Option.some.inj resolved).symm)
    · cases resolved
  | _=>exact Or.inl (arena.global_layout_storage address byte (by simpa [space] using resolved))

theorem routing_memory_storage (p : MoERouting.Params) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (MoERouting.memory p).layout address=some byte) : IsHistoryStorageByte byte :=
  parameter_overlay_storage p.arena p.launch 32 address byte resolved

theorem experts_memory_storage (p : MoEExperts.Params) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (MoEExperts.memory p).layout address=some byte) : IsHistoryStorageByte byte :=
  parameter_overlay_storage p.arena p.launch 64 address byte resolved

theorem combine_memory_storage (p : MoECombine.Params) (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (MoECombine.memory p).layout address=some byte) : IsHistoryStorageByte byte :=
  parameter_overlay_storage p.arena p.launch 32 address byte resolved

variable {initial final : InitialMemory}

theorem actual_history_storage (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    IsHistoryStorageByte byte := by
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩
  obtain ⟨stage,member,_,_,memory⟩:=trace.snapshot_stage_data located.snapshot snapshotMember
  change located.snapshot.kernel.memory.layout address=some byte at resolved
  rw [memory] at resolved
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact routing_memory_storage (routingParams cfg) address byte resolved
  · exact experts_memory_storage (expertParams cfg) address byte resolved
  · exact combine_memory_storage (combineParams cfg) address byte resolved

/-- The actual stages all address the same declared global arena. This
is a theorem of their real memory definitions,not a supplied layout callback. -/
theorem actual_snapshot_global_layout (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (snapshotMember : snapshot∈trace.snapshots)
    (device : Nat) (offset : BitVec 64) :
    snapshot.kernel.memory.layout ⟨.global device,offset⟩=
      cfg.arena.globalLayout ⟨.global device,offset⟩ := by
  obtain ⟨stage,member,_,_,memory⟩:=trace.snapshot_stage_data snapshot snapshotMember
  rw [memory]
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact routing_global_layout cfg profile device offset
  · exact experts_global_layout cfg profile device offset
  · exact combine_global_layout cfg profile device offset

theorem actual_history_global_layout (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (device : Nat) (offset : BitVec 64) :
    located.layout ⟨.global device,offset⟩=cfg.arena.globalLayout ⟨.global device,offset⟩ :=
  actual_snapshot_global_layout cfg profile trace located.snapshot
    (List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩) device offset

theorem actual_history_device (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    located.snapshot.kernel.geometry.launch.device=cfg.arena.device := by
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩
  obtain ⟨stage,member,_,geometry,_⟩:=trace.snapshot_stage_data located.snapshot snapshotMember
  rw [geometry]
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

def IsHistoryAddress (launch : LaunchId) (device : Nat)
    (address : ByteAddress) (byte : PhysicalByte) : Prop :=
  (address.space=.kernelParam launch.device launch.grid ∧ byte.allocation=3) ∨
    (address.space=.global device ∧ byte.allocation≠3)

private theorem parameter_overlay_address (arena : Arena) (launch : LaunchId) (length : Nat)
    (address : ByteAddress) (byte : PhysicalByte)
    (resolved : (match address.space with
      | .kernelParam device grid=>
          if device=launch.device ∧ grid=launch.grid ∧ address.offset.toNat<length
          then some (PhysicalByte.mk 3 address.offset.toNat) else none
      | _=>arena.globalLayout address)=some byte) :
    IsHistoryAddress launch arena.device address byte := by
  cases space : address.space with
  | kernelParam device grid=>
    simp only [space] at resolved
    split at resolved
    next form=>
      exact Or.inl ⟨by rw [space,form.1,form.2.1],
        congrArg PhysicalByte.allocation (Option.some.inj resolved).symm⟩
    next=>cases resolved
  | global device=>
    simp only [space,Arena.globalLayout] at resolved
    split at resolved
    next deviceSame=>
      have notParameter : byte.allocation≠3 := by
        obtain ⟨buffer,_,_,same⟩:=arena.locate_sound address.offset.toNat byte resolved
        rw [same]
        exact allocation_not_parameter buffer
      exact Or.inr ⟨by rw [space,deviceSame],notParameter⟩
    next=>cases resolved
  | _=>simp [Arena.globalLayout,space] at resolved

theorem actual_snapshot_address (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (snapshotMember : snapshot∈trace.snapshots)
    (address : ByteAddress) (byte : PhysicalByte)
    (resolved : snapshot.kernel.memory.layout address=some byte) :
    IsHistoryAddress snapshot.launch cfg.arena.device address byte := by
  obtain ⟨stage,member,_,geometry,memory⟩:=trace.snapshot_stage_data snapshot snapshotMember
  change snapshot.kernel.memory.layout address=some byte at resolved
  rw [memory] at resolved
  change IsHistoryAddress snapshot.kernel.geometry.launch cfg.arena.device address byte
  rw [geometry]
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact parameter_overlay_address (routingParams cfg).arena (routingParams cfg).launch 32 address byte resolved
  · exact parameter_overlay_address (expertParams cfg).arena (expertParams cfg).launch 64 address byte resolved
  · exact parameter_overlay_address (combineParams cfg).arena (combineParams cfg).launch 32 address byte resolved

theorem actual_history_address (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    IsHistoryAddress located.snapshot.launch cfg.arena.device address byte :=
  actual_snapshot_address cfg profile trace located.snapshot
    (List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩) address byte resolved

theorem actual_storage_resolves {launches : List SequentialStage}
    (trace : SequentialTrace launches initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (byte : PhysicalByte) (storage : IsHistoryStorageByte byte) :
    (historyMemoryPlan.resolve trace located.stage byte).isSome := by
  rcases storage with ⟨buffer,allocationSame⟩ | parameter
  · cases byte with
    | mk raw offset=>
      change raw=allocation buffer at allocationSame
      subst raw
      rw [history_buffer_resolves trace located.stage buffer offset]
      rfl
  · cases byte with
    | mk raw offset=>
      change raw=3 at parameter
      subst raw
      rw [history_parameter_resolves trace located.stage offset located.snapshot
        (trace.locate_snapshot id located found)]
      rfl

/-- Actual reads/writes cannot disappear under the common resource mapping.
This uses each real event's original layout and actual source stage;no
correctOracle,noMixed,untainted,Post or per-launch Consistent filter is used. -/
theorem actual_history_covers (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    historyMemoryPlan.Covers trace := by
  intro id located operation byte value found record access
  rcases access with reading | writing
  · obtain ⟨access,_,address,_,resolved⟩:=reading
    exact actual_storage_resolves trace id located found byte
      (actual_history_storage cfg profile trace id located found address byte resolved)
  · obtain ⟨access,_,address,_,resolved⟩:=writing
    exact actual_storage_resolves trace id located found byte
      (actual_history_storage cfg profile trace id located found address byte resolved)

theorem history_storage_allocation_bound (byte : PhysicalByte) (storage : IsHistoryStorageByte byte) :
    byte.allocation<10 := by
  rcases storage with ⟨buffer,same⟩ | same
  · rw [same];exact allocation_lt_ten buffer
  · omega

theorem actual_storage_resolve_eq {launches : List SequentialStage}
    (trace : SequentialTrace launches initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (byte : PhysicalByte) (storage : IsHistoryStorageByte byte) :
    historyMemoryPlan.resolve trace located.stage byte=
      some ⟨if byte.allocation=3 then 10+located.stage else byte.allocation,byte.offset⟩ := by
  rcases storage with ⟨buffer,allocationSame⟩ | parameter
  · cases byte with
    | mk raw offset=>
      change raw=allocation buffer at allocationSame
      subst raw
      simpa only [ite_eq_right (allocation_not_parameter buffer)] using
        history_buffer_resolves trace located.stage buffer offset
  · cases byte with
    | mk raw offset=>
      change raw=3 at parameter
      subst raw
      simpa using history_parameter_resolves trace located.stage offset
        located.snapshot (trace.locate_snapshot id located found)

private theorem entry_parameter_of_address {kernel : KernelLaunch}
    (address : ByteAddress) (byte : PhysicalByte)
    (spaceEq : address.space=.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid)
    (resolved : kernel.memory.layout address=some byte) : kernel.entryParameterByte byte := by
  rcases address with ⟨space,offset⟩
  change space=.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid at spaceEq
  subst space
  exact ⟨offset,resolved⟩

theorem actual_history_parameter_allocation (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (byte : PhysicalByte) (parameter : located.snapshot.kernel.entryParameterByte byte) :
    byte.allocation=3 := by
  obtain ⟨offset,resolved⟩:=parameter
  have classified:=actual_history_address cfg profile trace id located found
    ⟨.kernelParam located.snapshot.launch.device located.snapshot.launch.grid,offset⟩ byte resolved
  rcases classified with ⟨_,same⟩ | ⟨impossible,_⟩
  · exact same
  · cases impossible

/-- Owner identity follows the actual source layout and actual launch. It is
independent of observed values,read-source choices and stage postconditions. -/
theorem actual_history_resource_owner (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    located.resourceOwner address byte=
      if byte.allocation=3 then .kernel located.snapshot.launch else .device cfg.arena.device := by
  classical
  rcases actual_history_address cfg profile trace id located found address byte resolved with
      ⟨space,parameter⟩ | ⟨space,global⟩
  · have entry:=entry_parameter_of_address address byte space resolved
    simp [SequentialLocatedEvent.resourceOwner,entry,parameter]
  · have notEntry : ¬located.snapshot.kernel.entryParameterByte byte := by
      intro entry
      exact global (actual_history_parameter_allocation cfg profile trace id located found byte entry)
    simp [SequentialLocatedEvent.resourceOwner,notEntry,global,space,MemorySpace.resourceOwner]

theorem actual_history_owner_in_launch (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    (located.resourceOwner address byte).inLaunch located.snapshot.kernel.geometry := by
  rw [actual_history_resource_owner cfg profile trace id located found address byte resolved]
  split_ifs
  · rfl
  · exact (actual_history_device cfg profile trace id located found).symm

theorem actual_history_parameter_alias_compatible (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    located.parameterAliasCompatible address byte := by
  intro parameter
  have allocationSame:=actual_history_parameter_allocation cfg profile trace id located found byte parameter
  rcases actual_history_address cfg profile trace id located found address byte resolved with
      ⟨space,_⟩ | ⟨_,global⟩
  · rw [space]
  · exact False.elim (global allocationSame)

theorem actual_history_owner_rules (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    historyMemoryPlan.OwnerRules trace := by
  constructor
  · intro id located address byte found used
    exact ⟨actual_history_owner_in_launch cfg profile trace id located found address byte used.1,
      actual_history_parameter_alias_compatible cfg profile trace id located found address byte used.1⟩
  · intro first last left right ax ay bx byByte physical hl hr lx ry px py
    have ls:=actual_history_storage cfg profile trace first left hl ax bx lx.1
    have rs:=actual_history_storage cfg profile trace last right hr ay byByte ry.1
    have ml:=actual_storage_resolve_eq trace first left hl bx ls
    have mr:=actual_storage_resolve_eq trace last right hr byByte rs
    have lphys : physical=⟨if bx.allocation=3 then 10+left.stage else bx.allocation,bx.offset⟩ :=
      Option.some.inj (px.symm.trans ml)
    have rphys : physical=⟨if byByte.allocation=3 then 10+right.stage else byByte.allocation,byByte.offset⟩ :=
      Option.some.inj (py.symm.trans mr)
    have allocations : (if bx.allocation=3 then 10+left.stage else bx.allocation)=
        (if byByte.allocation=3 then 10+right.stage else byByte.allocation) :=
      (congrArg PhysicalByte.allocation lphys).symm.trans (congrArg PhysicalByte.allocation rphys)
    rw [actual_history_resource_owner cfg profile trace first left hl ax bx lx.1,
      actual_history_resource_owner cfg profile trace last right hr ay byByte ry.1]
    by_cases lp : bx.allocation=3 <;> by_cases rp : byByte.allocation=3
    · simp only [ite_eq_left lp,ite_eq_left rp] at allocations ⊢
      have stageSame : left.stage=right.stage := by omega
      have leftSnapshot:=trace.locate_snapshot first left hl
      have rightSnapshot:=trace.locate_snapshot last right hr
      rw [stageSame] at leftSnapshot
      have snapshotSame : left.snapshot=right.snapshot := Option.some.inj (leftSnapshot.symm.trans rightSnapshot)
      exact congrArg (fun snapshot : SequentialSnapshot=>StorageResourceOwner.kernel snapshot.launch) snapshotSame
    · have bound:=history_storage_allocation_bound byByte rs
      simp only [ite_eq_left lp,ite_eq_right rp] at allocations
      omega
    · have bound:=history_storage_allocation_bound bx ls
      simp only [ite_eq_right lp,ite_eq_left rp] at allocations
      omega
    · simp only [ite_eq_right lp,ite_eq_right rp]

theorem actual_history_private_iff (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    (located.resourceOwner address byte).isPrivate=true ↔ byte.allocation=3 := by
  rw [actual_history_resource_owner cfg profile trace id located found address byte resolved]
  by_cases parameter : byte.allocation=3 <;> simp [parameter,StorageResourceOwner.isPrivate]

theorem actual_history_persistent_iff (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    (located.resourceOwner address byte).isPrivate=false ↔ byte.allocation≠3 := by
  rw [actual_history_resource_owner cfg profile trace id located found address byte resolved]
  by_cases parameter : byte.allocation=3 <;> simp [parameter,StorageResourceOwner.isPrivate]

theorem actual_history_private_births (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    historyMemoryPlan.PrivateBirths trace := by
  intro id located address byte physical found used privateByte mapped
  have parameter:=(actual_history_private_iff cfg profile trace id located found address byte used.1).mp privateByte
  have storage:=actual_history_storage cfg profile trace id located found address byte used.1
  have normal:=actual_storage_resolve_eq trace id located found byte storage
  simp only [ite_eq_left parameter] at normal
  have physicalSame : physical=⟨10+located.stage,byte.offset⟩ := Option.some.inj (mapped.symm.trans normal)
  subst physical
  refine ⟨⟨located.stage,some (located.stage+1),.launch located.stage 3⟩,
    history_parameter_lifetime located.stage,rfl,rfl,?_⟩
  simp only [parameter]

theorem actual_history_persistent_births (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    historyMemoryPlan.PersistentBirths trace := by
  intro id located address byte physical found used persistent mapped
  have notParameter:=(actual_history_persistent_iff cfg profile trace id located found address byte used.1).mp persistent
  have storage:=actual_history_storage cfg profile trace id located found address byte used.1
  have bounded:=history_storage_allocation_bound byte storage
  have normal : historyMemoryPlan.resolve trace located.stage byte=some byte := by
    simpa only [ite_eq_right notParameter] using actual_storage_resolve_eq trace id located found byte storage
  have physicalSame : physical=byte := Option.some.inj (mapped.symm.trans normal)
  subst physical
  refine ⟨⟨0,none,.incoming byte.allocation⟩,?_,rfl,rfl⟩
  simp [historyMemoryPlan,bounded,notParameter]

theorem actual_history_persistent_identities (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    historyMemoryPlan.PersistentIdentities trace := by
  intro first last left right address bx byByte px py hl hr lx ry lp rp mx my
  have leftPersistent:=(actual_history_persistent_iff cfg profile trace first left hl address bx lx.1).mp lp
  have rightPersistent:=(actual_history_persistent_iff cfg profile trace last right hr address byByte ry.1).mp rp
  have globalSpace : address.space=.global cfg.arena.device := by
    rcases actual_history_address cfg profile trace first left hl address bx lx.1 with
        ⟨_,parameter⟩ | ⟨space,_⟩
    · exact False.elim (leftPersistent parameter)
    · exact space
  rcases address with ⟨space,offset⟩
  change space=.global cfg.arena.device at globalSpace
  subst space
  have sourceLeft : cfg.arena.globalLayout ⟨.global cfg.arena.device,offset⟩=some bx :=
    (actual_history_global_layout cfg profile trace first left hl cfg.arena.device offset).symm.trans lx.1
  have sourceRight : cfg.arena.globalLayout ⟨.global cfg.arena.device,offset⟩=some byByte :=
    (actual_history_global_layout cfg profile trace last right hr cfg.arena.device offset).symm.trans ry.1
  have byteSame : bx=byByte := Option.some.inj (sourceLeft.symm.trans sourceRight)
  have leftStorage:=actual_history_storage cfg profile trace first left hl _ bx lx.1
  have rightStorage:=actual_history_storage cfg profile trace last right hr _ byByte ry.1
  have leftNormal : historyMemoryPlan.resolve trace left.stage bx=some bx := by
    simpa only [ite_eq_right leftPersistent] using actual_storage_resolve_eq trace first left hl bx leftStorage
  have rightNormal : historyMemoryPlan.resolve trace right.stage byByte=some byByte := by
    simpa only [ite_eq_right rightPersistent] using actual_storage_resolve_eq trace last right hr byByte rightStorage
  exact (Option.some.inj (mx.symm.trans leftNormal)).trans
    (byteSame.trans (Option.some.inj (my.symm.trans rightNormal)).symm)

/-- Actual entry objects of every snapshot use only its launch-private raw
allocation. This includes snapshots not selected by a memory event. -/
theorem actual_snapshot_parameter_allocation (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (member : snapshot∈trace.snapshots)
    (byte : PhysicalByte) (parameter : snapshot.kernel.entryParameterByte byte) :
    byte.allocation=3 := by
  obtain ⟨offset,resolved⟩:=parameter
  rcases actual_snapshot_address cfg profile trace snapshot member
      ⟨.kernelParam snapshot.launch.device snapshot.launch.grid,offset⟩ byte resolved with
      ⟨_,same⟩ | ⟨impossible,_⟩
  · exact same
  · cases impossible

/-- The real fixed-layout MoE handoffs imply normalized persistent framing.
No per-launch consistency,Oracle,output specification or strengthened Pre is
assumed. Fresh entry-parameter bytes remain private births. -/
theorem actual_history_input_framing (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (handoffs : trace.DirectHandoffs) : historyMemoryPlan.InputFraming trace := by
  intro id located address byte physical found used persistent mapped
  have notParameter:=(actual_history_persistent_iff cfg profile trace id located found address byte used.1).mp persistent
  have storage:=actual_history_storage cfg profile trace id located found address byte used.1
  obtain ⟨buffer,allocationSame⟩ : ∃ buffer : Buffer,byte.allocation=allocation buffer := by
    rcases storage with global | parameter
    · exact global
    · exact False.elim (notParameter parameter)
  have byteShape : byte=⟨allocation buffer,byte.offset⟩ := by
    cases byte with
    | mk allocation offset=>simp_all
  have resolvedAt (stage : Nat) : historyMemoryPlan.resolve trace stage byte=some byte := by
    conv_lhs=>rw [byteShape]
    conv_rhs=>rw [byteShape]
    exact history_buffer_resolves trace stage buffer byte.offset
  have physicalSame : physical=byte := Option.some.inj (mapped.symm.trans (resolvedAt located.stage))
  subst physical
  have spaceEq : address.space=.global cfg.arena.device := by
    rcases actual_history_address cfg profile trace id located found address byte used.1 with
        ⟨_,parameter⟩ | ⟨space,_⟩
    · exact False.elim (notParameter parameter)
    · exact space
  rcases address with ⟨space,offset⟩
  change space=.global cfg.arena.device at spaceEq
  subst space
  have snapshotFound:=trace.locate_snapshot id located found
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
  have notEntry : ¬located.snapshot.kernel.entryParameterByte byte := by
    intro entry
    exact notParameter (actual_snapshot_parameter_allocation cfg profile trace located.snapshot snapshotMember byte entry)
  cases stageEq : located.stage with
  | zero=>
    rw [stageEq] at snapshotFound
    have source : historyMemoryPlan.initialByte? trace byte=some (initial byte) := by
      conv_lhs=>rw [byteShape]
      conv_rhs=>rw [byteShape]
      exact history_buffer_W0 trace buffer byte.offset
    calc
      located.snapshot.kernel.initial byte=initial byte :=
        trace.first_global_input located.snapshot snapshotFound cfg.arena.device offset byte used.1 notEntry
      _=historyMemoryPlan.initialImage trace byte :=
        (historyMemoryPlan.initialImage_of_resolved_origin trace byte (initial byte) source).symm
      _=historyMemoryPlan.imageBefore trace 0 byte := rfl
  | succ previous=>
    rw [stageEq] at snapshotFound
    have bound:=(List.getElem?_eq_some_iff.mp snapshotFound).1
    have prevBound : previous<trace.snapshots.length := by omega
    let before:=trace.snapshots[previous]
    have beforeFound : trace.snapshots[previous]?=some before := List.getElem?_eq_getElem prevBound
    have beforeMember : before∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨previous,beforeFound⟩
    have beforeMapped : before.kernel.memory.layout ⟨.global cfg.arena.device,offset⟩=some byte := by
      rw [actual_snapshot_global_layout cfg profile trace before beforeMember]
      exact (actual_history_global_layout cfg profile trace id located found cfg.arena.device offset).symm.trans used.1
    calc
      located.snapshot.kernel.initial byte=before.observed.observed byte :=
        trace.adjacent_global_input previous before located.snapshot beforeFound snapshotFound
          cfg.arena.device offset byte beforeMapped used.1 notEntry handoffs
      _=before.observed.observe byte := (before.observed.observe_allocated cfg.arena.device offset byte beforeMapped).symm
      _=historyMemoryPlan.exportImage trace previous before (historyMemoryPlan.imageBefore trace previous) byte :=
        (historyMemoryPlan.exportImage_allocated history_plan_noncollapsing trace previous before
          (historyMemoryPlan.imageBefore trace previous) cfg.arena.device offset byte byte beforeMapped (resolvedAt previous)).symm
      _=historyMemoryPlan.imageBefore trace (previous+1) byte :=
        congrFun (historyMemoryPlan.imageBefore_succ trace previous before beforeFound).symm byte

/-- Complete source admission for the actual three-stage MoE trace and real
nine-buffer arena. This is not a common rf/co/sc witness or a correctness
certificate;all twenty-two shared memory obligations remain separate. -/
theorem actual_history_source_admitted (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (handoffs : trace.DirectHandoffs) : historyMemoryPlan.SourceAdmitted trace :=
  ⟨history_plan_noncollapsing,actual_history_covers cfg profile trace,
    actual_history_owner_rules cfg profile trace,actual_history_private_births cfg profile trace,
    actual_history_persistent_births cfg profile trace,actual_history_persistent_identities cfg profile trace,
    actual_history_input_framing cfg profile trace handoffs⟩

/-- Instruction,geometry and address-window admission of every actual MoE
snapshot follows from the original configuration and literal stage code.
No local Consistent or semantic Post is required. -/
theorem actual_snapshot_admitted (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (snapshotMember : snapshot∈trace.snapshots) :
    KernelAdmitted snapshot.kernel := by
  obtain ⟨stage,member,program,geometry,memory⟩:=trace.snapshot_stage_data snapshot snapshotMember
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  refine ⟨?_,?_,?_⟩
  · rw [geometry]
    rcases member with rfl | rfl | rfl
    · exact valid.routingGeometry
    · exact valid.expertGeometry
    · exact valid.combineGeometry
  · rw [program]
    rcases member with rfl | rfl | rfl
    · exact MoERouting.program_admitted
    · exact MoEExperts.program_admitted
    · exact MoECombine.program_admitted
  · rw [memory]
    rcases member with rfl | rfl | rfl
    · intro thread space address first second ha hb
      simp [routing,routingStage,MoERouting.memory,AddressModel.matchingWindows] at ha
    · intro thread space address first second ha hb
      simp [experts,expertStage,MoEExperts.memory,AddressModel.matchingWindows] at ha
    · intro thread space address first second ha hb
      simp [combine,combineStage,MoECombine.memory,AddressModel.matchingWindows] at ha

/-- Actual fixed-layout MoE histories enter the SAME public unified context.
This certifies only source/capability admission;ComponentConsistent and all
shared relation obligations are deliberately not inferred here. -/
theorem actual_history_admitted (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (handoffs : trace.DirectHandoffs) :
    (ExecutionContext.stream trace historyMemoryPlan).Admitted :=
  ⟨(actual_sequential_plan cfg profile valid).control_plan,
    actual_snapshot_admitted cfg profile valid trace,
    actual_history_source_admitted cfg profile trace handoffs,
    trace.terminalAligned_of_directHandoffs handoffs⟩

#print axioms actual_snapshot_admitted
#print axioms actual_history_admitted
#print axioms actual_history_input_framing
#print axioms actual_history_source_admitted
#print axioms actual_history_private_births
#print axioms actual_history_persistent_births
#print axioms actual_history_persistent_identities
#print axioms actual_history_resource_owner
#print axioms actual_history_owner_in_launch
#print axioms actual_history_parameter_alias_compatible
#print axioms actual_history_owner_rules
#print axioms actual_history_global_layout
#print axioms actual_history_device
#print axioms actual_history_address
#print axioms actual_history_storage
#print axioms actual_storage_resolves
#print axioms actual_history_covers
end MoEPipeline
