import Tests.Execution.TensorMapHistory.ResourceLayoutProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- Owner labels of the actual allocation plan. This is a proof-side normal
form of resourceOwner, not another allocator or ownership acceptance rule. -/
def storageOwner (allocation : Nat) : StorageResourceOwner :=
  if allocation<3 then .device 0
  else if allocation=3 then .kernel (geometry 0).launch
  else if allocation=5 then .kernel (geometry 1).launch
  else if allocation=4 then .cta (thread 0).cta else .cta (thread 1).cta

theorem storage_owner_parameter (grid : Fin 2) :
    storageOwner (3+2*grid.val)=.kernel (geometry grid.val).launch := by
  fin_cases grid <;> rfl

theorem storage_owner_shared (grid : Fin 2) :
    storageOwner (4+2*grid.val)=.cta (thread grid.val).cta := by
  fin_cases grid <;> rfl

theorem parameter_allocation {kernel : KernelLaunch} (grid : Nat)
    (mem : kernel.memory=memory grid) (geo : kernel.geometry=geometry grid)
    (byte : PhysicalByte) (entry : kernel.entryParameterByte byte) : byte.allocation=3+2*grid := by
  obtain ⟨offset,resolved⟩:=entry
  rw [mem,geo] at resolved
  rcases memory_address_class grid ⟨.kernelParam 0 grid,offset⟩ byte resolved with
    ⟨impossible,_⟩ | ⟨_,allocation,_⟩ | ⟨impossible,_⟩
  · cases impossible
  · exact allocation
  · cases impossible

theorem parameter_entry_of_address {kernel : KernelLaunch}
    (address : ByteAddress) (byte : PhysicalByte)
    (space : address.space=.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid)
    (resolved : kernel.memory.layout address=some byte) : kernel.entryParameterByte byte := by
  rcases address with ⟨original,offset⟩
  change original=.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid at space
  subst original
  exact ⟨offset,resolved⟩

theorem actual_resource_owner (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    located.resourceOwner address byte=storageOwner byte.allocation := by
  obtain ⟨grid,_,mem,geo,classes⟩:=located_address_class profile first second id located found address byte resolved
  rcases classes with ⟨space,global⟩ | ⟨space,parameter,_,_⟩ | ⟨space,shared,_,_⟩
  · have notEntry : ¬located.snapshot.kernel.entryParameterByte byte:=by
      intro entry
      have allocation:=parameter_allocation grid.val mem geo byte entry
      omega
    simp [SequentialLocatedEvent.resourceOwner,notEntry,space,MemorySpace.resourceOwner,storageOwner,global]
  · have entry : located.snapshot.kernel.entryParameterByte byte:=by
      apply parameter_entry_of_address address byte _ resolved
      rw [space,geo]
      rfl
    simp only [SequentialLocatedEvent.resourceOwner,if_pos entry,parameter]
    rw [storage_owner_parameter grid]
    simp only [SequentialSnapshot.launch,geo]
  · have notEntry : ¬located.snapshot.kernel.entryParameterByte byte:=by
      intro entry
      have allocation:=parameter_allocation grid.val mem geo byte entry
      omega
    simp only [SequentialLocatedEvent.resourceOwner,if_neg notEntry,space,MemorySpace.resourceOwner,shared]
    rw [storage_owner_shared grid]

theorem actual_owner_in_launch (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    (located.resourceOwner address byte).inLaunch located.snapshot.kernel.geometry := by
  rw [actual_resource_owner profile first second id located found address byte resolved]
  obtain ⟨grid,_,_,geo,classes⟩:=located_address_class profile first second id located found address byte resolved
  rw [geo]
  rcases classes with ⟨_,global⟩ | ⟨_,parameter,_,_⟩ | ⟨_,shared,_,_⟩
  · simp [storageOwner,global,StorageResourceOwner.inLaunch,geometry]
  · rw [parameter,storage_owner_parameter grid]
    rfl
  · rw [shared,storage_owner_shared grid]
    refine ⟨thread grid.val,?_,rfl⟩
    exact List.mem_map.mpr ⟨coord grid.val,LaunchGeometry.threadCoord_mem _ _,rfl⟩

theorem actual_parameter_alias_compatible (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte) :
    located.parameterAliasCompatible address byte := by
  intro entry
  obtain ⟨grid,_,mem,geo,classes⟩:=located_address_class profile first second id located found address byte resolved
  have allocation:=parameter_allocation grid.val mem geo byte entry
  rcases classes with ⟨_,global⟩ | ⟨space,_,_,_⟩ | ⟨_,shared,_,_⟩
  · omega
  · rw [space]
    change (LaunchId.mk 0 grid.val)=located.snapshot.kernel.geometry.launch
    rw [geo]
    rfl
  · omega

theorem actual_owner_rules (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.OwnerRules (history profile first second) := by
  constructor
  · intro id located address byte found used
    exact ⟨actual_owner_in_launch profile first second id located found address byte used.1,
      actual_parameter_alias_compatible profile first second id located found address byte used.1⟩
  · intro firstId lastId left right ax ay bx byByte physical leftFound rightFound leftUsed rightUsed leftMap rightMap
    have same : bx=byByte:=(resolve_identity profile first second left.stage bx physical leftMap).symm.trans
      (resolve_identity profile first second right.stage byByte physical rightMap)
    rw [actual_resource_owner profile first second firstId left leftFound ax bx leftUsed.1,
      actual_resource_owner profile first second lastId right rightFound ay byByte rightUsed.1,same]

theorem owner_private_iff (allocation : Nat) : (storageOwner allocation).isPrivate=true ↔ 3≤allocation := by
  unfold storageOwner
  split_ifs <;> simp [StorageResourceOwner.isPrivate] <;> omega

theorem owner_persistent_iff (allocation : Nat) : (storageOwner allocation).isPrivate=false ↔ allocation<3 := by
  unfold storageOwner
  split_ifs <;> simp [StorageResourceOwner.isPrivate] <;> omega

#print axioms actual_resource_owner
#print axioms actual_owner_rules
end PTX.Model.Tests.TensorMapHistory
