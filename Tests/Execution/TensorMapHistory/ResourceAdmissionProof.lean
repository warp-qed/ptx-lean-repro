import Tests.Execution.TensorMapHistory.ResourceOwnerProof
import Common.Proof.Composition.SequentialMemoryAdmissionRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_private_births (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.PrivateBirths (history profile first second) := by
  intro id located address byte physical found used privateByte mapped
  have physicalSame:=resolve_identity profile first second located.stage byte physical mapped
  subst physical
  rw [actual_resource_owner profile first second id located found address byte used.1] at privateByte
  have privateAllocation:=(owner_private_iff byte.allocation).mp privateByte
  obtain ⟨grid,stage,_,_,classes⟩:=located_address_class profile first second id located found address byte used.1
  refine ⟨⟨located.stage,some (located.stage+1),.launch located.stage byte.allocation⟩,?_,rfl,rfl,rfl⟩
  rcases classes with ⟨_,global⟩ | ⟨_,parameter,_,_⟩ | ⟨_,shared,_,_⟩
  · omega
  · fin_cases grid <;> simp [memoryPlan,allocationLifetime,parameter,stage]
  · fin_cases grid <;> simp [memoryPlan,allocationLifetime,shared,stage]

theorem actual_persistent_births (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.PersistentBirths (history profile first second) := by
  intro id located address byte physical found used persistent mapped
  have physicalSame:=resolve_identity profile first second located.stage byte physical mapped
  subst physical
  rw [actual_resource_owner profile first second id located found address byte used.1] at persistent
  have global:=(owner_persistent_iff byte.allocation).mp persistent
  refine ⟨⟨0,none,.incoming byte.allocation⟩,?_,rfl,rfl⟩
  simp [memoryPlan,allocationLifetime,global]

theorem snapshot_global_layout (profile : MachineProfile) (first second : BitVec 64)
    (snapshot : SequentialSnapshot) (member : snapshot∈(history profile first second).snapshots)
    (device : Nat) (offset : BitVec 64) :
    snapshot.kernel.memory.layout ⟨.global device,offset⟩=(memory 0).layout ⟨.global device,offset⟩ := by
  rw [actual_snapshots] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> cases device <;> rfl

theorem located_global_layout (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (device : Nat) (offset : BitVec 64) :
    located.layout ⟨.global device,offset⟩=(memory 0).layout ⟨.global device,offset⟩ :=
  snapshot_global_layout profile first second located.snapshot
    (List.mem_iff_getElem?.mpr ⟨located.stage,(history profile first second).locate_snapshot id located found⟩)
    device offset

theorem persistent_address_space (profile : MachineProfile) (first second : BitVec 64)
    (id : Nat) (located : SequentialLocatedEvent)
    (found : (history profile first second).locate id=some located)
    (address : ByteAddress) (byte : PhysicalByte) (resolved : located.layout address=some byte)
    (persistent : (located.resourceOwner address byte).isPrivate=false) :
    address.space=.global 0 ∧ byte.allocation<3 := by
  rw [actual_resource_owner profile first second id located found address byte resolved] at persistent
  have global:=(owner_persistent_iff byte.allocation).mp persistent
  obtain ⟨grid,_,_,_,classes⟩:=located_address_class profile first second id located found address byte resolved
  rcases classes with ⟨space,_⟩ | ⟨_,parameter,_,_⟩ | ⟨_,shared,_,_⟩
  · exact ⟨space,global⟩
  · omega
  · omega

theorem actual_persistent_identities (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.PersistentIdentities (history profile first second) := by
  intro firstId lastId left right address bx byByte px py leftFound rightFound leftUsed rightUsed leftPersistent rightPersistent leftMap rightMap
  have space:=(persistent_address_space profile first second firstId left leftFound address bx leftUsed.1 leftPersistent).1
  rcases address with ⟨original,offset⟩
  change original=.global 0 at space
  subst original
  have leftLayout:=located_global_layout profile first second firstId left leftFound 0 offset
  have rightLayout:=located_global_layout profile first second lastId right rightFound 0 offset
  have same : bx=byByte:=Option.some.inj
    ((leftUsed.1.symm.trans leftLayout).trans (rightLayout.symm.trans rightUsed.1))
  exact (resolve_identity profile first second left.stage bx px leftMap).trans
    (same.trans (resolve_identity profile first second right.stage byByte py rightMap).symm)

/-- Framing follows the real common history's host input and actual observed
handoff. It does not replace output with Post or reset the persistent W0. -/
theorem actual_input_framing (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.InputFraming (history profile first second) := by
  let trace:=history profile first second
  intro id located address byte physical found used persistent mapped
  have physicalSame:=resolve_identity profile first second located.stage byte physical mapped
  subst physical
  obtain ⟨space,global⟩:=persistent_address_space profile first second id located found address byte used.1 persistent
  have resolvedAt : ∀ stage,memoryPlan.resolve trace stage byte=some byte:=
    fun stage=>persistent_resolution profile first second stage byte global
  have notEntry : ¬located.snapshot.kernel.entryParameterByte byte:=by
    intro entry
    obtain ⟨grid,_,mem,geo⟩:=located_metadata profile first second id located found
    have parameter:=parameter_allocation grid.val mem geo byte entry
    omega
  rcases address with ⟨original,offset⟩
  change original=.global 0 at space
  subst original
  have snapshotFound:=trace.locate_snapshot id located found
  cases stage : located.stage with
  | zero=>
    rw [stage] at snapshotFound
    calc
      located.snapshot.kernel.initial byte=inputImage first second byte:=
        trace.first_global_input located.snapshot snapshotFound 0 offset byte used.1 notEntry
      _=memoryPlan.initialImage trace byte:=(persistent_W0 profile first second byte global).symm
      _=memoryPlan.imageBefore trace 0 byte:=rfl
  | succ previous=>
    rw [stage] at snapshotFound
    have bound:=(List.getElem?_eq_some_iff.mp snapshotFound).1
    have prevBound : previous<trace.snapshots.length:=by omega
    let before:=trace.snapshots[previous]
    have beforeFound : trace.snapshots[previous]?=some before:=List.getElem?_eq_getElem prevBound
    have beforeMember : before∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨previous,beforeFound⟩
    have beforeMapped : before.kernel.memory.layout ⟨.global 0,offset⟩=some byte:=
      (snapshot_global_layout profile first second before beforeMember 0 offset).trans
        ((located_global_layout profile first second id located found 0 offset).symm.trans used.1)
    calc
      located.snapshot.kernel.initial byte=before.observed.observed byte:=
        trace.adjacent_global_input previous before located.snapshot beforeFound snapshotFound
          0 offset byte beforeMapped used.1 notEntry (history_actual_handoffs profile first second)
      _=before.observed.observe byte:=(before.observed.observe_allocated 0 offset byte beforeMapped).symm
      _=memoryPlan.exportImage trace previous before (memoryPlan.imageBefore trace previous) byte:=
        (memoryPlan.exportImage_allocated memory_plan_noncollapsing trace previous before
          (memoryPlan.imageBefore trace previous) 0 offset byte byte beforeMapped (resolvedAt previous)).symm
      _=memoryPlan.imageBefore trace (previous+1) byte:=
        congrFun (memoryPlan.imageBefore_succ trace previous before beforeFound).symm byte

theorem actual_source_admitted (profile : MachineProfile) (first second : BitVec 64) :
    memoryPlan.SourceAdmitted (history profile first second) :=
  ⟨memory_plan_noncollapsing,actual_history_covers profile first second,
    actual_owner_rules profile first second,actual_private_births profile first second,
    actual_persistent_births profile first second,actual_persistent_identities profile first second,
    actual_input_framing profile first second⟩

theorem actual_terminal_aligned (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).TerminalAligned :=
  (history profile first second).terminalAligned_of_directHandoffs (history_actual_handoffs profile first second)

theorem actual_snapshots_admitted (profile : MachineProfile) (first second : BitVec 64) :
    ∀ snapshot∈(history profile first second).snapshots,KernelAdmitted snapshot.kernel := by
  intro snapshot member
  rw [actual_snapshots] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact producer_admitted profile _
  · exact consumer_admitted profile _

#print axioms actual_input_framing
#print axioms actual_source_admitted
#print axioms actual_terminal_aligned
end PTX.Model.Tests.TensorMapHistory
