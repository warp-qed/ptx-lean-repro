import Common.PTX.Composition.SequentialMemory

namespace PTX.Model.SequentialMemoryPlan
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {stages : List SequentialStage} {incoming final : InitialMemory}

/-- Birth images are taken from the actual interpreted snapshot, not a
postcondition, a preferred Oracle or a replacement memory operation. -/
theorem initialByte_launch (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (identity : Nat)
    (lifetime : SequentialAllocationLifetime) (stage original offset : Nat)
    (allocation : plan.allocations identity=some lifetime)
    (source : lifetime.source=.launch stage original) (birth : lifetime.birth=stage)
    (binding : plan.localAllocation stage original=some identity)
    (snapshot : SequentialSnapshot) (found : trace.snapshots[stage]?=some snapshot) :
    plan.initialByte? trace ⟨identity,offset⟩=
      some (snapshot.kernel.initial ⟨original,offset⟩) := by
  simp [initialByte?,allocation,source,birth,binding,found]

theorem initialByte_incoming (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (identity : Nat)
    (lifetime : SequentialAllocationLifetime) (original offset : Nat)
    (allocation : plan.allocations identity=some lifetime)
    (source : lifetime.source=.incoming original) (birth : lifetime.birth=0) :
    plan.initialByte? trace ⟨identity,offset⟩=some (incoming ⟨original,offset⟩) := by
  simp [initialByte?,allocation,source,birth]

theorem initialImage_of_resolved_origin (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (byte : PhysicalByte)
    (value : SymbolicByte) (origin : plan.initialByte? trace byte=some value) :
    plan.initialImage trace byte=value := by
  simp only [initialImage,origin,Option.getD_some]

/-- Every resolved byte has one valid lifetime, is alive at the use and has
an actual initial value; a missing origin cannot disappear into getD. -/
theorem resolve_spec (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (localByte physical : PhysicalByte) :
    plan.resolve trace stage localByte=some physical ↔
      ∃ lifetime,plan.localAllocation stage localByte.allocation=some physical.allocation ∧
        plan.allocations physical.allocation=some lifetime ∧ lifetime.activeAt stage ∧
        physical.offset=localByte.offset ∧ (plan.initialByte? trace physical).isSome := by
  simp only [resolve,bind,Option.bind,pure]
  cases bound : plan.localAllocation stage localByte.allocation with
  | none=>simp [bound]
  | some identity=>
    cases allocation : plan.allocations identity with
    | none=>
      simp only [allocation]
      constructor
      · intro impossible;cases impossible
      · rintro ⟨other,binding,found,alive,offset,initialized⟩
        have id : identity=physical.allocation:=Option.some.inj binding
        rw [←id,allocation] at found
        cases found
    | some lifetime=>
      by_cases active : lifetime.activeAt stage
      · by_cases origin : (plan.initialByte? trace ⟨identity,localByte.offset⟩).isSome
        · simp only [bound,allocation,if_pos active,if_pos origin]
          constructor
          · intro same
            cases Option.some.inj same
            exact ⟨lifetime,rfl,allocation,active,rfl,origin⟩
          · rintro ⟨other,binding,found,alive,offset,initialized⟩
            have id : identity=physical.allocation:=Option.some.inj binding
            apply congrArg some
            cases physical
            simp_all
        · simp only [bound,allocation,if_pos active,if_neg origin]
          constructor
          · intro impossible;cases impossible
          · rintro ⟨other,binding,found,alive,offset,initialized⟩
            have id : identity=physical.allocation:=Option.some.inj binding
            have same : physical=⟨identity,localByte.offset⟩ := by
              cases physical;simp_all
            subst physical
            exact False.elim (origin initialized)
      · simp only [bound,allocation,if_neg active]
        constructor
        · intro impossible;cases impossible
        · rintro ⟨other,binding,found,alive,offset,initialized⟩
          have id : identity=physical.allocation:=Option.some.inj binding
          rw [←id,allocation] at found
          cases Option.some.inj found
          exact False.elim (active alive)

theorem resolve_injective (plan : SequentialMemoryPlan)
    (noncollapsing : plan.NonCollapsing)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (first last physical : PhysicalByte)
    (left : plan.resolve trace stage first=some physical)
    (right : plan.resolve trace stage last=some physical) : first=last := by
  obtain ⟨_,left,_,_,loffset,_⟩:=(resolve_spec plan trace stage first physical).mp left
  obtain ⟨_,right,_,_,roffset,_⟩:=(resolve_spec plan trace stage last physical).mp right
  have allocation:=noncollapsing stage first.allocation last.allocation physical.allocation left right
  cases first;cases last;simp_all

theorem resolve_rejects_missing_initialization (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (localByte physical : PhysicalByte)
    (missing : plan.initialByte? trace physical=none) :
    plan.resolve trace stage localByte≠some physical := by
  intro found
  have origin:=((resolve_spec plan trace stage localByte physical).mp found).choose_spec.2.2.2.2
  simp [missing] at origin

theorem layout_spec (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (original : Layout) (address : ByteAddress) (physical : PhysicalByte) :
    plan.layout trace stage original address=some physical ↔
      ∃ localByte,original address=some localByte ∧
        plan.resolve trace stage localByte=some physical := by
  simp only [layout,Option.bind_eq_some_iff]

/-- Relabeling a physical allocation does not alter virtual footprints,
payload bytes, event identity, participant, proxy or instruction clock. -/
theorem access_physical_iff {Byte : Type} (access : MemoryAccess Byte)
    (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (stage : Nat) (original : Layout) (physical : PhysicalByte) (value : Byte) :
    access.atPhysical (plan.layout trace stage original) physical value ↔
      ∃ localByte,plan.resolve trace stage localByte=some physical ∧
        access.atPhysical original localByte value := by
  constructor
  · rintro ⟨address,payload,mapped⟩
    obtain ⟨localByte,originalMapped,resolved⟩:=(layout_spec plan trace stage original address physical).mp mapped
    exact ⟨localByte,resolved,address,payload,originalMapped⟩
  · rintro ⟨localByte,resolved,address,payload,mapped⟩
    exact ⟨address,payload,(layout_spec plan trace stage original address physical).mpr
      ⟨localByte,mapped,resolved⟩⟩

theorem singleLaunch_noncollapsing : singleLaunch.NonCollapsing := by
  intro stage first last identity left right
  by_cases zero : stage=0
  · simp only [singleLaunch,if_pos zero,Option.some.injEq] at left right
    exact left.trans right.symm
  · simp only [singleLaunch,if_neg zero] at left
    cases left

theorem initialByte_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch incoming)) (byte : PhysicalByte) :
    singleLaunch.initialByte? (.cons head (.nil head.observe)) byte=
      some ((stage.launch incoming).initial byte) := by
  cases byte with
  | mk allocation offset=>
    exact initialByte_launch singleLaunch _ allocation ⟨0,none,.launch 0 allocation⟩
      0 allocation offset rfl rfl rfl rfl ⟨stage.launch incoming,head⟩ rfl

theorem initialImage_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch incoming)) :
    singleLaunch.initialImage (.cons head (.nil head.observe))=(stage.launch incoming).initial := by
  funext byte
  exact initialImage_of_resolved_origin singleLaunch _ byte _ (initialByte_singleton head byte)

theorem resolve_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch incoming)) (byte : PhysicalByte) :
    singleLaunch.resolve (.cons head (.nil head.observe)) 0 byte=some byte := by
  cases byte with
  | mk allocation offset=>
    change (if (singleLaunch.initialByte? (.cons head (.nil head.observe))
      ⟨allocation,offset⟩).isSome then some (⟨allocation,offset⟩ : PhysicalByte) else none)=some (⟨allocation,offset⟩ : PhysicalByte)
    rw [initialByte_singleton]
    rfl

theorem layout_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch incoming)) (original : Layout) :
    singleLaunch.layout (.cons head (.nil head.observe)) 0 original=original := by
  funext address
  unfold layout
  cases found : original address with
  | none=>rfl
  | some byte=>exact resolve_singleton head byte

#print axioms singleLaunch_noncollapsing
#print axioms initialImage_singleton
#print axioms layout_singleton

#print axioms initialByte_launch
#print axioms resolve_spec
#print axioms resolve_injective
#print axioms resolve_rejects_missing_initialization
#print axioms access_physical_iff
end PTX.Model.SequentialMemoryPlan
