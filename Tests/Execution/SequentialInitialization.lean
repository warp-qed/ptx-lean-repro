import Common.Proof.Composition.SequentialMemoryGraphRules

namespace PTX.Model.Tests.SequentialInitialization

/-- Actual raw interpreted candidates,not an assertion of Consistent/Complete.
These regressions isolate initialization and allocation realization;in
particular the deliberately unconstrained observer cannot define a new W0. -/
def geometry (grid : Nat) : LaunchGeometry :=
  ⟨⟨0,grid⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩

def originalLayout (grid : Nat) : Layout := fun address=>
  if address=⟨.kernelParam 0 grid,0⟩ ∨ address=⟨.global 0,4096⟩ then some ⟨7,0⟩
  else if address=⟨.global 0,8192⟩ then some ⟨8,0⟩ else none

def memory (grid : Nat) (value : BitVec 8) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[]⟩,originalLayout grid,
    EntryParameters.imageOfBytes (geometry grid).launch 1 (fun _=>.bits value)⟩

def stage (grid : Nat) (value : BitVec 8) : SequentialStage :=
  ⟨[⟨none,.load ⟨.unsigned .w8,.param,⟨.weak,none,.generic⟩,0,
      ⟨.immediate (.bits 64 0),0⟩⟩⟩,⟨none,.scalar .exit⟩],geometry grid,
    {signedDivisionRounding:=.towardZero},memory grid value,fun _=>.bits value⟩

def initial : InitialMemory := fun _=>.bits 3

def sites : List GlobalObservationSite :=
  [⟨⟨.global 0,4096⟩,⟨7,0⟩⟩,⟨⟨.global 0,8192⟩,⟨8,0⟩⟩]

def domain (grid : Nat) : GlobalObservationDomain (originalLayout grid) where
  sites:=sites
  global:=by
    intro site member
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact ⟨0,rfl⟩
  resolved:=by
    intro site member
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> simp [originalLayout]
  unique:=by decide
  covers:=by
    intro device offset physical found
    unfold originalLayout at found
    split at found
    · cases Option.some.inj found;simp [sites]
    · split at found
      · cases Option.some.inj found;simp [sites]
      · cases found

noncomputable def candidate (grid : Nat) (value : BitVec 8) (incoming : InitialMemory) :
    ObservedExecution ((stage grid value).launch incoming) :=
  {execution:={oracle:=fun _ _=>.scalar (.bits 32 99),steps:=fun _=>2},
   domain:=domain grid,
   observed:=fun byte=>if byte.allocation=8 then .bits 44 else .bits value}

noncomputable def first := candidate 0 7 initial
noncomputable def second := candidate 1 11 first.observe

noncomputable def trace : SequentialTrace [stage 0 7,stage 1 11] initial second.observe :=
  .cons first (.cons second (.nil second.observe))

def allocations : Nat → Option SequentialAllocationLifetime
  | 70=>some ⟨0,some 1,.launch 0 7⟩
  | 71=>some ⟨1,some 2,.launch 1 7⟩
  | 80=>some ⟨0,none,.incoming 8⟩
  | 90=>some ⟨3,none,.launch 3 7⟩
  | _=>none

def localAllocation (stage allocation : Nat) : Option Nat :=
  if stage=0 ∧ allocation=7 then some 70
  else if stage=1 ∧ allocation=7 then some 71
  else if allocation=8 then some 80
  else if stage=1 ∧ allocation=9 then some 70
  else if stage=3 ∧ allocation=7 then some 90 else none

def plan : SequentialMemoryPlan := ⟨allocations,localAllocation⟩

theorem actual_first_parameter_initial :
    ((stage 0 7).launch initial).initial ⟨7,0⟩=.bits 7 := by
  exact (stage 0 7).input_parameter initial ⟨7,0⟩ ⟨0,by simp [stage,memory,geometry,originalLayout]⟩

theorem actual_second_parameter_initial :
    ((stage 1 11).launch first.observe).initial ⟨7,0⟩=.bits 11 := by
  exact (stage 1 11).input_parameter first.observe ⟨7,0⟩ ⟨0,by simp [stage,memory,geometry,originalLayout]⟩

theorem first_private_W0 : plan.initialByte? trace ⟨70,0⟩=some (.bits 7) := by
  rw [SequentialMemoryPlan.initialByte_launch plan trace 70 ⟨0,some 1,.launch 0 7⟩ 0 7 0
    rfl rfl rfl rfl ⟨(stage 0 7).launch initial,first⟩ rfl]
  exact congrArg some actual_first_parameter_initial

theorem successor_private_W0 : plan.initialByte? trace ⟨71,0⟩=some (.bits 11) := by
  rw [SequentialMemoryPlan.initialByte_launch plan trace 71 ⟨1,some 2,.launch 1 7⟩ 1 7 0
    rfl rfl rfl rfl ⟨(stage 1 11).launch first.observe,second⟩ rfl]
  exact congrArg some actual_second_parameter_initial

/-- The same original allocation number is not the same private lifetime.
No ordinary writes were fabricated to initialize these two resources. -/
theorem private_initializations_coexist_in_common_pool :
    plan.initialImage trace ⟨70,0⟩=.bits 7 ∧
    plan.initialImage trace ⟨71,0⟩=.bits 11 :=
  ⟨plan.initialImage_of_resolved_origin trace _ _ first_private_W0,
    plan.initialImage_of_resolved_origin trace _ _ successor_private_W0⟩

/-- Later observer values remain candidates,not replacements for historical
initialization. Same raw number8 binds the one persistent lifetime80. -/
theorem persistent_W0_is_not_latest_observer :
    plan.initialByte? trace ⟨80,0⟩=some (.bits 3) :=
  plan.initialByte_incoming trace 80 ⟨0,none,.incoming 8⟩ 8 0 rfl rfl rfl

theorem stale_private_lifetime_rejected : plan.resolve trace 1 ⟨9,0⟩=none := by
  simp [SequentialMemoryPlan.resolve,plan,localAllocation,allocations,
    SequentialAllocationLifetime.activeAt,bind,Option.bind]

theorem missing_birth_snapshot_rejected : plan.initialByte? trace ⟨90,0⟩=none := by
  simp [SequentialMemoryPlan.initialByte?,plan,allocations,localAllocation,trace,
    SequentialTrace.snapshots,bind,Option.bind]

theorem actual_predecessor_observer : first.observe ⟨8,0⟩=.bits 44 := by
  have allocated : ((stage 0 7).launch initial).memory.layout ⟨.global 0,8192⟩=some ⟨8,0⟩ := by
    simp [stage,SequentialStage.launch,memory,originalLayout]
  rw [first.observe_allocated 0 8192 ⟨8,0⟩ allocated]
  rfl

/-- Boundary check:if a raw candidate reads44 from initial at the persistent
byte whose real W0 is3,the unchanged common ValueAgreement rejects it under
its original applicability/untainted guards. This is not an Allowed witness. -/
theorem latest_snapshot_cannot_fake_initial_source
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat)
    (laws : (plan.graph trace rf co sc).toByteGraph.MemoryAxioms
      (plan.graph trace rf co sc).po cause)
    (noMixed : (plan.graph trace rf co sc).toByteGraph.noMixedSizeRace
      (plan.graph trace rf co sc).po cause)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (reading : (plan.graph trace rf co sc).toByteGraph.reads id ⟨80,0⟩ (.bits 44))
    (untainted : ¬(plan.graph trace rf co sc).toByteGraph.tainted
      (plan.graph trace rf co sc).po cause id ⟨80,0⟩)
    (selected : rf ⟨80,0⟩ .initial id) : False := by
  have actual:=plan.selected_initial_source_value trace rf co sc cause laws noMixed
    id located found ⟨80,0⟩ (.bits 44) reading untainted selected
  rw [persistent_W0_is_not_latest_observer] at actual
  cases actual

#print axioms actual_predecessor_observer
#print axioms latest_snapshot_cannot_fake_initial_source

#print axioms actual_second_parameter_initial
#print axioms private_initializations_coexist_in_common_pool
#print axioms persistent_W0_is_not_latest_observer
#print axioms stale_private_lifetime_rejected
#print axioms missing_birth_snapshot_rejected
end PTX.Model.Tests.SequentialInitialization
