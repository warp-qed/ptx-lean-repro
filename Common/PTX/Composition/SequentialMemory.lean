import Common.PTX.Composition.SequentialTraceIndexRules

namespace PTX.Model

/-- An allocation's one hypothetical initial write comes either from the
stream's actual incoming host image, or from one actual launch image at the
birth of a new allocation lifetime. It never denotes an ordinary PTX store. -/
inductive SequentialInitializationSource where
  | incoming (allocation : Nat)
  | launch (stage allocation : Nat)
  deriving DecidableEq, Repr

/-- Stable identity is the key in SequentialMemoryPlan.allocations. Reuse of a
numeric address must use another identity when it denotes another lifetime. -/
structure SequentialAllocationLifetime where
  birth : Nat
  endExclusive : Option Nat
  source : SequentialInitializationSource
  deriving DecidableEq, Repr

def SequentialAllocationLifetime.activeAt (lifetime : SequentialAllocationLifetime)
    (stage : Nat) : Prop :=
  lifetime.birth ≤ stage ∧ match lifetime.endExclusive with
    | none=>True
    | some last=>stage<last

instance (lifetime : SequentialAllocationLifetime) (stage : Nat) :
    Decidable (lifetime.activeAt stage) := by
  unfold SequentialAllocationLifetime.activeAt
  cases lifetime.endExclusive <;> infer_instance

/-- Resource metadata for a shared history, not an alternate execution or
consistency model. Local allocation numbers belong to each original launch;
common identities identify actual allocation lifetimes across launches.
Validation against allocator/state-space ownership remains an admission
obligation; this data alone is not a Consistent certificate. -/
structure SequentialMemoryPlan where
  allocations : Nat → Option SequentialAllocationLifetime
  localAllocation : Nat → Nat → Option Nat

namespace SequentialMemoryPlan

/-- The unchanged standalone launch is the identity allocation realization:
all its physical bytes have their original launch initial values. This bridge
requires no new Pre,preferred Oracle,or initialization equality assumption. -/
def singleLaunch : SequentialMemoryPlan :=
  ⟨fun allocation=>some ⟨0,none,.launch 0 allocation⟩,
    fun stage allocation=>if stage=0 then some allocation else none⟩

/-- No merging of distinct local physical allocations inside one launch.
Virtual aliases already share the same local PhysicalByte before this map. -/
def NonCollapsing (plan : SequentialMemoryPlan) : Prop :=
  ∀ stage first last identity,
    plan.localAllocation stage first=some identity →
    plan.localAllocation stage last=some identity → first=last

/-- Missing launch, wrong birth stage or a source belonging to another
allocation cannot supply initialization. In particular a successor's latest
global snapshot is not selected merely because it is later in the stream. -/
noncomputable def initialByte? {stages : List SequentialStage}
    {incoming final : InitialMemory} (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (byte : PhysicalByte) :
    Option SymbolicByte := do
  let lifetime ← plan.allocations byte.allocation
  match lifetime.source with
  | .incoming original=>
    if lifetime.birth=0 then some (incoming ⟨original,byte.offset⟩) else none
  | .launch stage original=>
    if lifetime.birth=stage ∧ plan.localAllocation stage original=some byte.allocation then
      let snapshot ← trace.snapshots[stage]?
      some (snapshot.kernel.initial ⟨original,byte.offset⟩)
    else none

/-- Unallocated holes in the required total initial map retain arbitrary
fixed incoming bytes. resolve refuses every byte without a valid origin,
so this totalization is not a fallback for a missing initialization source. -/
noncomputable def initialImage {stages : List SequentialStage}
    {incoming final : InitialMemory} (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : InitialMemory :=
  fun byte=>(plan.initialByte? trace byte).getD (incoming byte)

/-- Allocation lifetimes are checked at each event's actual launch index.
Offsets and access payloads are unchanged; no guessed allocation is inserted. -/
noncomputable def resolve {stages : List SequentialStage}
    {incoming final : InitialMemory} (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (localByte : PhysicalByte) : Option PhysicalByte := do
  let identity ← plan.localAllocation stage localByte.allocation
  let lifetime ← plan.allocations identity
  if lifetime.activeAt stage then
    let physical : PhysicalByte:=⟨identity,localByte.offset⟩
    if (plan.initialByte? trace physical).isSome then some physical else none
  else none

noncomputable def layout {stages : List SequentialStage}
    {incoming final : InitialMemory} (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (original : Layout) : Layout :=
  fun address=>(original address).bind (plan.resolve trace stage)

end SequentialMemoryPlan
end PTX.Model
