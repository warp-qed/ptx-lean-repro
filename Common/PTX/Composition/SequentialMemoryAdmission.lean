import Common.PTX.Composition.SequentialMemoryGraph

namespace PTX.Model

/-- Physical resource ownership is distinct from the virtual address used to
reach it. In particular a generic/global ABI alias can still be a launch's
immutable parameter object. -/
inductive StorageResourceOwner where
  | device (device : Nat)
  | kernel (launch : LaunchId)
  | cta (owner : CTAId)
  | thread (owner : ThreadId)
  | functionFrame (owner : ThreadId) (frame : Nat)
  deriving DecidableEq, Repr

def MemorySpace.resourceOwner : MemorySpace → StorageResourceOwner
  | .global device | .constant device=>.device device
  | .shared owner=>.cta owner
  | .local owner=>.thread owner
  | .kernelParam device grid=>.kernel ⟨device,grid⟩
  | .functionParam owner frame=>.functionFrame owner frame

def StorageResourceOwner.isPrivate : StorageResourceOwner → Bool
  | .device _=>false
  | _=>true

def StorageResourceOwner.inLaunch (owner : StorageResourceOwner) (geometry : LaunchGeometry) : Prop :=
  match owner with
  | .device deviceId=>deviceId=geometry.launch.device
  | .kernel launchId=>launchId=geometry.launch
  | .cta ctaId=>∃ participant∈geometry.threads,participant.cta=ctaId
  | .thread participant | .functionFrame participant _=>participant∈geometry.threads

namespace SequentialLocatedEvent

/-- Uses the actual event footprint and its original launch map. Values are
not inspected when checking ownership or allocation metadata. -/
def usesByte (located : SequentialLocatedEvent) (address : ByteAddress)
    (byte : PhysicalByte) : Prop :=
  located.layout address=some byte ∧ ∃ operation access,
    located.event.memory?=some operation ∧
    (operation.read=some access ∨ operation.write=some access) ∧ access.footprint.contains address

noncomputable def resourceOwner (located : SequentialLocatedEvent)
    (address : ByteAddress) (byte : PhysicalByte) : StorageResourceOwner := by
  classical
  exact if located.snapshot.kernel.entryParameterByte byte
    then .kernel located.snapshot.launch else address.space.resourceOwner

/-- ABI aliases do not license shared/local storage to masquerade as the
immutable entry object. The virtual namespace still has to be compatible. -/
def parameterAliasCompatible (located : SequentialLocatedEvent)
    (address : ByteAddress) (byte : PhysicalByte) : Prop :=
  located.snapshot.kernel.entryParameterByte byte →
    match address.space with
    | .kernelParam device grid=>⟨device,grid⟩=located.snapshot.launch
    | .global device | .constant device=>device=located.snapshot.launch.device
    | _=>False

end SequentialLocatedEvent
namespace SequentialMemoryPlan
variable {stages : List SequentialStage} {incoming final : InitialMemory}

/-- Actual resource owners must exist in the launch. All aliases of a common
physical byte must denote the same owner;distinct CTA/thread/private objects
cannot become aliases merely by reusing an allocation number. -/
def OwnerRules (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  (∀ id located address byte,trace.locate id=some located → located.usesByte address byte →
    (located.resourceOwner address byte).inLaunch located.snapshot.kernel.geometry ∧
    located.parameterAliasCompatible address byte) ∧
  ∀ first last left right ax ay bx byteY physical,
    trace.locate first=some left → trace.locate last=some right →
    left.usesByte ax bx → right.usesByte ay byteY →
    plan.resolve trace left.stage bx=some physical →
    plan.resolve trace right.stage byteY=some physical →
    left.resourceOwner ax bx=right.resourceOwner ay byteY

/-- Launch-private resources have one actual birth image and cannot outlive
that launch. This is source/allocation admission,not an extra memory axiom. -/
def PrivateBirths (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  ∀ id located address byte physical,
    trace.locate id=some located → located.usesByte address byte →
    (located.resourceOwner address byte).isPrivate=true →
    plan.resolve trace located.stage byte=some physical →
    ∃ lifetime,plan.allocations physical.allocation=some lifetime ∧
      lifetime.birth=located.stage ∧ lifetime.endExclusive=some (located.stage+1) ∧
      lifetime.source=.launch located.stage byte.allocation

/-- Persistent storage exists at stream entry and remains live. This
interface contains no intervening host allocation/free task. A successor's
private input image therefore cannot supply a new global W0. -/
def PersistentBirths (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  ∀ id located address byte physical,
    trace.locate id=some located → located.usesByte address byte →
    (located.resourceOwner address byte).isPrivate=false →
    plan.resolve trace located.stage byte=some physical →
    ∃ lifetime,plan.allocations physical.allocation=some lifetime ∧
      lifetime.birth=0 ∧ lifetime.endExclusive=none

/-- A persistent virtual address denotes the same live resource throughout
this fixed stream. Its local allocation numbers MAY differ between launches.
Conversely,equal local numbers alone do not establish cross-launch identity.
The common allocation realization retains explicit physical aliases. -/
def PersistentIdentities (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  ∀ first last left right address bx byByte px py,
    trace.locate first=some left → trace.locate last=some right →
    left.usesByte address bx → right.usesByte address byByte →
    (left.resourceOwner address bx).isPrivate=false →
    (right.resourceOwner address byByte).isPrivate=false →
    plan.resolve trace left.stage bx=some px →
    plan.resolve trace right.stage byByte=some py → px=py

/-- Export only actual observer sites,through the checked allocation mapping.
Neither private birth images nor an expected Post overwrite persistent bytes. -/
noncomputable def exportImage (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (snapshot : SequentialSnapshot) (previous : InitialMemory) : InitialMemory :=
  fun byte=>match snapshot.observed.domain.sites.find?
      (fun site=>plan.resolve trace stage site.physical==some byte) with
    | none=>previous byte
    | some site=>snapshot.observed.observed site.physical

noncomputable def exportPrefix (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) :
    Nat → List SequentialSnapshot → InitialMemory → InitialMemory
  | _,[],image=>image
  | stage,snapshot::rest,image=>
      plan.exportPrefix trace (stage+1) rest (plan.exportImage trace stage snapshot image)

noncomputable def imageBefore (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat) : InitialMemory :=
  plan.exportPrefix trace 0 (trace.snapshots.take stage) (plan.initialImage trace)

/-- The actual successor input must be the actual persistent image exported
by earlier launches. This is the paper's input/output boundary,not a chosen
Oracle value or a final-output assumption. Constant inputs are framed too;
unsupported host mutation/free tasks are not silently invented. -/
def InputFraming (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  ∀ id located address byte physical,
    trace.locate id=some located → located.usesByte address byte →
    (located.resourceOwner address byte).isPrivate=false →
    plan.resolve trace located.stage byte=some physical →
    located.snapshot.kernel.initial byte=plan.imageBefore trace located.stage physical

/-- None of these source/ownership obligations selects rf/co/sc,collective
matches,an expected result or a stronger Kernel Pre. They must be proved from
actual stream resources before a shared history can enter Consistent. -/
def SourceAdmitted (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) : Prop :=
  plan.NonCollapsing ∧ plan.Covers trace ∧ plan.OwnerRules trace ∧
    plan.PrivateBirths trace ∧ plan.PersistentBirths trace ∧
    plan.PersistentIdentities trace ∧ plan.InputFraming trace

end SequentialMemoryPlan
end PTX.Model
