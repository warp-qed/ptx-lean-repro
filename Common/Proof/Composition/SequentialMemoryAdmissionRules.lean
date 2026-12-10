import Common.PTX.Composition.SequentialMemoryAdmission

namespace PTX.Model.SequentialMemoryPlan
variable {stages : List SequentialStage} {incoming final : InitialMemory}

/-- Access coverage is necessary independently of whether an access happens
to select an initial or event source in a later relation witness. -/
theorem SourceAdmitted.covers {plan : SequentialMemoryPlan}
    {trace : SequentialTrace stages incoming final} (h : plan.SourceAdmitted trace) :
    plan.Covers trace := h.2.1

/-- Resource aliases cannot merge launch/CTA/thread owners. This conclusion
uses the actual accessed bytes and never inspects Oracle or output values. -/
theorem SourceAdmitted.alias_owner {plan : SequentialMemoryPlan}
    {trace : SequentialTrace stages incoming final} (h : plan.SourceAdmitted trace)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (ax ay : ByteAddress) (bx byByte physical : PhysicalByte)
    (hl : trace.locate first=some left) (hr : trace.locate last=some right)
    (lx : left.usesByte ax bx) (ry : right.usesByte ay byByte)
    (px : plan.resolve trace left.stage bx=some physical)
    (py : plan.resolve trace right.stage byByte=some physical) :
    left.resourceOwner ax bx=right.resourceOwner ay byByte :=
  h.2.2.1.2 first last left right ax ay bx byByte physical hl hr lx ry px py

/-- Stable virtual identity is checked even if the two local allocation
numbers are different;raw numeric equality is not the criterion. -/
theorem SourceAdmitted.persistent_address {plan : SequentialMemoryPlan}
    {trace : SequentialTrace stages incoming final} (h : plan.SourceAdmitted trace)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (address : ByteAddress) (bx byByte px py : PhysicalByte)
    (hl : trace.locate first=some left) (hr : trace.locate last=some right)
    (lx : left.usesByte address bx) (ry : right.usesByte address byByte)
    (lp : (left.resourceOwner address bx).isPrivate=false)
    (rp : (right.resourceOwner address byByte).isPrivate=false)
    (mx : plan.resolve trace left.stage bx=some px)
    (my : plan.resolve trace right.stage byByte=some py) : px=py :=
  h.2.2.2.2.2.1 first last left right address bx byByte px py hl hr lx ry lp rp mx my

/-- Private allocation birth and persistent allocation birth cannot be
substituted for each other. No lifecycle guard is hidden in a Kernel Pre. -/
theorem SourceAdmitted.persistent_lifetime {plan : SequentialMemoryPlan}
    {trace : SequentialTrace stages incoming final} (h : plan.SourceAdmitted trace)
    (id : Nat) (located : SequentialLocatedEvent) (address : ByteAddress)
    (byte physical : PhysicalByte)
    (found : trace.locate id=some located) (used : located.usesByte address byte)
    (persistent : (located.resourceOwner address byte).isPrivate=false)
    (resolved : plan.resolve trace located.stage byte=some physical) :
    ∃ lifetime,plan.allocations physical.allocation=some lifetime ∧
      lifetime.birth=0 ∧ lifetime.endExclusive=none :=
  h.2.2.2.2.1 id located address byte physical found used persistent resolved

#print axioms SourceAdmitted.alias_owner
#print axioms SourceAdmitted.persistent_address
#print axioms SourceAdmitted.persistent_lifetime
end PTX.Model.SequentialMemoryPlan
