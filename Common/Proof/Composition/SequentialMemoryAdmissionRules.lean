import Common.Proof.Composition.SequentialMemoryRules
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

/-- Export an actual allocated global byte through an injective resource
mapping. The value is exactly the actual Observer payload;no Post appears. -/
theorem exportImage_allocated (plan : SequentialMemoryPlan) (noncollapsing : plan.NonCollapsing)
    (trace : SequentialTrace stages incoming final) (stage : Nat)
    (snapshot : SequentialSnapshot) (previous : InitialMemory)
    (device : Nat) (offset : BitVec 64) (byte physical : PhysicalByte)
    (allocated : snapshot.kernel.memory.layout ⟨.global device,offset⟩=some byte)
    (normalized : plan.resolve trace stage byte=some physical) :
    plan.exportImage trace stage snapshot previous physical=snapshot.observed.observe byte := by
  classical
  have covered:=snapshot.observed.domain.covers device offset byte allocated
  obtain ⟨site,member,siteByte⟩:=List.mem_map.mp covered
  have accepted : (plan.resolve trace stage site.physical==some physical)=true := by
    rw [siteByte,normalized];simp
  unfold exportImage
  cases found : snapshot.observed.domain.sites.find?
      (fun other=>plan.resolve trace stage other.physical==some physical) with
  | none=>
    exact False.elim ((List.find?_eq_none.mp found) site member accepted)
  | some chosen=>
    have selected : plan.resolve trace stage chosen.physical=some physical := by
      simpa only [beq_iff_eq] using List.find?_some found
    have same:=plan.resolve_injective noncollapsing trace stage chosen.physical byte physical selected normalized
    exact (congrArg snapshot.observed.observed same).trans
      (snapshot.observed.observe_allocated device offset byte allocated).symm

theorem exportPrefix_append (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (first : Nat)
    (priorSnapshots suffix : List SequentialSnapshot) (image : InitialMemory) :
    plan.exportPrefix trace first (priorSnapshots++suffix) image=
      plan.exportPrefix trace (first+priorSnapshots.length) suffix
        (plan.exportPrefix trace first priorSnapshots image) := by
  induction priorSnapshots generalizing first image with
  | nil=>simp [exportPrefix]
  | cons head tail ih=>
    simp only [List.cons_append,List.length_cons,exportPrefix]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (first+1) (plan.exportImage trace first head image)

theorem imageBefore_succ (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (stage : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) :
    plan.imageBefore trace (stage+1)=
      plan.exportImage trace stage snapshot (plan.imageBefore trace stage) := by
  have bound:=(List.getElem?_eq_some_iff.mp found).1
  have length : (trace.snapshots.take stage).length=stage := by
    simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)]
  unfold imageBefore
  rw [List.take_add_one,found]
  simp only [Option.toList_some]
  rw [exportPrefix_append]
  simp only [exportPrefix,length,Nat.zero_add]

#print axioms exportImage_allocated
#print axioms exportPrefix_append
#print axioms imageBefore_succ
#print axioms SourceAdmitted.alias_owner
#print axioms SourceAdmitted.persistent_address
#print axioms SourceAdmitted.persistent_lifetime
end PTX.Model.SequentialMemoryPlan
