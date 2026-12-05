import Kernels.AmpereTiledMatmul.WitnessAsyncSourceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- All THREE original async identity fields on the actual complete graph.
The knownEffect field locates a REAL cp.async issue; no identity is asserted
without finding its source instruction's event in this same graph. -/
theorem observed_async_identities (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).AsyncIdentityRules := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co sc
  change g.AsyncIdentityRules
  constructor
  · intro id point record found
    have shape:=SourceGraphForms.issue_shape g forms id point record found
    rw [shape.2.1]
    exact ⟨rfl,rfl⟩
  · intro first second firstPoint secondPoint firstRecord secondRecord firstHere secondHere same
    have firstShape:=SourceGraphForms.issue_shape g forms first firstPoint firstRecord firstHere
    have secondShape:=SourceGraphForms.issue_shape g forms second secondPoint secondRecord secondHere
    have identityEq:=firstShape.2.1.symm.trans (same.trans secondShape.2.1)
    have threadEq : firstPoint.thread=secondPoint.thread:=congrArg AsyncIdentity.issuer identityEq
    have clockEq : firstPoint.instruction=secondPoint.instruction:=congrArg AsyncIdentity.instruction identityEq
    have slotEq : firstPoint.slot=secondPoint.slot:=
      firstShape.2.2.1.trans secondShape.2.2.1.symm
    have phaseEq : firstPoint.phase=secondPoint.phase:=
      firstShape.2.2.2.trans secondShape.2.2.2.symm
    have pointEq : firstPoint=secondPoint:=by
      calc
        firstPoint=⟨firstPoint.thread,firstPoint.instruction,firstPoint.slot,firstPoint.phase⟩:=rfl
        _=⟨secondPoint.thread,secondPoint.instruction,secondPoint.slot,secondPoint.phase⟩:=by
          rw [threadEq,clockEq,slotEq,phaseEq]
        _=secondPoint:=rfl
    apply (observed_program_points p profile initial a b pre rf co sc) first second firstPoint
      (g.async_issue_program_point first firstPoint firstRecord firstHere)
    rw [pointEq]
    exact g.async_issue_program_point second secondPoint secondRecord secondHere
  · intro id event identity found identityHere
    cases origin : event.origin with
    | program point=>simp [EventOrigin.asyncIdentity?,origin] at identityHere
    | observer launch address=>simp [EventOrigin.asyncIdentity?,origin] at identityHere
    | boundary launch=>simp [EventOrigin.asyncIdentity?,origin] at identityHere
    | asynchronous issuer clock agent slot=>
      obtain ⟨thread,active,slice,isB,ownerEq,clockEq,agentEq,_⟩:=
        graph_async_source p profile initial a b pre rf co sc id event issuer clock agent slot found origin
      let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      obtain ⟨issue,actual⟩:=actual_source_copy_issue p profile c slice isB
      have issued:=actual rf co sc
      change g.asyncIssue? issue=some
        (⟨(geometry p).threadId thread,(if isB then 79 else 78)+15*slice.val,0,0⟩,
          ⟨⟨(geometry p).threadId thread,(if isB then 79 else 78)+15*slice.val,0⟩,.group .copy⟩) at issued
      refine ⟨issue,_,_,event,issued,found,?_⟩
      simp only [origin,EventOrigin.asyncIdentity?,ownerEq,clockEq,agentEq]

#print axioms observed_async_identities
end AmpereTiledMatmul.Witness
