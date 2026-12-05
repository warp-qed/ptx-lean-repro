import Kernels.HopperMatmul.DescriptorBootstrapEarlyCtaProof
import Common.PTX.WgmmaReadSourceRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem early_at_event (g : ExecutionGraph SymbolicByte) (id : Nat) (event : Event SymbolicByte)
    (found : g.event? id=some event) : Early g id ↔ earlyEvent event:=by
  constructor
  · rintro ⟨other,here,early⟩
    have same:=Option.some.inj (here.symm.trans found)
    subst other
    exact early
  · intro early;exact ⟨event,found,early⟩

theorem program_point_has_event (g : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (found : g.programPoint id=some point) :
    ∃ kind,g.event? id=some ⟨.program point,kind⟩:=by
  unfold ExecutionGraph.programPoint at found
  cases here : g.event? id with
  | none=>simp [here] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> simp_all [Event.programPoint,EventOrigin.programPoint]

theorem early_program_point_iff (g : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (found : g.programPoint id=some point) : Early g id ↔ point.instruction<19:=by
  obtain ⟨kind,here⟩:=program_point_has_event g id point found
  exact early_at_event g id _ here

theorem po_preserves_early (g : ExecutionGraph SymbolicByte) (first last : Nat)
    (early : Early g last) (edge : g.po first last) : Early g first:=by
  obtain ⟨a,b,ha,hb,same,order⟩:=edge
  have lower:=(early_program_point_iff g last b hb).mp early
  apply (early_program_point_iff g first a ha).mpr
  rcases order with before | ⟨equal,phase⟩ <;> omega

theorem completion_preserves_early (g : ExecutionGraph SymbolicByte) (first last : Nat)
    (early : Early g last) (edge : g.completionSW first last) : Early g first:=by
  rcases edge with ⟨a,b,p,launch,ha,hb,oa,ka,ob,kb,rest⟩ |
    ⟨a,b,launch,address,ha,hb,oa,ka,ob,rest⟩ |
    ⟨a,b,p,launch,ha,hb,oa,ka,ob,kb,rest⟩ |
    ⟨a,b,t,inst,ag,sl,launch,ha,hb,oa,ob,kb,rest⟩
  · have target:=(early_at_event g last b hb).mp early
    simp [earlyEvent,ob,kb] at target
  · have target:=(early_at_event g last b hb).mp early
    simp [earlyEvent,ob] at target
  · exact ⟨a,ha,by simp [earlyEvent,oa,ka]⟩
  · have target:=(early_at_event g last b hb).mp early
    simp [earlyEvent,ob,kb] at target

theorem async_effect_has_async_event (g : ExecutionGraph SymbolicByte) (issue effect : Nat)
    (owned : g.asyncEffectOf issue effect) :
    ∃ (event : Event SymbolicByte) (issuer : ThreadId) (instruction agent slot : Nat),
      g.event? effect=some event ∧ event.origin=.asynchronous issuer instruction agent slot:=by
  obtain ⟨point,record,event,issueHere,eventHere,identity⟩:=owned
  cases origin : event.origin with
  | asynchronous issuer instruction agent slot=>exact ⟨event,issuer,instruction,agent,slot,eventHere,origin⟩
  | program point=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at identity

theorem async_effect_early_iff (g : ExecutionGraph SymbolicByte) (identities : g.AsyncIdentityRules)
    (issue effect : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (issueHere : g.asyncIssue? issue=some (point,record)) (owned : g.asyncEffectOf issue effect) :
    Early g effect ↔ point.instruction<19:=by
  obtain ⟨p,r,event,hi,he,identity⟩:=owned
  have records : (p,r)=(point,record):=Option.some.inj (hi.symm.trans issueHere)
  cases records
  have clocks:=(identities.issueOwner issue point record issueHere).2
  have actual:=early_at_event g effect event he
  cases origin : event.origin with
  | asynchronous issuer instruction agent slot=>
    simp only [origin,EventOrigin.asyncIdentity?] at identity
    have equalIdentity:=Option.some.inj identity
    have clock:=congrArg AsyncIdentity.instruction equalIdentity
    change instruction=record.identity.instruction at clock
    simp only [earlyEvent,origin] at actual
    rw [clock,clocks] at actual
    exact actual
  | program point=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at identity

theorem async_issue_preserves_early (g : ExecutionGraph SymbolicByte) (identities : g.AsyncIdentityRules)
    (first last : Nat) (early : Early g last) (edge : g.asyncIssueOrder first last) : Early g first:=by
  obtain ⟨point,record,event,here,found,identity⟩:=edge.1
  have owned : g.asyncEffectOf first last:=⟨point,record,event,here,found,identity⟩
  have clock:=(async_effect_early_iff g identities first last point record here owned).mp early
  exact (early_program_point_iff g first point (g.async_issue_program_point first point record here)).mpr clock

theorem copy_read_write_preserves_early (g : ExecutionGraph SymbolicByte) (identities : g.AsyncIdentityRules)
    (first last : Nat) (early : Early g last) (edge : g.copyReadWriteOrder first last) : Early g first:=by
  obtain ⟨issue,point,record,readOperation,writeOperation,here,family,readEffect,writeEffect,rest⟩:=edge
  have clock:=(async_effect_early_iff g identities issue last point record here writeEffect).mp early
  exact (async_effect_early_iff g identities issue first point record here readEffect).mpr clock

theorem wgmma_proxy_preserves_early (g : ExecutionGraph SymbolicByte) (first last : Nat)
    (early : Early g last) (edge : g.wgmmaProxyFenceOrder first last) : Early g first:=by
  obtain ⟨operation,fenceEvent,fence,memory,access,readOf,hereFence,kind,mode,permits,before,rest⟩:=edge
  have source : ∃ issue,g.asyncEffectOf issue last:=by
    obtain ⟨issue,readMemory,issued,owned,rest⟩:=readOf
    exact ⟨issue,owned⟩
  obtain ⟨issue,owned⟩:=source
  obtain ⟨event,issuer,instruction,agent,slot,here,origin⟩:=async_effect_has_async_event g issue last owned
  have earlyClock:=(early_at_event g last event here).mp early
  simp only [earlyEvent,origin] at earlyClock
  obtain ⟨operationPoint,pointHere,threadEq,clockEq⟩:=g.wgmma_read_program_source operation last event
    issuer instruction agent slot here origin readOf
  obtain ⟨a,b,ha,hb,same,order⟩:=before
  have pointEq:=Option.some.inj (hb.symm.trans pointHere)
  subst b
  apply (early_program_point_iff g first a ha).mpr
  rcases order with before | ⟨equal,phase⟩ <;> omega

#print axioms early_at_event
#print axioms program_point_has_event
#print axioms early_program_point_iff
#print axioms po_preserves_early
#print axioms completion_preserves_early
#print axioms async_effect_has_async_event
#print axioms async_effect_early_iff
#print axioms async_issue_preserves_early
#print axioms copy_read_write_preserves_early
#print axioms wgmma_proxy_preserves_early
end HopperMatmul.DescriptorBootstrap
