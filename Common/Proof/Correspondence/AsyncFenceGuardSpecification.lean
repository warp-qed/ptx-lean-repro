import Common.Proof.Relations.ProxyFenceUnifiedFrameRules
import Common.PTX.MemoryModel.Relations.ProxyOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- State-space coverage of fence.proxy.async, stated directly on the
accessed virtual address and issuing CTA/cluster, per PTX9.4 §9.7.15.4.
This specification does not invoke ProxyFence.coversAddress or its domain. -/
def AsyncFenceAddressSpecification (space : AsyncFenceSpace)
    (issuer : ThreadId) (address : ByteAddress) : Prop :=
  match space with
  | .all => True
  | .global => address.space=.global issuer.cta.cluster.device
  | .sharedCTA => address.space=.shared issuer.cta
  | .sharedCluster => ∃ owner,address.space=.shared owner ∧ owner.cluster=issuer.cta.cluster

/-- The endpoint is issued by a real GPU participant from this CTA. An
asynchronous data event retains its issuer; this does not require the same
thread as the fence or put the data event in that thread's program order. -/
def ParticipantInCTA (g : ExecutionGraph Byte) (id : Nat) (block : CTAId) : Prop :=
  ∃ thread,(g.event? id).map (fun event=>event.origin.participant)=some (.gpuThread thread) ∧
    thread.cta=block

def AsyncFenceEndpointSpecification (g : ExecutionGraph Byte)
    (space : AsyncFenceSpace) (issuer : ThreadId) (byte : PhysicalByte) (id : Nat) : Prop :=
  g.ParticipantInCTA id issuer.cta ∧
    ∃ address,g.accessesAddress id address byte ∧
      AsyncFenceAddressSpecification space issuer address

theorem async_fence_address_iff_specification (space : AsyncFenceSpace)
    (issuer : ThreadId) (address : ByteAddress) :
    (asyncProxyFence space issuer).coversAddress address ↔
      AsyncFenceAddressSpecification space issuer address := by
  rcases address with ⟨storage,offset⟩
  cases space <;> cases storage <;>
    simp [asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.coversAddress,
      ProxyFenceDomain.covers,AsyncFenceAddressSpecification,eq_comm]

theorem async_fence_source_direction_iff (space : AsyncFenceSpace)
    (issuer : ThreadId) (proxy : Proxy) :
    (asyncProxyFence space issuer).permits proxy .generic ↔ proxy=.async := by
  cases proxy <;> simp [asyncProxyFence,ProxyFence.permits]

theorem async_fence_destination_direction_iff (space : AsyncFenceSpace)
    (issuer : ThreadId) (proxy : Proxy) :
    (asyncProxyFence space issuer).permits .generic proxy ↔ proxy=.async := by
  cases proxy <;> simp [asyncProxyFence,ProxyFence.permits]

private theorem sameCTA_symmetric (g : ExecutionGraph Byte) (x y : Nat)
    (h : g.sameCTA x y) : g.sameCTA y x := by
  obtain ⟨first,last,t,u,here,there,owner,other,block⟩:=h
  exact ⟨last,first,u,t,there,here,other,owner,block.symm⟩

private theorem sameCTA_with_program (g : ExecutionGraph Byte)
    (id fence : Nat) (point : ProgramPoint) (kind : EventKind Byte)
    (actual : g.event? fence=some ⟨.program point,kind⟩) :
    g.sameCTA id fence ↔ g.ParticipantInCTA id point.thread.cta := by
  constructor
  · rintro ⟨first,last,t,u,here,there,owner,other,block⟩
    have lastEq := Option.some.inj (there.symm.trans actual)
    subst last
    have threadEq : point.thread=u := Participant.gpuThread.inj other
    subst u
    exact ⟨t,by rw [here];exact congrArg some owner,block⟩
  · rintro ⟨thread,participant,block⟩
    cases here : g.event? id with
    | none=>simp [here] at participant
    | some event=>
      simp only [here,Option.map_some,Option.some.injEq] at participant
      exact ⟨event,⟨.program point,kind⟩,thread,point.thread,here,actual,
        participant,rfl,block⟩

/-- With the actual emitted async fence fixed, its source-side guard is
exactly: async endpoint, same CTA, correct virtual byte/state space, and
base order into the fence. Range, direction and owner are not free choices. -/
theorem source_async_fence_guard_iff (g : ExecutionGraph Byte) (base : Rel Nat)
    (space : AsyncFenceSpace) (point : ProgramPoint) (byte : PhysicalByte)
    (id fence : Nat) (proxy : Proxy)
    (actual : g.event? fence=some
      ⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩) :
    g.sourceProxyBridge base byte id fence proxy ↔
      proxy=.async ∧ g.AsyncFenceEndpointSpecification space point.thread byte id ∧ base id fence := by
  constructor
  · rintro ⟨event,record,source,here,kind,sourceHere,mode,direction,block,coverage,before⟩
    have eventEq := Option.some.inj (here.symm.trans actual)
    subst event
    have recordEq : record=asyncProxyFence space point.thread := by cases kind;rfl
    subst record
    obtain ⟨address,access,covered⟩:=coverage
    exact ⟨(async_fence_source_direction_iff space point.thread proxy).mp direction,
      ⟨(sameCTA_with_program g id fence point _ actual).mp block,
        address,access,(async_fence_address_iff_specification space point.thread address).mp covered⟩,
      before⟩
  · rintro ⟨rfl,⟨participant,address,access,covered⟩,before⟩
    have block := (sameCTA_with_program g id fence point _ actual).mpr participant
    obtain ⟨source,last,t,u,sourceHere,lastHere,owner,other,cta⟩:=block
    refine ⟨⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩,
      asyncProxyFence space point.thread,source,actual,rfl,sourceHere,rfl,
      (async_fence_source_direction_iff space point.thread .async).mpr rfl,?_,
      ⟨address,access,(async_fence_address_iff_specification space point.thread address).mpr covered⟩,
      before⟩
    exact ⟨source,last,t,u,sourceHere,lastHere,owner,other,cta⟩

/-- Destination-side counterpart. The same-CTA condition is imposed on the
actual async endpoint, including when it is an asynchronously issued event. -/
theorem destination_async_fence_guard_iff (g : ExecutionGraph Byte) (base : Rel Nat)
    (space : AsyncFenceSpace) (point : ProgramPoint) (byte : PhysicalByte)
    (fence id : Nat) (proxy : Proxy)
    (actual : g.event? fence=some
      ⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩) :
    g.destinationProxyBridge base byte fence id proxy ↔
      proxy=.async ∧ g.AsyncFenceEndpointSpecification space point.thread byte id ∧ base fence id := by
  constructor
  · rintro ⟨event,record,destination,here,kind,destinationHere,mode,direction,block,coverage,after⟩
    have eventEq := Option.some.inj (here.symm.trans actual)
    subst event
    have recordEq : record=asyncProxyFence space point.thread := by cases kind;rfl
    subst record
    obtain ⟨address,access,covered⟩:=coverage
    exact ⟨(async_fence_destination_direction_iff space point.thread proxy).mp direction,
      ⟨(sameCTA_with_program g id fence point _ actual).mp
          (sameCTA_symmetric g fence id block),
        address,access,(async_fence_address_iff_specification space point.thread address).mp covered⟩,
      after⟩
  · rintro ⟨rfl,⟨participant,address,access,covered⟩,after⟩
    have block := sameCTA_symmetric g id fence
      ((sameCTA_with_program g id fence point _ actual).mpr participant)
    obtain ⟨first,destination,t,u,firstHere,destinationHere,owner,other,cta⟩:=block
    refine ⟨⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩,
      asyncProxyFence space point.thread,destination,actual,rfl,destinationHere,rfl,
      (async_fence_destination_direction_iff space point.thread .async).mpr rfl,?_,
      ⟨address,access,(async_fence_address_iff_specification space point.thread address).mpr covered⟩,
      after⟩
    exact ⟨first,destination,t,u,firstHere,destinationHere,owner,other,cta⟩

#print axioms async_fence_address_iff_specification
#print axioms source_async_fence_guard_iff
#print axioms destination_async_fence_guard_iff

/-- A successful actual fence step binds both guards in any surrounding
event context. The index only locates the emitted event; it adds no order.
There is no Observer, completed execution witness or assumed output here. -/
theorem eval_async_fence_context_guards (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (space : AsyncFenceSpace) (base : Rel Nat)
    (before after : List (Event SymbolicByte))
    (success : s.evalProxyFence geometry thread environment (.async space)=.ok next)
    (context : g.events=before++next.events++after) :
    let point : ProgramPoint:=⟨geometry.threadId thread,s.instruction,0,0⟩
    let fence:=before.length+s.events.length
    g.event? fence=some ⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩ ∧
    (∀ endpoint proxy byte,g.sourceProxyBridge base byte endpoint fence proxy ↔
      proxy=.async ∧ g.AsyncFenceEndpointSpecification space point.thread byte endpoint ∧
        base endpoint fence) ∧
    (∀ endpoint proxy byte,g.destinationProxyBridge base byte fence endpoint proxy ↔
      proxy=.async ∧ g.AsyncFenceEndpointSpecification space point.thread byte endpoint ∧
        base fence endpoint) := by
  dsimp only
  obtain ⟨record,recordOK,frame⟩:=
    MachineState.evalProxyFence_data_provenance s next geometry thread environment (.async space) success
  change Except.ok (asyncProxyFence space (geometry.threadId thread))=Except.ok record at recordOK
  have recordEq:=Except.ok.inj recordOK
  rw [←recordEq] at frame
  rw [frame] at context
  let point : ProgramPoint:=⟨geometry.threadId thread,s.instruction,0,0⟩
  let event : Event SymbolicByte:=⟨.program point,.proxyFence (asyncProxyFence space point.thread)⟩
  have events : g.events=(before++s.events)++event::after := by
    simpa only [point,event,MachineState.advance,List.append_assoc,List.cons_append,List.nil_append] using context
  have actual : g.event? (before.length+s.events.length)=some event := by
    simp only [ExecutionGraph.event?,events]
    have index : before.length+s.events.length=(before++s.events).length := by simp
    rw [index]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  refine ⟨actual,?_,?_⟩
  · intro endpoint proxy byte
    exact g.source_async_fence_guard_iff base space point byte endpoint _ proxy actual
  · intro endpoint proxy byte
    exact g.destination_async_fence_guard_iff base space point byte _ endpoint proxy actual

#print axioms eval_async_fence_context_guards
end PTX.Model.ExecutionGraph
