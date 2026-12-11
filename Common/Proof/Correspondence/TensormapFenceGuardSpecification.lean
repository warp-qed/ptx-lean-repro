import Common.Proof.Relations.ProxyFenceUnifiedFrameRules
import Common.PTX.MemoryModel.Relations.ProxyOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Explicit directional-fence guard presentation. It uses mutual scopes
and the actual global byte interval, not permits/coversAddress/scopeAllows.
Communication, endpoint CTA and alias-path obligations are separate. -/
def TensormapFenceGuardSpecification
    (releasePoint acquirePoint : ProgramPoint) (releaseScope acquireScope : Scope)
    (start : BitVec 64) (source destination : ByteAddress) : Prop :=
  releaseScope.includesParticipant (.gpuThread releasePoint.thread) (.gpuThread acquirePoint.thread) ∧
  acquireScope.includesParticipant (.gpuThread acquirePoint.thread) (.gpuThread releasePoint.thread) ∧
  source.space=.global releasePoint.thread.cta.cluster.device ∧
  destination.space=.global acquirePoint.thread.cta.cluster.device ∧
  start.toNat≤destination.offset.toNat ∧ destination.offset.toNat<start.toNat+128

private theorem global_domain_iff (device : Nat) (address : ByteAddress) :
    (ProxyFenceDomain.global device).covers address ↔ address.space=.global device := by
  rcases address with ⟨space,offset⟩
  cases space <;> simp [ProxyFenceDomain.covers,eq_comm]

/-- Actual release/acquire metadata determines direction, mutual scopes and
byte range exactly. This does not certify how the two fences communicate. -/
theorem tensormap_fence_guard_iff (g : ExecutionGraph Byte)
    (release acquire : Nat) (rp ap : ProgramPoint) (rs acs : Scope)
    (range : Footprint) (source destination : ByteAddress)
    (size : range.size=128) (space : range.space=.global ap.thread.cta.cluster.device)
    (actualRelease : g.proxyFence? release=some (rp,
      ⟨.generic,.tensormap,.release,some rs,.global rp.thread.cta.cluster.device,none⟩))
    (actualAcquire : g.proxyFence? acquire=some (ap,
      ⟨.generic,.tensormap,.acquire,some acs,.global ap.thread.cta.cluster.device,some range⟩)) :
    g.directionalProxyFences release acquire source destination ↔
      TensormapFenceGuardSpecification rp ap rs acs range.base source destination := by
  constructor
  · rintro ⟨rp',ap',rf,af,hr,ha,mode,direction,ranges,scopes,sourceCover,destCover⟩
    have releaseEq:=Option.some.inj (actualRelease.symm.trans hr)
    have acquireEq:=Option.some.inj (actualAcquire.symm.trans ha)
    cases releaseEq
    cases acquireEq
    have rscope : rs.includesParticipant (.gpuThread rp.thread) (.gpuThread ap.thread) := by
      simpa [ProxyFence.scopeAllows] using scopes.1
    have ascope : acs.includesParticipant (.gpuThread ap.thread) (.gpuThread rp.thread) := by
      simpa [ProxyFence.scopeAllows] using scopes.2
    refine ⟨rscope,ascope,?_,?_,?_,?_⟩
    · exact (global_domain_iff _ _).mp sourceCover.1
    · exact (global_domain_iff _ _).mp destCover.1
    · exact destCover.2.2.1
    · simpa only [size] using destCover.2.2.2
  · rintro ⟨releaseScope,acquireScope,sourceSpace,destSpace,lower,upper⟩
    refine ⟨rp,ap,_,_,actualRelease,actualAcquire,⟨rfl,rfl⟩,
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,⟨rfl,range,rfl,size⟩,
      ⟨Or.inr ⟨rs,rfl,releaseScope⟩,Or.inr ⟨acs,rfl,acquireScope⟩⟩,
      ⟨(global_domain_iff _ _).mpr sourceSpace,True.intro⟩,
      (global_domain_iff _ _).mpr destSpace,?_,lower,?_⟩
    · exact destSpace.trans space.symm
    · simpa only [size] using upper

/-- Any successful common evaluator step supplies its actual resolved record
at its actual index in an arbitrary surrounding execution graph. -/
theorem evalProxyFence_event_in_context (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : ProxyFenceInstruction)
    (before after : List (Event SymbolicByte))
    (success : s.evalProxyFence geometry thread environment spec=.ok next)
    (context : g.events=before++next.events++after) :
    ∃ fence,s.proxyFenceRecord geometry thread environment spec=.ok fence ∧
      g.proxyFence? (before.length+s.events.length)=some
        (⟨geometry.threadId thread,s.instruction,0,0⟩,fence) := by
  obtain ⟨fence,record,frame⟩ :=
    MachineState.evalProxyFence_data_provenance s next geometry thread environment spec success
  rw [frame] at context
  let point : ProgramPoint:=⟨geometry.threadId thread,s.instruction,0,0⟩
  let event : Event SymbolicByte:=⟨.program point,.proxyFence fence⟩
  have events : g.events=(before++s.events)++event::after := by
    simpa only [point,event,MachineState.advance,List.append_assoc,List.cons_append,List.nil_append] using context
  refine ⟨fence,record,?_⟩
  simp only [proxyFence?,event?,events]
  have index : before.length+s.events.length=(before++s.events).length := by simp
  rw [index,List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self,List.getElem?_cons_zero,event,point]

/-- The guard correspondence for two actual successful source-form fences.
The launches may have different geometries and memory layouts. The acquire
start and128-byte allocation come from its real generic pointer
operand. No Oracle, Observer or expected output is introduced. -/
theorem eval_tensormap_fences_context_guards
    (g : ExecutionGraph SymbolicByte) (releaseState releaseNext acquireState acquireNext : MachineState)
    (releaseGeometry acquireGeometry : LaunchGeometry)
    (releaser : ThreadCoord releaseGeometry) (acquirer : ThreadCoord acquireGeometry)
    (releaseEnvironment acquireEnvironment : MemoryEnvironment) (rs acs : Scope) (address : MemoryOperand)
    (beforeRelease afterRelease beforeAcquire afterAcquire : List (Event SymbolicByte))
    (releaseSuccess : releaseState.evalProxyFence releaseGeometry releaser releaseEnvironment
      (.tensormapRelease rs)=.ok releaseNext)
    (acquireSuccess : acquireState.evalProxyFence acquireGeometry acquirer acquireEnvironment
      (.tensormapAcquire acs address)=.ok acquireNext)
    (releaseEvents : g.events=beforeRelease++releaseNext.events++afterRelease)
    (acquireEvents : g.events=beforeAcquire++acquireNext.events++afterAcquire) :
    ∃ raw access,
      acquireState.memoryPointer acquireGeometry acquirer address=.ok raw ∧
      MachineState.makeMemoryAccess acquireEnvironment (acquireGeometry.threadId acquirer) .generic raw
        ⟨128,by decide,fun _=>.bits 0⟩ 1=.ok access ∧
      access.footprint.size=128 ∧
      access.footprint.space=.global (acquireGeometry.threadId acquirer).cta.cluster.device ∧
      ∀ source destination,
        g.directionalProxyFences
          (beforeRelease.length+releaseState.events.length)
          (beforeAcquire.length+acquireState.events.length) source destination ↔
        TensormapFenceGuardSpecification
          ⟨releaseGeometry.threadId releaser,releaseState.instruction,0,0⟩
          ⟨acquireGeometry.threadId acquirer,acquireState.instruction,0,0⟩
          rs acs access.footprint.base source destination := by
  obtain ⟨releaseFence,releaseRecord,releaseActual⟩ :=
    evalProxyFence_event_in_context g releaseState releaseNext releaseGeometry releaser
      releaseEnvironment (.tensormapRelease rs) beforeRelease afterRelease releaseSuccess releaseEvents
  obtain ⟨acquireFence,acquireRecord,acquireActual⟩ :=
    evalProxyFence_event_in_context g acquireState acquireNext acquireGeometry acquirer
      acquireEnvironment (.tensormapAcquire acs address) beforeAcquire afterAcquire acquireSuccess acquireEvents
  change Except.ok _=Except.ok releaseFence at releaseRecord
  have releaseEq:=Except.ok.inj releaseRecord
  obtain ⟨raw,access,pointer,memory,space,acquireEq⟩ :=
    MachineState.tensormapAcquire_record_provenance acquireState acquireGeometry acquirer
      acquireEnvironment acs address acquireFence acquireRecord
  obtain ⟨_,_,_,_,size,_⟩ :=
    MachineState.makeMemoryAccess_sound acquireEnvironment (acquireGeometry.threadId acquirer) .generic raw
      ⟨128,by decide,fun _=>.bits 0⟩ 1 access memory
  refine ⟨raw,access,pointer,memory,size,space,?_⟩
  intro source destination
  rw [←releaseEq] at releaseActual
  rw [acquireEq] at acquireActual
  exact tensormap_fence_guard_iff g _ _ _ _ rs acs access.footprint source destination
    size space releaseActual acquireActual

#print axioms tensormap_fence_guard_iff
#print axioms evalProxyFence_event_in_context
#print axioms eval_tensormap_fences_context_guards
end PTX.Model.ExecutionGraph
