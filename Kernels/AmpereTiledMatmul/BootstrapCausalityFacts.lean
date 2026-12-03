import Kernels.AmpereTiledMatmul.BootstrapEventKinds
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

theorem allowed_memory_attributes (event : Event SymbolicByte) (allowed : kindAllowed event.kind=true)
    (op : MemoryOperation SymbolicByte) (hm : event.memory?=some op) :
    op.attributes.proxy=.generic ∧
      (op.attributes.semantics=.weak ∨ op.attributes.semantics=.relaxed) := by
  cases hk : event.kind <;> simp only [Event.memory?,hk,reduceCtorEq] at hm
  cases hm
  simpa only [kindAllowed,hk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using allowed

theorem allowed_no_fence (event : Event SymbolicByte) (allowed : kindAllowed event.kind=true)
    (sem : FenceSemantics) (scope : Scope) : event.kind≠.fence sem scope := by
  intro eq
  rw [eq] at allowed
  cases allowed

theorem allowed_no_proxy_fence (event : Event SymbolicByte) (allowed : kindAllowed event.kind=true)
    (fence : ProxyFence) : event.kind≠.proxyFence fence := by
  intro eq
  rw [eq] at allowed
  cases allowed

theorem allowed_no_alias_fence (event : Event SymbolicByte) (allowed : kindAllowed event.kind=true) :
    event.kind≠.aliasFence := by
  intro eq
  rw [eq] at allowed
  cases allowed

theorem allowed_no_release (event : Event SymbolicByte) (allowed : kindAllowed event.kind=true) :
    event.hasRelease=false := by
  cases hk : event.kind <;> simp only [Event.hasRelease,hk]
  case memory op=>
    have attrs:=allowed_memory_attributes event allowed op (by simp only [Event.memory?,hk])
    rcases attrs.2 with h | h <;> simp [h]
  case fence sem scope=>
    exact False.elim (allowed_no_fence event allowed sem scope hk)
  case mbarrier record=>
    rw [hk] at allowed
    cases allowed

theorem graph_no_release (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) :
    event.hasRelease=false ∧ ¬event.releaseFence := by
  have allowed:=graph_kind_allowed profile id event he
  exact ⟨allowed_no_release event allowed,by
    rintro ⟨sem,scope,hkind,_⟩
    exact allowed_no_fence event allowed sem scope hkind⟩

theorem graph_no_ordinary_release (profile : MachineProfile) (first write : Nat) :
    ¬(graph profile).ordinaryReleasePattern first write := by
  rintro (⟨_,_,event,he,hr⟩ | ⟨_,_,hpath⟩)
  · rw [(graph_no_release profile first event he).1] at hr
    cases hr
  · rcases hpath with ⟨event,he,hf⟩ | ⟨_,event,op,access,he,_,_,hr⟩
    · exact (graph_no_release profile first event he).2 hf
    · rw [(graph_no_release profile first event he).1] at hr
      cases hr

theorem graph_no_async_release (profile : MachineProfile) (first write : Nat) :
    ¬(graph profile).asyncReleasePattern first write := by
  rintro ⟨issue,event,_,_,_,he,hf⟩
  exact (graph_no_release profile first event he).2 hf

theorem graph_no_copy_release_sw (profile : MachineProfile) (matching : MBarrierMatching)
    (first last : Nat) :
    ¬(graph profile).copyAwareAcquireReleaseSW matching first last := by
  rintro ⟨write,read,release,_⟩
  rcases release with h | h
  · exact graph_no_ordinary_release profile first write h
  · exact graph_no_async_release profile first write h

theorem graph_no_ordinary_acquire_release_sw (profile : MachineProfile) (first last : Nat) :
    ¬(graph profile).acquireReleaseSW first last := by
  rintro ⟨write,read,release,_⟩
  exact graph_no_ordinary_release profile first write release

theorem graph_no_sc (profile : MachineProfile) : ∀ id,¬(graph profile).isSC id := by
  rintro id ⟨event,he,scope,hkind⟩
  exact allowed_no_fence event (graph_kind_allowed profile id event he) .sc scope hkind

theorem graph_sc_structure (profile : MachineProfile) : (graph profile).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id path
    cases path with
    | edge h=>cases h
    | tail _ h=>cases h
  · intro x y h
    cases h
  · intro x y distinct first last strong
    exact False.elim (graph_no_sc profile x first)

theorem graph_rf_endpoints (profile : MachineProfile) : (graph profile).rfEndpoints := by
  intro byte source read h
  cases h
theorem graph_co_endpoints (profile : MachineProfile) : (graph profile).coEndpoints := by
  intro byte source target h
  cases h

#print axioms allowed_memory_attributes
#print axioms allowed_no_fence
#print axioms allowed_no_proxy_fence
#print axioms allowed_no_alias_fence
#print axioms allowed_no_release
#print axioms graph_no_release
#print axioms graph_no_ordinary_release
#print axioms graph_no_async_release
#print axioms graph_no_copy_release_sw
#print axioms graph_no_ordinary_acquire_release_sw
#print axioms graph_no_sc
#print axioms graph_sc_structure
#print axioms graph_rf_endpoints
#print axioms graph_co_endpoints
end AmpereTiledMatmul.ParameterDependencyForward
