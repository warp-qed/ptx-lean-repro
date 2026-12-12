import Kernels.Elementwise.NativeCompletionFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Only actual ld.param footprints are used; added global aliases of their
physical storage remain allowed. No global-image separation premise is added. -/
theorem parameter_access_allocation (p : Params) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) (answer : ParameterArgument slot)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (parameterAccess p slot answer.encoded answer.size).atPhysical larger.layout byte value) :
    byte.allocation=2 := by
  have original := (extension.memoryAccess_physical_iff ((geometry p).threadId thread) .param
    (BitVec.ofNat 64 (slotOffset slot)) answer.encoded answer.encoded.size _
    (parameter_access_valid (initial:=initial) p thread slot answer.encoded answer.size) byte value).mpr physical
  exact Elementwise.parameter_access_allocation (initial:=initial) p thread slot answer byte value original

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬ (e.toGraph rf co sc).toByteGraph.writes id ⟨2,offset⟩ value := by
  intro writing
  obtain ⟨thread,inside,loaded,j,event,byteEq,payload⟩ :=
    complete_write_source p profile initial xs alpha beta pre larger extension e complete rf co sc id ⟨2,offset⟩ value writing
  have impossible := congrArg PhysicalByte.allocation byteEq
  cases impossible

section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include pre extension complete

theorem parameter_operation_no_race (id : Nat) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterArgument slot)
    (hm : (g).memory? id=some (parameterOperation p thread slot answer)) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=parameter_access_allocation p initial larger extension thread slot answer byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=2 at hb
    subst allocation
    exact complete_parameter_unwritten p profile initial xs alpha beta pre larger extension e complete rf co sc offset write written hw

theorem observer_operation_no_race (id : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  have hm : (g).memory? id=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=observer_access_physical_unique larger.layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial xs alpha beta pre larger extension e complete rf co sc barriers mbarriers
      id write site hs he written hw

theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial xs alpha beta pre larger extension e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hf,x,read,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial xs alpha beta pre larger extension e complete rf co sc barriers mbarriers
      id thread slot answer hm)
  · right
    have hvalid:=hd.2.2.2.2.2
    rw [ho] at hvalid
    rcases hkind with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · have hshape:=actual_global4_shape (initial:=initial) p thread _ x read hvalid.2.1
      constructor
      · simp [inputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · have heq : access=read := (Option.some.inj hr).symm
          subst access;exact hshape.2
        · cases hw
    · have hshape:=actual_global4_shape (initial:=initial) p thread _ (d.alpha*x+d.beta) write hvalid.2.2
      constructor
      · simp [outputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq : access=write := (Option.some.inj hw).symm
          subst access;exact hshape.2
  · exact Or.inl (observer_operation_no_race p profile initial xs alpha beta pre larger extension e complete rf co sc barriers mbarriers
      id site hs he)

theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,a,b,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial xs alpha beta pre larger extension e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial xs alpha beta pre larger extension e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1
end MemoryRegime

#print axioms parameter_access_allocation
#print axioms complete_parameter_unwritten
#print axioms complete_no_mixed_size_race
end Elementwise.NativeFrame
