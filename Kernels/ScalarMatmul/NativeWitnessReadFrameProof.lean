import Kernels.ScalarMatmul.NativeWitnessOrderFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Recover an original physical lookup only for an actual source read.
The complete enlarged Observer graph itself is never projected away. -/
theorem witness_program_read_original (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (found : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some event)
    (thread : ThreadCoord (geometry p)) (member : event∈(witnessData p initial a b pre thread).events p thread)
    (op : MemoryOperation SymbolicByte) (memoryEvent : event.memory?=some op)
    (access : MemoryAccess SymbolicByte) (selected : op.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte) (physical : access.atPhysical larger.layout byte value) :
    access.atPhysical (memory p).layout byte value := by
  have memoryFound : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).memory? id=some op := by
    simp only [ExecutionGraph.memory?,found,Option.bind_some,memoryEvent]
  rcases complete_event_memory_cases p profile initial a b pre larger extension
    (witnessObserved p profile initial a b pre larger domain)
    (witness_execution_complete p profile initial a b pre larger extension) rf co sc id op memoryFound with
    ⟨actual,slot,answer,rfl⟩ | ⟨actual,data,valid,args,final,history,write,outcome,kind⟩ | ⟨site,siteMember,rfl,observer⟩
  · cases selected
    exact (extension.memoryAccess_physical_iff ((geometry p).threadId actual) .param
      (BitVec.ofNat 64 (slotOffset slot)) answer.encoded answer.encoded.size _
      (parameter_access_valid p actual slot answer.encoded answer.size) byte value).mpr physical
  · rcases kind with ⟨point,raw,loaded,read,made,rfl,readEvent⟩ | ⟨rfl,writeEvent⟩
    · cases selected
      exact (extension.memoryAccess_physical_iff ((geometry p).threadId actual) .global raw
        ⟨4,by decide,realBytes .f32 loaded⟩ 4 access made byte value).mpr physical
    · cases selected
  · have same : event=observerEvent (geometry p).launch site
        (resultMemory p initial a b site.physical) := Option.some.inj (found.symm.trans observer)
    obtain ⟨point,origin⟩ := data_event_origin_program p thread _ event member
    rw [same] at origin
    cases origin

theorem witness_read_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.reads id byte value) :
    (byte.allocation≠2 ∧ value=initial byte) ∨
    (∃ site∈domain.sites,
      ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (resultMemory p initial a b site.physical)) ∧
      byte=site.physical ∧ value=resultMemory p initial a b byte) := by
  let e:=witnessObserved p profile initial a b pre larger domain
  let g:=e.toGraph rf co sc
  obtain ⟨op,hm,access,hread,hphysical⟩:=h
  change g.memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have hmemory : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using hm
    rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hmemory
    · have original := witness_program_read_original p profile initial a b pre larger extension domain
        rf co sc id event he thread ht op hmemory access hread byte value hphysical
      exact Or.inl (ScalarMatmul.witness_data_read_initial p initial a b pre thread event ht op hmemory access hread byte value original)
    · cases hmemory
    · cases hmemory
      cases hread
      have hb:=observer_access_physical_unique larger.layout site (resultMemory p initial a b site.physical)
        byte value (e.domain.resolved site hs) hphysical
      refine Or.inr ⟨site,hs,?_,hb.1,?_⟩
      · rfl
      · simpa only [hb.1] using hb.2

#print axioms witness_program_read_original
#print axioms witness_read_partition


end
end ScalarMatmul.NativeFrame
