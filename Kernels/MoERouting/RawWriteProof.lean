import Kernels.MoERouting.MemoryEventsProof
import Kernels.MoERouting.ActiveAccessProof

namespace MoERouting.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Proof-side static address facts already present in the original Pre.
This record is not part of KernelLaunch,Pre,Consistent or source admission;
the pipeline derives it from its original Config.Valid. No data values or
local consistency are required to identify actual write regions. -/
structure AddressFacts (p : Params) : Prop where
  aligned : ∀ buffer,0<p.n.toNat → (p.pointer buffer).toNat%4=0
  arenaValid : p.arena.Valid
  indexNoWrap : p.grid*p.block≤2^32
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64

theorem address_buffer_layout (p : Params) (facts : AddressFacts p)
    (buffer : Buffer)
    (delta : Nat) (hdelta : delta<4*p.n.toNat) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  cases buffer with
  | score0=>
    have h:=p.arena.layout_buffer_byte facts.arenaValid 0 delta hdelta
    simpa [memory,Params.arena,MoEPipeline.Arena.globalLayout,MoEPipeline.allocation,Params.pointer,allocation] using h
  | score1=>
    have h:=p.arena.layout_buffer_byte facts.arenaValid 1 delta hdelta
    simpa [memory,Params.arena,MoEPipeline.Arena.globalLayout,MoEPipeline.allocation,Params.pointer,allocation] using h
  | route=>
    have h:=p.arena.layout_buffer_byte facts.arenaValid 2 delta hdelta
    simpa [memory,Params.arena,MoEPipeline.Arena.globalLayout,MoEPipeline.allocation,Params.pointer,allocation] using h

theorem address_buffer_byte_resolves (p : Params) (facts : AddressFacts p)
    (buffer : Buffer)
    (i : Fin p.n.toNat) (bytes : Fin 4 → SymbolicByte) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i bytes (facts.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  rw [buffer_byte_address]
  simpa only [Nat.add_assoc] using address_buffer_layout p facts buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)

theorem address_buffer_access_physical (p : Params) (facts : AddressFacts p)
    (buffer : Buffer)
    (i : Fin p.n.toNat) (bytes : Fin 4 → SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i bytes (facts.noWrap buffer)).atPhysical (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=address_buffer_byte_resolves p facts buffer i bytes j
  exact ⟨j,Option.some.inj (hl.symm.trans hr),hv.symm⟩

theorem address_buffer_access_valid (p : Params) (facts : AddressFacts p)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,bytes⟩ 4=
      .ok (bufferAccess p buffer i bytes (facts.noWrap buffer)) := by
  have positive : 0<p.n.toNat := by have hi:=i.isLt;omega
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (facts.noWrap buffer)]
    simp [Nat.add_mod,facts.aligned buffer positive]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (facts.noWrap buffer)]
    simp [Nat.add_mod,facts.aligned buffer positive]
  · intro j
    have hj : j.val<4:=j.isLt
    have hj64 : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hj64]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i bytes (facts.noWrap buffer)).footprint.byteAt j)).isSome=true
    rw [address_buffer_byte_resolves p facts buffer i bytes j];rfl

theorem address_data_parameters (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (hd : d.valid p thread) (ha : d.launchAndQueries p (e.execution.oracle thread)) :
    d.leftPtr=p.score0 ∧ d.rightPtr=p.score1 ∧ d.outputPtr=p.route ∧ d.n=p.n := by
  refine ⟨?_,?_,?_,?_⟩
  · apply scalar_bits_injective 64
    exact hd.1.symm.trans (ha.1 0)
  · apply scalar_bits_injective 64
    exact hd.2.1.symm.trans (ha.1 1)
  · apply scalar_bits_injective 64
    exact hd.2.2.1.symm.trans (ha.1 2)
  · apply scalar_bits_injective 32
    exact hd.2.2.2.1.symm.trans (ha.1 3)

theorem address_active_accesses (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p (e.execution.oracle thread))
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active left right read0 read1 write) :
    ∃ hi : index p thread<p.n.toNat,
      read0=bufferAccess p .score0 ⟨index p thread,hi⟩ (realBytes .f32 left) (facts.noWrap .score0) ∧
      read1=bufferAccess p .score1 ⟨index p thread,hi⟩ (realBytes .f32 right) (facts.noWrap .score1) ∧
      write=bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord left right)) (facts.noWrap .route) := by
  obtain ⟨hl,hr,hout,hn⟩:=
    address_data_parameters p facts profile initial e complete thread d hd ha
  have hv:=hd.2.2.2.2
  rw [ho] at hv
  have hindex : index p thread<p.n.toNat :=
    active_index_lt p thread facts.indexNoWrap (by simpa only [hn] using hv.1)
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread facts.indexNoWrap
  refine ⟨hindex,?_,?_,?_⟩
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score0 (index p thread)) ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 := by
      simpa only [hl,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.1
    exact Except.ok.inj (hactual.symm.trans (address_buffer_access_valid p facts thread
      .score0 ⟨index p thread,hindex⟩ (realBytes .f32 left)))
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score1 (index p thread)) ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 := by
      simpa only [hr,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.2.1
    exact Except.ok.inj (hactual.symm.trans (address_buffer_access_valid p facts thread
      .score1 ⟨index p thread,hindex⟩ (realBytes .f32 right)))
  · have enc : encodeInteger .w32 (routeWord left right)=⟨4,by decide,integerBytes 4 (routeWord left right)⟩ := by rfl
    have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .route (index p thread))
        ⟨4,by decide,integerBytes 4 (routeWord left right)⟩ 4=.ok write := by
      have h := hv.2.2.2
      rw [enc] at h
      simpa only [hout,hword,elementAddress,Params.pointer,Nat.mul_comm] using h
    exact Except.ok.inj (hactual.symm.trans (address_buffer_access_valid p facts thread
      .route ⟨index p thread,hindex⟩ (integerBytes 4 (routeWord left right))))

theorem address_write_allocation (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨thread,d,left,right,read0,read1,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc id byte value h
  obtain ⟨hi,hr0,hr1,hw⟩:=address_active_accesses p facts profile initial e complete
    thread d hd ha left right read0 read1 write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=address_buffer_access_physical p facts .route
    ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

#print axioms address_buffer_layout
#print axioms address_buffer_byte_resolves
#print axioms address_buffer_access_physical
#print axioms address_buffer_access_valid
#print axioms address_data_parameters
#print axioms address_active_accesses
#print axioms address_write_allocation
end MoERouting.HistoryTrace
