import Kernels.MoERouting.NativeGraphSourceFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem data_parameters (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (d : ThreadData) (valid : d.valid p thread) (answers : d.launchAndQueries p oracle) :
    d.leftPtr=p.score0 ∧ d.rightPtr=p.score1 ∧ d.outputPtr=p.route ∧ d.n=p.n := by
  refine ⟨?_,?_,?_,?_⟩
  · exact scalar_bits_injective 64 (valid.1.symm.trans (answers.1 0))
  · exact scalar_bits_injective 64 (valid.2.1.symm.trans (answers.1 1))
  · exact scalar_bits_injective 64 (valid.2.2.1.symm.trans (answers.1 2))
  · exact scalar_bits_injective 32 (valid.2.2.2.1.symm.trans (answers.1 3))

/-- Immutable launch bytes determine all three data pointers and N, before
using memory consistency or claiming any score value equals its input. -/
theorem actual_data_accesses (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p oracle)
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active left right read0 read1 write) :
    ∃ hi : index p thread<p.n.toNat,
      read0=bufferAccess p .score0 ⟨index p thread,hi⟩ (realBytes .f32 left) (pre.noWrap .score0) ∧
      read1=bufferAccess p .score1 ⟨index p thread,hi⟩ (realBytes .f32 right) (pre.noWrap .score1) ∧
      write=bufferAccess p .route ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) (pre.noWrap .route) := by
  obtain ⟨hl,hr,hout,hn⟩:=data_parameters p thread oracle d hd ha
  have hv:=hd.2.2.2.2
  rw [ho] at hv
  have hindex : index p thread<p.n.toNat :=
    active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using hv.1)
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread pre.indexNoWrap
  refine ⟨hindex,?_,?_,?_⟩
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score0 (index p thread)) ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 := by
      simpa only [hl,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .score0 ⟨index p thread,hindex⟩ (realBytes .f32 left)))
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score1 (index p thread)) ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 := by
      simpa only [hr,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .score1 ⟨index p thread,hindex⟩ (realBytes .f32 right)))
  · have enc : encodeInteger .w32 (routeWord left right)=⟨4,by decide,integerBytes 4 (routeWord left right)⟩ := by rfl
    have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .route (index p thread))
        ⟨4,by decide,integerBytes 4 (routeWord left right)⟩ 4=.ok write := by
      have h := hv.2.2.2
      rw [enc] at h
      simpa only [hout,hword,elementAddress,Params.pointer,Nat.mul_comm] using h
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .route ⟨index p thread,hindex⟩ (integerBytes 4 (routeWord left right))))

/-- The entire old allocated payload remains exact in the enlarged layout.
This covers both arbitrary real scores and the actual integer route word. -/
theorem buffer_physical (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin p.n.toNat) (payload : Fin 4 → SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p buffer i payload (pre.noWrap buffer)).atPhysical larger.layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=payload j := by
  let thread:=outputThread p pre.geometry.2.2.2.1 pre.coverage i
  have original:=(extension.memoryAccess_physical_iff ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) ⟨4,by decide,payload⟩ 4 _
    (buffer_access_valid p initial score0 score1 pre thread buffer i payload) byte value).mpr physical
  exact buffer_access_physical p initial score0 score1 pre buffer i payload byte value original

/-- All writes in the full enlarged graph are actual original route stores.
New global observers, including aliases of other arena buffers, add no write. -/
theorem complete_write_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (inside : index p thread<p.n.toNat) (left right : ℝ) (j : Fin 4),
      (e.toGraph rf co sc).event? id=some (outputEvent p thread
        (bufferAccess p .route ⟨index p thread,inside⟩ (integerBytes 4 (routeWord left right)) (pre.noWrap .route))) ∧
      byte=⟨2,4*index p thread+j.val⟩ ∧ value=integerBytes 4 (routeWord left right) j := by
  obtain ⟨op,found,access,selected,physical⟩:=writing
  rcases complete_event_memory_cases p profile initial score0 score1 pre larger extension e complete rf co sc id op found with
    ⟨thread,slot,answer,rfl⟩|⟨thread,d,valid,answers,final,left,right,read0,read1,write,outcome,case⟩|⟨site,inside,rfl,event⟩
  · cases selected
  · rcases case with ⟨rfl,event⟩|⟨rfl,event⟩|⟨rfl,event⟩
    · cases selected
    · cases selected
    · cases selected
      obtain ⟨inside,_,_,writeEq⟩:=actual_data_accesses p initial score0 score1 pre thread (e.execution.oracle thread) d valid answers left right read0 read1 access outcome
      rw [writeEq] at event physical
      obtain ⟨j,byteEq,valueEq⟩:=buffer_physical p initial score0 score1 pre larger extension .route
        ⟨index p thread,inside⟩ (integerBytes 4 (routeWord left right)) byte value physical
      exact ⟨thread,inside,left,right,j,event,byteEq,valueEq⟩
  · cases selected

#print axioms actual_data_accesses
#print axioms buffer_physical
#print axioms complete_write_source
end MoERouting.NativeFrame
