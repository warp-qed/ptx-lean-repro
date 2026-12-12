import Kernels.Elementwise.NativeGraphSourceFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The full original launch metadata follows from immutable parameter bytes,
without using Consistent or assuming any expected data Oracle. -/
theorem actual_data_accesses (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid (initial:=initial) p thread)
    (sources : ∀ slot,argumentSource (initial:=initial) p slot (d.answers slot))
    (value : ℝ) (read write : MemoryAccess SymbolicByte) (outcome : d.outcome=.active value read write) :
    ∃ inside : index p thread<p.n.toNat,
      read=bufferAccess p .x ⟨index p thread,inside⟩ value (pre.noWrap .x) ∧
      write=bufferAccess p .y ⟨index p thread,inside⟩ (alpha*value+beta) (pre.noWrap .y) := by
  obtain ⟨hx,hy,hn,ha,hb⟩ := data_parameters_of_sources p initial xs alpha beta pre thread d valid sources
  have accesses := valid.2.2.2.2.2
  rw [outcome] at accesses
  have inside := active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using accesses.1)
  have word : (indexWord p thread).toNat=index p thread := index_word_no_wrap p thread pre.indexNoWrap
  refine ⟨inside,?_,?_⟩
  · have original : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread)
        .global (elementAddress p .x (index p thread)) ⟨4,by decide,realBytes .f32 value⟩ 4=.ok read := by
      simpa only [hx,word,elementAddress,Params.pointer,Nat.mul_comm] using accesses.2.1
    exact Except.ok.inj (original.symm.trans (buffer_access_valid p initial xs alpha beta pre thread .x ⟨index p thread,inside⟩ value))
  · have outputAccess := accesses.2.2
    rw [ha,hb] at outputAccess
    have original : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread)
        .global (elementAddress p .y (index p thread)) ⟨4,by decide,realBytes .f32 (alpha*value+beta)⟩ 4=.ok write := by
      simpa only [hy,ha,hb,word,elementAddress,Params.pointer,Nat.mul_comm] using outputAccess
    exact Except.ok.inj (original.symm.trans (buffer_access_valid p initial xs alpha beta pre thread .y ⟨index p thread,inside⟩ (alpha*value+beta)))

theorem buffer_physical (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (buffer : Buffer) (i : Fin p.n.toNat) (stored : ℝ) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p buffer i stored (pre.noWrap buffer)).atPhysical larger.layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=realBytes .f32 stored j := by
  let thread := outputThread p pre.geometry.2.2.2.1 pre.coverage i
  have original := (extension.memoryAccess_physical_iff ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) ⟨4,by decide,realBytes .f32 stored⟩ 4 _
    (buffer_access_valid p initial xs alpha beta pre thread buffer i stored) byte value).mpr physical
  exact buffer_access_physical p initial xs alpha beta pre buffer i stored byte value original

/-- Every enlarged candidate write is an original checked Y write. Extra
allocation metadata cannot redirect program data into new or parameter bytes. -/
theorem complete_write_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (inside : index p thread<p.n.toNat) (loaded : ℝ) (j : Fin 4),
      (e.toGraph rf co sc).event? id=some
        (outputEvent p thread (bufferAccess p .y ⟨index p thread,inside⟩ (alpha*loaded+beta) (pre.noWrap .y))) ∧
      byte=⟨1,4*index p thread+j.val⟩ ∧ value=realBytes .f32 (alpha*loaded+beta) j := by
  obtain ⟨operation,found,accessed,selected,physical⟩ := writing
  rcases complete_event_memory_cases p profile initial xs alpha beta pre larger extension e complete rf co sc id operation found with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,valid,sources,final,loaded,read,write,outcome,kind⟩ | ⟨site,member,rfl,event⟩
  · cases selected
  · rcases kind with ⟨rfl,event⟩ | ⟨rfl,event⟩
    · cases selected
    · cases selected
      obtain ⟨inside,readEq,writeEq⟩ := actual_data_accesses p initial xs alpha beta pre thread d valid sources.1 loaded read accessed outcome
      rw [writeEq] at event physical
      obtain ⟨j,byteEq,valueEq⟩ := buffer_physical p initial xs alpha beta pre larger extension .y
        ⟨index p thread,inside⟩ (alpha*loaded+beta) byte value physical
      exact ⟨thread,inside,loaded,j,event,byteEq,valueEq⟩
  · cases selected

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (x : ℝ)
      (read write : MemoryAccess SymbolicByte),d.valid (initial:=initial) p thread ∧ d.launchAndQueries (initial:=initial) p (e.execution.oracle thread) ∧ d.outcome=.active x read write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (d.yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 (d.alpha*x+d.beta)⟩ 4=.ok write ∧
      write.atPhysical larger.layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial xs alpha beta pre larger extension e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hfinal,x,read,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases hkind with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · have heq : access=write := (Option.some.inj hw).symm
      subst access
      have hv:=hd.2.2.2.2.2
      rw [ho] at hv
      exact ⟨thread,d,x,read,write,hd,ha,ho,hfinal,he,hv.2.2,hphysical⟩
  · cases hw

#print axioms complete_write_global_access
#print axioms actual_data_accesses
#print axioms buffer_physical
#print axioms complete_write_source
end
end Elementwise.NativeFrame
