import Kernels.SimpleMegakernel.NativeWitnessFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- Proof-side source choice for this actual RMW witness. Extra physical
bytes outside the three actual four-byte cells choose initialization. -/
def selectedSource (byte : PhysicalByte) (read : Nat) : WriteSource :=
  if byte.offset<4 then SimpleMegakernel.Unified.selectedSource byte read else .initial

section WitnessReadValues
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial larger domain
local notation "g" => ObservedExecution.toGraph (fixture) rf co sc
include pre extension

theorem witness_parameter_physical_index (slot : Fin 3) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess slot (parameterPointer p slot.val)).atPhysical larger.layout byte value) :
    ∃ i : Fin 8,byte=⟨3,8*slot.val+i.val⟩ ∧ value=integerBytes 8 (parameterPointer p slot.val) i := by
  obtain ⟨i,mapped,payload⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have old := parameter_byte_resolves p slot (parameterPointer p slot.val) i
  have same := Option.some.inj ((extension.layout _ _ old).symm.trans mapped)
  exact ⟨i,same.symm,payload.symm⟩

/-- All added Observer reads,including arbitrary allocation identities and
unused offsets,are justified by W0 or the actual final cell writer. -/
theorem witness_observer_payload (read : Nat) (afterCompletion : 16≤read) (byte : PhysicalByte) :
    (selectedSource byte read=.initial ∧ initial byte=resultMemory initial byte) ∨
    (∃ write,selectedSource byte read=.event write ∧
      (g).toByteGraph.writes write byte (resultMemory initial byte)) := by
  have not5 : read≠5 := by omega
  have not12 : read≠12 := by omega
  by_cases bounds : byte.offset<4
  · rcases byte with ⟨allocation,offset⟩
    let i : Fin 4 := ⟨offset,bounds⟩
    cases allocation with
    | zero =>
      refine Or.inr ⟨12,?_,?_⟩
      · simp [selectedSource,SimpleMegakernel.Unified.selectedSource,bounds,not5,not12]
      · simpa [resultMemory,bounds,witnessTicket] using
          (witness_write_bytes p profile initial pre larger extension domain rf co sc 1 i).1
    | succ allocation =>
      cases allocation with
      | zero =>
        refine Or.inr ⟨6,?_,?_⟩
        · simp [selectedSource,SimpleMegakernel.Unified.selectedSource,bounds]
        · simpa [resultMemory,bounds,witnessJobCell,jobValue,SimpleMegakernel.Unified.allocation] using
            (witness_write_bytes p profile initial pre larger extension domain rf co sc 0 i).2
      | succ allocation =>
        cases allocation with
        | zero =>
          refine Or.inr ⟨13,?_,?_⟩
          · simp [selectedSource,SimpleMegakernel.Unified.selectedSource,bounds]
          · simpa [resultMemory,bounds,witnessJobCell,jobValue,SimpleMegakernel.Unified.allocation] using
              (witness_write_bytes p profile initial pre larger extension domain rf co sc 1 i).2
        | succ allocation =>
          exact Or.inl ⟨by simp [selectedSource,SimpleMegakernel.Unified.selectedSource,bounds],
            by simp [resultMemory,bounds]⟩
  · exact Or.inl ⟨by simp [selectedSource,bounds],by simp [resultMemory,bounds]⟩

theorem witness_read_values (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) :
    (selectedSource byte id=.initial ∧ initial byte=value) ∨
    (∃ write,selectedSource byte id=.event write ∧ (g).toByteGraph.writes write byte value) := by
  obtain ⟨op,hop,access,hr,hphysical⟩:=h
  rcases witness_memory_cases p profile initial pre larger extension domain rf co sc id op hop with
    ⟨t,slot,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨t,hid,rfl⟩ | ⟨site,hs,hid,rfl⟩
  · cases hr
    obtain ⟨i,rfl,rfl⟩ := witness_parameter_physical_index p initial pre larger extension slot byte value hphysical
    exact Or.inl ⟨by simp [selectedSource,SimpleMegakernel.Unified.selectedSource],pre_parameter_slot p initial pre slot i⟩
  · have he := Option.some.inj hr
    subst access
    obtain ⟨i,rfl,rfl⟩ := cell_physical_index p initial pre larger extension .counter (witnessTicket t) byte value hphysical
    fin_cases t
    · subst id
      exact Or.inl ⟨by simp [selectedSource,SimpleMegakernel.Unified.selectedSource,SimpleMegakernel.Unified.allocation,i.isLt],pre.counterZero i⟩
    · subst id
      exact Or.inr ⟨5,by simp [selectedSource,SimpleMegakernel.Unified.selectedSource,SimpleMegakernel.Unified.allocation,i.isLt],
        (witness_write_bytes p profile initial pre larger extension domain rf co sc 0 i).1⟩
  · cases hr
  · cases hr
    have same := observer_access_physical_unique larger.layout site (resultMemory initial site.physical)
      byte value (domain.resolved site hs) hphysical
    rw [same.1,same.2]
    exact witness_observer_payload p profile initial pre larger extension domain rf co sc id hid site.physical

theorem witness_rank_source_exists (byte : PhysicalByte) (source : WriteSource) (rank : Nat)
    (h : witnessSourceRank byte source rank) : (g).toByteGraph.sourceExists byte source := by
  rcases h with ⟨rfl,_⟩ | ⟨hi,h⟩
  · exact ⟨initial byte,rfl⟩
  · let i : Fin 4:=⟨byte.offset,hi⟩
    rcases byte with ⟨allocation,offset⟩
    rcases h with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩
    all_goals dsimp only at ha;subst allocation
    · exact ⟨_,(witness_write_bytes p profile initial pre larger extension domain rf co sc 0 i).1⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre larger extension domain rf co sc 1 i).1⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre larger extension domain rf co sc 0 i).2⟩
    · exact ⟨_,(witness_write_bytes p profile initial pre larger extension domain rf co sc 1 i).2⟩

theorem witness_write_rank (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.writes id byte value) :
    ∃ rank,0<rank ∧ witnessSourceRank byte (.event id) rank := by
  obtain ⟨i,hi,h⟩:=witness_write_cases p profile initial pre larger extension domain rf co sc id byte value h
  have hbound : byte.offset<4 := by rw [hi];exact i.isLt
  rcases h with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inl ⟨ha,rfl,rfl⟩⟩⟩
  · exact ⟨2,by decide,Or.inr ⟨hbound,Or.inr (Or.inl ⟨ha,rfl,rfl⟩)⟩⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inr (Or.inr (Or.inl ⟨ha,rfl,rfl⟩))⟩⟩
  · exact ⟨1,by decide,Or.inr ⟨hbound,Or.inr (Or.inr (Or.inr ⟨ha,rfl,rfl⟩))⟩⟩


theorem witness_read_position (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (g).toByteGraph.reads id byte value) :
    byte.allocation=3 ∨ (byte.allocation=0 ∧ id=5) ∨
      (byte.allocation=0 ∧ id=12) ∨ (16 ≤ id) := by
  obtain ⟨operation,found,access,selected,physical⟩ := h
  rcases witness_memory_cases p profile initial pre larger extension domain rf co sc id operation found with
    ⟨t,slot,_,rfl⟩ | ⟨t,index,rfl⟩ | ⟨t,_,rfl⟩ | ⟨site,member,index,rfl⟩
  · cases selected
    exact Or.inl (parameter_access_allocation p larger extension slot (parameterPointer p slot.val) byte value physical)
  · cases selected
    obtain ⟨i,same,_⟩ := cell_physical_index p initial pre larger extension .counter (witnessTicket t) byte value physical
    have allocation : byte.allocation=0 := congrArg PhysicalByte.allocation same
    fin_cases t
    · exact Or.inr (Or.inl ⟨allocation,index⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨allocation,index⟩))
  · cases selected
  · exact Or.inr (Or.inr (Or.inr index))
end WitnessReadValues

#print axioms witness_observer_payload
#print axioms witness_read_values
#print axioms witness_rank_source_exists
#print axioms witness_write_rank
#print axioms witness_read_position
end SimpleMegakernel.Unified.NativeFrame
