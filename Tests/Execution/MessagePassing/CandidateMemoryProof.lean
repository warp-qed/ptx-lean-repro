import Tests.Execution.MessagePassing.CandidateOrderingProof

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Each actual output byte has its real prior scalar writer. This does
not assign any Observer semantics: it discharges one candidate's payload. -/
theorem positive_written_byte (offset : Fin 8) :
    positiveGraph.toByteGraph.writes (if offset.val<4 then 2 else 3)
      ⟨0,offset.val⟩ (output ⟨0,offset.val⟩) := by
  apply (writes_shape observed (ForwardSingleWriterCandidate.witness observed) 1 42 positive_source _ _ _).mpr
  by_cases lower : offset.val<4
  · apply Or.inl
    refine ⟨by simp [lower],(access_physical 0 42 _ _).mpr ⟨⟨offset.val,lower⟩,?_,?_⟩⟩
    · simp
    · simp [output,lower,Nat.mod_eq_of_lt lower]
  · apply Or.inr
    have bound := offset.isLt
    refine ⟨by simp [lower],(access_physical 1 1 _ _).mpr ⟨⟨offset.val-4,by omega⟩,?_,?_⟩⟩
    · congr 1
      simp
      omega
    · have rem : offset.val%4=offset.val-4 := by omega
      simp [output,lower,rem]

theorem positive_memory_payload (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : positiveGraph.toByteGraph.reads id byte value) :
    ∃ write : Nat, write < id ∧ positiveGraph.toByteGraph.writes write byte value := by
  obtain ⟨operation,found,accessed,selected,physical⟩ := reading
  have bound : id<18 := by
    cases actual : positiveGraph.event? id with
    | none => simp [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,actual] at found
    | some event => exact positive_event_bound id event actual
  change (positiveGraph.event? id).bind Event.memory? = some operation at found
  have flagWritePhysical (physical : (access 1 1).atPhysical memory.layout byte value) :
      positiveGraph.toByteGraph.writes 3 byte value :=
    (writes_shape observed (ForwardSingleWriterCandidate.witness observed) 1 42 positive_source _ _ _).mpr
      (Or.inr ⟨rfl,physical⟩)
  have dataWritePhysical (physical : (access 0 42).atPhysical memory.layout byte value) :
      positiveGraph.toByteGraph.writes 2 byte value :=
    (writes_shape observed (ForwardSingleWriterCandidate.witness observed) 1 42 positive_source _ _ _).mpr
      (Or.inl ⟨rfl,physical⟩)
  have casesid : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
  rcases casesid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [ExecutionGraph.event?,positive_events] at found
  all_goals first | (change none = some operation at found; cases found) | skip
  all_goals change some _ = some operation at found
  all_goals cases found
  all_goals first | (change none=some accessed at selected; cases selected) | skip
  all_goals cases selected
  · exact ⟨3,by decide,flagWritePhysical physical⟩
  · exact ⟨2,by decide,dataWritePhysical physical⟩
  all_goals
    have resolved := observer_access_physical_unique memory.layout _ _ byte value
      (site_resolves _) physical
    rcases resolved with ⟨rfl,rfl⟩
  · exact ⟨2,by decide,positive_written_byte 0⟩
  · exact ⟨2,by decide,positive_written_byte 1⟩
  · exact ⟨2,by decide,positive_written_byte 2⟩
  · exact ⟨2,by decide,positive_written_byte 3⟩
  · exact ⟨3,by decide,positive_written_byte 4⟩
  · exact ⟨3,by decide,positive_written_byte 5⟩
  · exact ⟨3,by decide,positive_written_byte 6⟩
  · exact ⟨3,by decide,positive_written_byte 7⟩

theorem positive_memory : ForwardSingleWriter.Evidence positiveGraph.toByteGraph :=
  {singleWriter := single_writer observed (ForwardSingleWriterCandidate.witness observed) 1 42 positive_source
   payload := fun id byte value reading => Or.inr (positive_memory_payload id byte value reading)}

#print axioms positive_written_byte
#print axioms positive_memory
end PTX.Model.Tests.MessagePassing
