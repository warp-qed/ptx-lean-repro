import Tests.Execution.MessagePassing.OrderingProof

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (e : ObservedExecution kernel) (witness : ConsistencyWitness) (flag data : BitVec 32)
    (source : e.execution.events = writerEvents ++ readerEvents flag data)
local notation "g" => witness.graph e
include source

/-- The same-address generic leg is checked byte by byte on the actual
integrated base. Byte causality is not closed transitively. -/
theorem publication_data_cause (ordered : witness.base e 2 7) (i : Fin 4) :
    witness.cause e ⟨0,i.val⟩ 2 7 := by
  have writing : (g).memory? 2=some dataWrite := by
    rw [operation_lookup e witness flag data source]
    rfl
  have reading := reader_memory e witness flag data source 0
  have writerAddress : (g).accessesAddress 2 ((access 0 data).footprint.byteAt i) ⟨0,i.val⟩ := by
    refine ⟨?_,dataWrite,access 0 42,writing,Or.inr rfl,?_⟩
    · change memory.layout _ = _
      simpa using access_resolves 0 data i
    · exact (access 0 data).footprint.at_mem i
  have readerAddress : (g).accessesAddress 7 ((access 0 data).footprint.byteAt i) ⟨0,i.val⟩ :=
    ⟨by change memory.layout _ = _; simpa using access_resolves 0 data i,
      dataRead data,access 0 data,reading,Or.inl rfl,(access 0 data).footprint.at_mem i⟩
  change (g).wgmmaAwareCause witness.barriers witness.mbarriers ⟨0,i.val⟩ 2 7
  exact Or.inl (Or.inl (Or.inl (Or.inl
    ⟨_,_,.generic,.generic,writerAddress,readerAddress,⟨dataWrite,writing,rfl⟩,
      ⟨dataRead data,reading,rfl⟩,Or.inl ⟨Or.inl ⟨rfl,ordered⟩,rfl,rfl,ordered⟩⟩)))

theorem data_read_physical (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (g).toByteGraph.reads 7 byte value) :
    ∃ i : Fin 4, byte=⟨0,i.val⟩ ∧ value=integerBytes 4 data i := by
  obtain ⟨operation,found,accessed,selected,physical⟩ := reading
  have same := Option.some.inj (found.symm.trans (reader_memory e witness flag data source 0))
  subst operation
  cases selected
  simpa using (access_physical 0 data byte value).mp physical

theorem data_readonly (byte : PhysicalByte) (value : SymbolicByte) :
    ¬ (g).toByteGraph.writes 7 byte value := by
  rw [writes_shape e witness flag data source]
  rintro (⟨impossible,_⟩ | ⟨impossible,_⟩) <;> cases impossible

theorem data_untainted (ordered : witness.base e 2 7) (i : Fin 4) :
    ¬ (g).toByteGraph.tainted (g).po (witness.cause e) 7 ⟨0,i.val⟩ := by
  have incoming : ∀ byte value, (g).toByteGraph.reads 7 byte value →
      ∀ write written, (g).toByteGraph.writes write byte written → witness.cause e byte write 7 := by
    intro byte value reading write written writing
    obtain ⟨j,rfl,_⟩ := data_read_physical e witness flag data source byte value reading
    have same := (single_writer e witness flag data source write 2 _ written _ writing
      (data_write_bytes e witness flag data source j)).1
    subst write
    exact publication_data_cause e witness flag data source ordered j
  have noRace := ByteGraph.readonly_no_race_of_incoming_causes (g).toByteGraph (g).po
    (witness.cause e) 7 (data_readonly e witness flag data source) incoming
  rintro (⟨write,value,writing,race,_⟩ | ⟨x,y,vx,vy,left,right,race,_⟩)
  · exact (noRace write).1 race
  · exact no_write_write_race e witness flag data source x y _ vx vy left right race

theorem publication_data_value (checks : CandidateConstraints e witness)
    (complete : e.execution.Complete) (published : flag=1) : data=42 := by
  have ordered := publication_data_base e witness flag data source checks complete published
  have laws := checks.memory (no_mixed e complete witness)
  apply integerBytes_injective 4
  intro i
  apply ByteGraph.observer_value_of_latest (g).toByteGraph (g).po (witness.cause e)
    laws.sources laws.values laws.writeBeforeRead 7 2 ⟨0,i.val⟩
    (integerBytes 4 data i) (integerBytes 4 (42 : BitVec 32) i)
    (data_read_bytes e witness flag data source i)
    (data_untainted e witness flag data source ordered i)
    (data_write_bytes e witness flag data source i)
  · intro value writing
    exact (single_writer e witness flag data source 2 2 _ value _ writing
      (data_write_bytes e witness flag data source i)).2
  · exact publication_data_cause e witness flag data source ordered i
  · intro selected existsSource
    cases selected with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 _ 2 _
        (data_write_bytes e witness flag data source i))
    | event id =>
        obtain ⟨value,writing⟩ := existsSource
        have same := (single_writer e witness flag data source id 2 _ value _ writing
          (data_write_bytes e witness flag data source i)).1
        exact Or.inl (congrArg WriteSource.event same)

omit source in
/-- Arbitrary Oracle, arbitrary finite fuel, arbitrary actual Observer domain
and the SAME complete unified consistency witness. -/
theorem universal_message_passing (observed : ObservedExecution kernel)
    (consistent : Consistent observed) (complete : observed.execution.Complete) :
    (observed.execution.finalState (coord 1)).registers 1=some (.bits 32 1) →
    (observed.execution.finalState (coord 1)).registers 2=some (.bits 32 42) := by
  obtain ⟨flag,data,final,source⟩ := complete_source observed.execution complete
  obtain ⟨witness,checks⟩ := consistent.witness
  rw [final]
  have flagRegister : (exitState 1 (reader5 flag data)).registers 1=some (.bits 32 flag) := by rfl
  have dataRegister : (exitState 1 (reader5 flag data)).registers 2=some (.bits 32 data) := by rfl
  rw [flagRegister,dataRegister]
  intro published
  have flagValue : flag=1 := eq_of_heq (Scalar.bits.inj (Option.some.inj published)).2
  rw [publication_data_value observed witness flag data source checks complete flagValue]

#print axioms publication_data_cause
#print axioms publication_data_value
#print axioms universal_message_passing
end PTX.Model.Tests.MessagePassing
