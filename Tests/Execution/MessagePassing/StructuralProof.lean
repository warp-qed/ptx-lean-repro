import Tests.Execution.MessagePassing.LookupProof

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (e : ObservedExecution kernel) (witness : ConsistencyWitness) (flag data : BitVec 32)
    (source : e.execution.events = writerEvents ++ readerEvents flag data)
local notation "g" => witness.graph e
include source

theorem reader_memory (cell : Fin 2) :
    (g).memory? (if cell=0 then 7 else 6) = some (if cell=0 then dataRead data else flagRead flag) := by
  rw [operation_lookup e witness flag data source]
  fin_cases cell <;> rfl

theorem flag_read_bytes (i : Fin 4) :
    (g).toByteGraph.reads 6 ⟨0,4+i.val⟩ (integerBytes 4 flag i) := by
  refine ⟨flagRead flag, ?_, access 1 flag, rfl, ?_⟩
  · exact reader_memory e witness flag data source 1
  · exact (access_physical 1 flag _ _).mpr ⟨i,rfl,rfl⟩

theorem data_read_bytes (i : Fin 4) :
    (g).toByteGraph.reads 7 ⟨0,i.val⟩ (integerBytes 4 data i) := by
  refine ⟨dataRead data, ?_, access 0 data, rfl, ?_⟩
  · exact reader_memory e witness flag data source 0
  · exact (access_physical 0 data _ _).mpr ⟨i,by simp,rfl⟩

theorem flag_write_bytes (i : Fin 4) :
    (g).toByteGraph.writes 3 ⟨0,4+i.val⟩ (integerBytes 4 (1 : BitVec 32) i) := by
  apply (writes_shape e witness flag data source _ _ _).mpr
  exact Or.inr ⟨rfl,(access_physical 1 1 _ _).mpr ⟨i,rfl,rfl⟩⟩

theorem data_write_bytes (i : Fin 4) :
    (g).toByteGraph.writes 2 ⟨0,i.val⟩ (integerBytes 4 (42 : BitVec 32) i) := by
  apply (writes_shape e witness flag data source _ _ _).mpr
  exact Or.inl ⟨rfl,(access_physical 0 42 _ _).mpr ⟨i,by simp,rfl⟩⟩

theorem flag_reader_writer_strong : (g).toByteGraph.strong (g).po 6 3 := by
  refine ⟨flagRead flag,flagWrite,?_,?_,?_,rfl,?_⟩
  · exact reader_memory e witness flag data source 1
  · change (g).memory? 3 = some flagWrite
    rw [operation_lookup e witness flag data source]
    rfl
  · exact Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,by rfl,by rfl⟩)
  · intro a b first second
    rcases first with first | first <;> rcases second with second | second
    · cases second
    · cases first
      cases second
      exact ⟨rfl,rfl,rfl⟩
    · cases first
    · cases first

theorem no_write_write_race (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (left : (g).toByteGraph.writes x byte vx) (right : (g).toByteGraph.writes y byte vy) :
    ¬ (g).toByteGraph.dataRace (g).po (witness.cause e) x y := by
  have same := (single_writer e witness flag data source x y byte vx vy left right).1
  subst y
  rintro ⟨_,conflict,_⟩
  exact conflict.1 rfl

/-- This is derived on the actual graph, not an additional Kernel Pre. -/
theorem flag_untainted (i : Fin 4) :
    ¬ (g).toByteGraph.tainted (g).po (witness.cause e) 6 ⟨0,4+i.val⟩ := by
  rintro (⟨write,value,writing,race,_⟩ | ⟨x,y,vx,vy,left,right,race,_⟩)
  · have same := (single_writer e witness flag data source write 3 _ value _ writing
      (flag_write_bytes e witness flag data source i)).1
    subst write
    obtain ⟨_,_,_,_,notStrong⟩ := race
    exact notStrong (flag_reader_writer_strong e witness flag data source)
  · exact no_write_write_race e witness flag data source x y _ vx vy left right race

#print axioms flag_reader_writer_strong
#print axioms flag_untainted
end PTX.Model.Tests.MessagePassing
