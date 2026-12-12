import Tests.Execution.LoadBuffering.GraphProof
import Common.Proof.Relations.PlainCausalityRules
import Common.Proof.Execution.Memory.ScalarMemoryGraphRules

namespace PTX.Model.Tests.LoadBufferingExecution
open PTX.Model
set_option maxHeartbeats 4000000

def validByte (byte : PhysicalByte) : Prop := byte.allocation=0 ∧ byte.offset<8

theorem store_reads_empty (t : Fin 2) (byte : PhysicalByte) (value : SymbolicByte) :
    ¬(store t).reads memory.layout byte value := by
  simp [store,MemoryOperation.reads]

theorem load_reads (t : Fin 2) (byte : PhysicalByte) (value : SymbolicByte) :
    (load t).reads memory.layout byte value ↔
      ∃ i : Fin 4,byte=⟨0,4*(1-t.val)+i.val⟩ ∧ value=integerBytes 4 (1 : BitVec 32) i := by
  constructor
  · rintro ⟨a,ha,h⟩
    change some (access ⟨1-t.val,by omega⟩ 1)=some a at ha
    cases ha
    exact (access_physical ⟨1-t.val,by omega⟩ 1 byte value).mp h
  · intro h
    exact ⟨_,rfl,(access_physical ⟨1-t.val,by omega⟩ 1 byte value).mpr h⟩

theorem reads_shape (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    graph.toByteGraph.reads id byte value ↔
      (∃ t : Fin 2, ∃ i : Fin 4,
        id=2+4*t.val ∧ byte=⟨0,4*(1-t.val)+i.val⟩ ∧
        value=integerBytes 4 (1 : BitVec 32) i) ∨
      (∃ i : Fin 8,
        id=10+i.val ∧ byte=(site i).physical ∧ value=output (site i).physical) := by
  change (∃ op,graph.memory? id=some op ∧ op.reads memory.layout byte value) ↔ _
  rw [operation_lookup]
  by_cases bound : id < 18
  · have cases : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [operation,store_reads_empty,load_reads,observer_physical,Fin.exists_fin_succ]
  · have h2 : id≠2:=by omega
    have h3 : id≠3:=by omega
    have h6 : id≠6:=by omega
    have h7 : id≠7:=by omega
    have hobs : ¬(10 ≤ id ∧ id < 18):=by omega
    simp only [operation,if_neg h2,if_neg h3,if_neg h6,if_neg h7,dif_neg hobs,
      reduceCtorEq,false_and,exists_false]
    constructor
    · intro h;cases h
    · rintro (⟨t,i,hi,_,_⟩ | ⟨i,hi,_,_⟩)
      · have ht:=t.isLt;omega
      · have hiBound:=i.isLt;omega

theorem writes_canonical (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    graph.toByteGraph.writes id byte value ↔
      validByte byte ∧ id=writer byte ∧ value=output byte := by
  rw [writes_shape]
  constructor
  · rintro ⟨cell,i,rfl,rfl,rfl⟩
    fin_cases cell <;> fin_cases i <;> simp [validByte,writer,output]
  · rintro ⟨⟨ha,hb⟩,rfl,rfl⟩
    rcases byte with ⟨allocation,offset⟩
    dsimp only at ha hb
    subst allocation
    have cases : offset=0 ∨ offset=1 ∨ offset=2 ∨ offset=3 ∨ offset=4 ∨ offset=5 ∨ offset=6 ∨ offset=7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [writer,output,Fin.exists_fin_succ]

theorem reads_canonical (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    graph.toByteGraph.reads id byte value ↔
      validByte byte ∧ (programRead byte id ∨ id=10+byte.offset) ∧ value=output byte := by
  rw [reads_shape]
  constructor
  · rintro (⟨t,i,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩)
    · fin_cases t <;> fin_cases i <;> simp [validByte,programRead,output]
    · exact ⟨⟨rfl,i.isLt⟩,Or.inr rfl,rfl⟩
  · rintro ⟨⟨ha,hb⟩,program | observer,rfl⟩
    · rcases byte with ⟨allocation,offset⟩
      dsimp only [programRead] at ha hb program
      subst allocation
      rcases program with ⟨rfl,range⟩ | ⟨rfl,range⟩
      · refine Or.inl ⟨0,⟨offset-4,by omega⟩,rfl,?_,?_⟩
        · congr 1;change offset=4+(offset-4);omega
        · unfold output
          congr 1
          apply Fin.ext
          change offset%4=offset-4
          omega
      · refine Or.inl ⟨1,⟨offset,range⟩,by simp,by simp,?_⟩
        simp [output,Nat.mod_eq_of_lt range]
    · rcases byte with ⟨allocation,offset⟩
      dsimp only at ha hb observer
      subst allocation
      exact Or.inr ⟨⟨offset,hb⟩,observer,rfl,rfl⟩

theorem rf_endpoints : graph.rfEndpoints := by
  rintro byte source read ⟨ha,hb,rfl,hr⟩
  exact ⟨⟨output byte,(reads_canonical read byte _).mpr ⟨⟨ha,hb⟩,hr,rfl⟩⟩,
    ⟨output byte,(writes_canonical _ _ _).mpr ⟨⟨ha,hb⟩,rfl,rfl⟩⟩⟩

theorem co_endpoints : graph.coEndpoints := by
  rintro byte source target ⟨ha,hb,rfl,rfl⟩
  exact ⟨⟨.bits 0,rfl⟩,⟨output byte,(writes_canonical _ _ _).mpr ⟨⟨ha,hb⟩,rfl,rfl⟩⟩⟩

theorem read_sources : graph.toByteGraph.ReadSourceLaw graph.po (witness.cause observed) := by
  intro read byte ⟨value,hr⟩ _
  obtain ⟨valid,reading,_⟩:=(reads_canonical read byte value).mp hr
  exact ⟨.event (writer byte),⟨output byte,(writes_canonical _ _ _).mpr ⟨valid,rfl,rfl⟩⟩,
    ⟨valid.1,valid.2,rfl,reading⟩,fun _ h=>h.2.2.1⟩

theorem value_agreement : graph.toByteGraph.ValueAgreement graph.po (witness.cause observed) := by
  intro read byte source value hr _ hs
  obtain ⟨valid,_,rfl⟩:=(reads_canonical read byte value).mp hr
  have selected : source=.event (writer byte):=hs.2.2.1
  rw [selected]
  exact (writes_canonical _ _ _).mpr ⟨valid,rfl,rfl⟩

theorem coherence_structure : graph.toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,co_endpoints,?_⟩
  · rintro byte source ⟨_,_,rfl,h⟩;cases h
  · rintro byte source middle target ⟨_,_,rfl,rfl⟩ ⟨_,_,bad,_⟩;cases bad
  · intro byte id value hw
    obtain ⟨⟨ha,hb⟩,rfl,_⟩:=(writes_canonical id byte value).mp hw
    exact ⟨ha,hb,rfl,rfl⟩

theorem coherence_comparability : graph.toByteGraph.CoherenceComparability graph.po := by
  intro byte x y vx vy different hx hy _
  exact False.elim (different (single_writer x y byte vx vy hx hy).1)

theorem coherence_races : graph.toByteGraph.CoherenceRaceFreedom graph.po (witness.cause observed) := by
  intro byte x y _
  constructor <;> rintro ⟨_,_,bad,_⟩ <;> cases bad

theorem single_copy : graph.toByteGraph.SingleCopyAtomicity graph.po := by
  rintro read write byte other source _ _ _ _ ⟨_,_,rfl,_⟩ ⟨_,_,bad,_⟩
  cases bad

theorem rmw_atomicity : graph.toByteGraph.RMWAtomicity graph.po := by
  rintro atom write byte other source _ _ _ _ ⟨_,_,bad,_⟩
  cases bad

theorem from_read_empty (byte : PhysicalByte) (read write : Nat) :
    ¬ graph.toByteGraph.fr byte read write := by
  rintro ⟨source,⟨_,_,hs,_⟩,⟨_,_,hinit,_⟩⟩
  rw [hinit] at hs
  cases hs

def memoryContext : ScalarMemoryRegime.GraphContext kernel :=
  { accepted:=by rfl
    parameterByte:=fun _=>False
    parameterImage:=by
      intro access space byte value physical
      rw [MemoryAccess.atPhysical_iff_index] at physical
      obtain ⟨i,layout,_⟩:=physical
      have hspace : (access.footprint.byteAt i).space=.kernelParam 0 0 := space
      simp [memory,hspace] at layout
    globalImage:=by intros;trivial }

theorem no_mixed_size_race :
    graph.toByteGraph.noMixedSizeRace graph.po (witness.cause observed) :=
  ScalarMemoryRegime.complete_no_mixed_size_race kernel memoryContext observed complete
    witness.rf witness.co witness.sc witness.barriers witness.mbarriers

theorem matched_load_store_strong (t : Fin 2) (x y : Nat) :
    (load t).morallyStrong graph.po x y (store ⟨1-t.val,by omega⟩) := by
  refine ⟨Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,?_,?_⟩),rfl,?_⟩
  · rfl
  · rfl
  · intro a b read write
    rcases read with read | absent
    · cases read
      rcases write with absent | write
      · cases absent
      · cases write
        exact ⟨rfl,rfl,rfl⟩
    · cases absent

theorem program_read_writer_strong (byte : PhysicalByte) (read : Nat)
    (program : programRead byte read) :
    graph.toByteGraph.strong graph.po read (writer byte) := by
  rcases program with ⟨rfl,high⟩ | ⟨rfl,low⟩
  · have hn : ¬byte.offset<4:=by omega
    rw [writer,if_neg hn]
    refine ⟨load 0,store 1,?_,?_,matched_load_store_strong 0 2 7⟩
    · exact (operation_lookup 2).trans rfl
    · exact (operation_lookup 7).trans rfl
  · rw [writer,if_pos low]
    refine ⟨load 1,store 0,?_,?_,matched_load_store_strong 1 6 3⟩
    · exact (operation_lookup 6).trans rfl
    · exact (operation_lookup 3).trans rfl

/-- The cycle is not a taint loophole: both actual program reads are
untainted, despite the omitted NTA restriction. -/
theorem program_reads_untainted (byte : PhysicalByte) (read : Nat)
    (program : programRead byte read) :
    ¬graph.toByteGraph.tainted graph.po (witness.cause observed) read byte := by
  rintro (⟨write,value,written,race,_⟩ | ⟨first,last,v,w,hfirst,hlast,race,_⟩)
  · have selected:=(writes_canonical write byte value).mp written
    obtain ⟨_,_,_,_,weak⟩:=race
    apply weak
    rw [selected.2.1]
    exact program_read_writer_strong byte read program
  · have same:=(single_writer first last byte v w hfirst hlast).1
    obtain ⟨_,conflict,_,_,_⟩:=race
    exact conflict.1 same

end PTX.Model.Tests.LoadBufferingExecution
