import Kernels.SimpleMegakernel.NativeWitnessPayloadFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

noncomputable def witnessReadsFrom (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource byte read ∧
    ((witnessObserved p profile initial larger domain).toGraph (fun _ _ _=>False)
      (fun _ _ _=>False) (fun _ _=>False)).toByteGraph.readsByte read byte

noncomputable def relationWitness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout) : ConsistencyWitness :=
  { rf:=witnessReadsFrom p profile initial pre larger domain
    co:=witnessCo
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout) : ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial pre larger domain).graph (witnessObserved p profile initial larger domain)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout)
variable (extension : Source.NativeMemoryExtends (memory p) larger)
include extension
local notation "rwitness" => relationWitness p profile initial pre larger domain
local notation "observation" => witnessObserved p profile initial larger domain
local notation "graph" => witnessGraph p profile initial pre larger domain

theorem witness_selected_exists (read : Nat) (byte : PhysicalByte) (h : (graph).toByteGraph.readsByte read byte) :
    (graph).toByteGraph.sourceExists byte (selectedSource byte read) := by
  obtain ⟨value,hr⟩:=h
  rcases witness_read_values p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨hs,hv⟩ | ⟨write,hs,hw⟩
  · rw [hs];exact ⟨initial byte,rfl⟩
  · rw [hs];exact ⟨value,hw⟩

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource byte read,witness_selected_exists p profile initial pre larger domain extension read byte hr,⟨rfl,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hr _ hrf
  have hs : source=selectedSource byte read := hrf.1
  rw [hs]
  rcases witness_read_values p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc read byte value hr with
    ⟨he,hv⟩ | ⟨write,he,hw⟩
  · rw [he];exact hv
  · rw [he];exact hw

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read h
  refine ⟨h.2,?_⟩
  have hs : source=selectedSource byte read := h.1
  rw [hs]
  exact witness_selected_exists p profile initial pre larger domain extension read byte h.2

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨lo,hi,hs,ht,_⟩
  exact ⟨witness_rank_source_exists p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc byte source lo hs,
    witness_rank_source_exists p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc byte target hi ht⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,witness_co_endpoints p profile initial pre larger domain extension,?_⟩
  · rintro byte source ⟨lo,hi,hl,hh,hlt⟩
    have he:=witness_rank_unique byte source lo hi hl hh
    omega
  · rintro byte x y z ⟨lo,mid,hl,hm,hlt⟩ ⟨mid2,hi,hm2,hh,hlt2⟩
    have he:=witness_rank_unique byte y mid mid2 hm hm2
    exact ⟨lo,hi,hl,hh,by omega⟩
  · intro byte write value hw
    obtain ⟨rank,hr,hw⟩:=witness_write_rank p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc write byte value hw
    exact ⟨0,rank,Or.inl ⟨rfl,rfl⟩,hw,hr⟩

end WitnessMemory


section WitnessWriteRelations
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout)
variable (extension : Source.NativeMemoryExtends (memory p) larger)
include extension
local notation "rwitness" => relationWitness p profile initial pre larger domain
local notation "observation" => witnessObserved p profile initial larger domain
local notation "graph" => witnessGraph p profile initial pre larger domain

set_option maxHeartbeats 2000000 in
theorem witness_writes_strong_or_equal (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy) :
    x=y ∨ (graph).toByteGraph.strong (graph).po x y := by
  have h01 : (graph).toByteGraph.strong (graph).po 5 12 :=
    counter_events_strong p initial pre (graph) 0 1 0 1 5 12
      (witness_atomic_event p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc 0)
      (witness_atomic_event p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc 1)
  have h10 : (graph).toByteGraph.strong (graph).po 12 5 :=
    counter_events_strong p initial pre (graph) 1 0 1 0 12 5
      (witness_atomic_event p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc 1)
      (witness_atomic_event p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc 0)
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc x byte vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc y byte vy hy
  rcases hx with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ <;>
    rcases hy with ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩
  all_goals first | exact Or.inl rfl | omega | exact Or.inr h01 | exact Or.inr h10

theorem witness_no_ww_race (cause : PhysicalByte → Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy) :
    ¬(graph).toByteGraph.raceAt (graph).po cause byte x y := by
  rintro ⟨hconflict,_,_,hnotstrong⟩
  rcases witness_writes_strong_or_equal p profile initial pre larger domain extension x y byte vx vy hx hy with heq | hs
  · exact hconflict.1 heq
  · exact hnotstrong hs

theorem witness_co_of_writes_forward (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes x byte vx) (hy : (graph).toByteGraph.writes y byte vy)
    (hxy : x<y) : (graph).co byte (.event x) (.event y) := by
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc x byte vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc y byte vy hy
  rcases hx with ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ | ⟨ha,rfl,_⟩ <;>
    rcases hy with ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩ | ⟨hb,rfl,_⟩
  all_goals try omega
  exact ⟨1,2,Or.inr ⟨by rw [hi];exact i.isLt,Or.inl ⟨ha,rfl,rfl⟩⟩,
    Or.inr ⟨by rw [hi];exact i.isLt,Or.inr (Or.inl ⟨ha,rfl,rfl⟩)⟩,by decide⟩

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
  · exact Or.inl (witness_co_of_writes_forward p profile initial pre larger domain extension x y byte vx vy hx hy hxy)
  · exact Or.inr (witness_co_of_writes_forward p profile initial pre larger domain extension y x byte vy vx hy hx hyx)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y hrace
  constructor <;> intro hco
  · obtain ⟨⟨vx,hx⟩,⟨vy,hy⟩⟩:=witness_co_endpoints p profile initial pre larger domain extension byte (.event x) (.event y) hco
    exact witness_no_ww_race p profile initial pre larger domain extension cause x y byte vx vy hx hy hrace
  · obtain ⟨⟨vy,hy⟩,⟨vx,hx⟩⟩:=witness_co_endpoints p profile initial pre larger domain extension byte (.event y) (.event x) hco
    exact witness_no_ww_race p profile initial pre larger domain extension cause x y byte vx vy hx hy hrace

end WitnessWriteRelations
#print axioms witness_coherence_structure
#print axioms witness_co_comparability
#print axioms witness_co_races
end SimpleMegakernel.Unified.NativeFrame
