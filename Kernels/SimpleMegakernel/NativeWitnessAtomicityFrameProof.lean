import Kernels.SimpleMegakernel.NativeWitnessOrderFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

section WitnessAtomicity
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout)
    (extension : Source.NativeMemoryExtends (memory p) larger)
include extension
local notation "rwitness" => relationWitness p profile initial pre larger domain
local notation "observation" => witnessObserved p profile initial larger domain
local notation "graph" => witnessGraph p profile initial pre larger domain

theorem witness_write_allocation_unique (id : Nat) (b c : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (graph).toByteGraph.writes id b vx) (hy : (graph).toByteGraph.writes id c vy) :
    b.allocation=c.allocation := by
  obtain ⟨i,hi,hx⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc id b vx hx
  obtain ⟨j,hj,hy⟩:=witness_write_cases p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc id c vy hy
  rcases hx with ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ | ⟨ha,hx,_⟩ <;>
    rcases hy with ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ | ⟨hb,hy,_⟩ <;> omega

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  intro read write b c source _ ⟨vb,hwb⟩ ⟨vc,hwc⟩ hrf hco hother
  have ha:=witness_write_allocation_unique p profile initial pre larger domain extension write b c vb vc hwb hwc
  have hs : source=selectedSource c read := hother.1
  have hw : WriteSource.event write=selectedSource b read := hrf.1
  have hb : b.offset<4 := by
    obtain ⟨i,index,_⟩ := witness_write_cases p profile initial pre larger extension domain
      (rwitness).rf (rwitness).co (rwitness).sc write b vb hwb
    rw [index];exact i.isLt
  have hc : c.offset<4 := by
    obtain ⟨i,index,_⟩ := witness_write_cases p profile initial pre larger extension domain
      (rwitness).rf (rwitness).co (rwitness).sc write c vc hwc
    rw [index];exact i.isLt
  have he : selectedSource b read=selectedSource c read := by
    simp only [selectedSource,ite_eq_left hb,ite_eq_left hc,SimpleMegakernel.Unified.selectedSource,ha]
  have heq : source=.event write := hs.trans (he.symm.trans hw.symm)
  rw [heq] at hco
  exact (witness_coherence_structure p profile initial pre larger domain extension).1 c (.event write) hco

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write b c source _ _ _ _ hco _ hbefore hrf
  obtain ⟨_,hw,ha⟩:=witness_co_event_cases b write atom hco
  subst write
  subst atom
  have hs:=witness_co_to_first c source hbefore
  subst source
  have hselected : WriteSource.initial=selectedSource c 12 := hrf.1
  have hc : witnessCo c .initial (.event 5) := hbefore
  obtain ⟨lo,hi,_,h5,_⟩:=hc
  have bounds : c.offset<4 := by
    rcases h5 with ⟨bad,_⟩ | ⟨bounds,_⟩
    · cases bad
    · exact bounds
  have alloc : c.allocation=0 := by
    rcases h5 with ⟨bad,_⟩ | ⟨_,h5⟩
    · cases bad
    · rcases h5 with ⟨ha,_,_⟩ | ⟨_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,bad,_⟩
      · exact ha
      all_goals cases bad
  simp [selectedSource,bounds,SimpleMegakernel.Unified.selectedSource,alloc] at hselected

end WitnessAtomicity
#print axioms witness_single_copy
#print axioms witness_rmw_atomicity
end SimpleMegakernel.Unified.NativeFrame
