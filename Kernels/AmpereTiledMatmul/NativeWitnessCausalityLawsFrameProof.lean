import Kernels.AmpereTiledMatmul.NativeWitnessProxyRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessRankedMemoryLawsProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_ranked_sc_per_location (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    let e:=observed p profile initial a b pre larger domain bytes
    (rankedGraph p e).toByteGraph.SCPerLocation (rankedGraph p e).po := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=rankedGraph p e
  intro slice _ id cycle
  have step : ∀ x y,Rel.restrict
      (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) slice x y →
      witnessEventKey p e x<witnessEventKey p e y:=by
    intro x y edge
    rcases edge.2.1 with po|⟨_,communication⟩
    · exact actual_po_key_forward p profile initial a b pre larger extension domain bytes
        (rankedRf p e) (rankedCo p e) (fun _ _=>False) x y po
    · exact ranked_communication_key_forward p e x y communication
  have pathForward (x y : Nat) (path : Rel.TC (Rel.restrict
      (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) slice) x y) :
      witnessEventKey p e x<witnessEventKey p e y:=by
    induction path with
    | edge edge=>exact step _ _ edge
    | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)
  exact Nat.lt_irrefl _ (pathForward id id cycle)

theorem actual_ranked_coherence (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    let e:=observed p profile initial a b pre larger domain bytes
    (rankedGraph p e).toByteGraph.CoherenceAxiom ((rankedWitness p e).cause e) := by
  dsimp only
  intro first second byte firstValue secondValue firstWrite secondWrite cause
  exact ⟨⟨firstValue,firstWrite⟩,⟨secondValue,secondWrite⟩,
    actual_ranked_cause_key_forward p profile initial a b pre larger extension domain bytes byte first second cause⟩

theorem actual_ranked_read_before_write (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    let e:=observed p profile initial a b pre larger domain bytes
    (rankedGraph p e).toByteGraph.CausalityReadBeforeWrite ((rankedWitness p e).cause e) := by
  dsimp only
  intro read write byte _ _ cause selected
  have before:=actual_ranked_cause_key_forward p profile initial a b pre larger extension domain bytes byte read write cause
  have after:=ranked_rf_key_forward p (observed p profile initial a b pre larger domain bytes) byte write read selected
  omega

theorem actual_ranked_write_before_read (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    let e:=observed p profile initial a b pre larger domain bytes
    (rankedGraph p e).toByteGraph.CausalityWriteBeforeRead ((rankedWitness p e).cause e) := by
  dsimp only
  intro write read byte source value written _ cause earlier
  exact ranked_no_earlier_source p (observed p profile initial a b pre larger domain bytes) byte read write source
    ⟨value,written⟩ (actual_ranked_cause_key_forward p profile initial a b pre larger extension domain bytes byte write read cause) earlier

#print axioms actual_ranked_sc_per_location
#print axioms actual_ranked_coherence
#print axioms actual_ranked_read_before_write
#print axioms actual_ranked_write_before_read
end AmpereTiledMatmul.NativeWitness
