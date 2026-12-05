import Kernels.AmpereTiledMatmul.SharedReadWriteCauseProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem virtual_overlap_reversed (g : ExecutionGraph SymbolicByte) (first second : Nat)
    (overlap : g.toByteGraph.virtualOverlap first second) :
    g.toByteGraph.virtualOverlap second first := by
  obtain ⟨m,n,a,b,firstHere,secondHere,firstSelected,secondSelected,overlap⟩:=overlap
  exact ⟨n,m,b,a,secondHere,firstHere,secondSelected,firstSelected,Footprint.overlap_symm overlap⟩

/-- Any overlapping pair of actual shared writes has one identical aligned
transfer interval. A16/B8 pairs cannot overlap; both same-kind cases are
uniform even if their writes race. No race-freedom premise is introduced. -/
theorem graph_shared_writes_overlap_uniform (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (firstId secondId : Nat) (firstOperation secondOperation : MemoryOperation SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (firstHere : (w.graph e).memory? firstId=some firstOperation)
    (secondHere : (w.graph e).memory? secondId=some secondOperation)
    (firstWritten : firstOperation.write=some firstAccess)
    (secondWritten : secondOperation.write=some secondAccess)
    (firstSpace : firstAccess.footprint.space=.shared cta)
    (secondSpace : secondAccess.footprint.space=.shared cta)
    (overlap : (w.graph e).toByteGraph.virtualOverlap firstId secondId) :
    (w.graph e).toByteGraph.uniformSize firstId secondId := by
  obtain ⟨first,firstEvent,firstSlice,_,_,_,firstEventHere,firstClass⟩:=
    graph_shared_write_classification p profile initial a b pre e consistent complete w constraints
      firstId firstOperation firstAccess cta firstHere firstWritten firstSpace
  obtain ⟨second,secondEvent,secondSlice,_,_,_,secondEventHere,secondClass⟩:=
    graph_shared_write_classification p profile initial a b pre e consistent complete w constraints
      secondId secondOperation secondAccess cta secondHere secondWritten secondSpace
  have hw:=pre.fullWarps.2
  rcases firstClass with firstClass | firstClass
  · rcases secondClass with secondClass | secondClass
    · exact classified_same_copy_kind_uniform p profile initial e w first second hw false _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap
    · exact False.elim (classified_A_B_no_virtual_overlap p profile initial e w first second hw _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap)
  · rcases secondClass with secondClass | secondClass
    · exact False.elim (classified_A_B_no_virtual_overlap p profile initial e w second first hw _ _ secondId firstId
        secondEvent firstEvent secondAccess firstAccess secondEventHere firstEventHere secondClass firstClass
        (virtual_overlap_reversed (w.graph e) firstId secondId overlap))
    · exact classified_same_copy_kind_uniform p profile initial e w first second hw true _ _ firstId secondId
        firstEvent secondEvent firstAccess secondAccess firstEventHere secondEventHere firstClass secondClass overlap

#print axioms graph_shared_writes_overlap_uniform
end AmpereTiledMatmul.Verification
