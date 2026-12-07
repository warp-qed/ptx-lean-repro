import Kernels.HopperMatmulParam.SourceWgmmaMatrixOperandsProof
import Kernels.HopperMatmulParam.SourceThreadWgmmaSequenceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every member of this actual group consumes the SAME original matrix
slice. Collective iteration alignment and numerical values are both derived
from the full candidate under original Pre. -/
theorem source_wgmma_group_matrix_fragments
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (bound : counter.toNat < p.slices.toNat)
    (operation : Nat) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,record⟩))
    (group : WgmmaGroup multiplySpec.n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation
      ⟨(geometry p).threadId thread,clock-3,0,0⟩ record group) :
    (∀ lane piece,(group.record lane).a piece=a (wgmma64A lane piece).row
      (tileReductionIndex p counter.toNat bound (wgmma64A lane piece).column)) ∧
    (∀ lane piece,(group.record lane).b piece=b
      (tileReductionIndex p counter.toNat bound (wgmma64B multiplySpec.n lane piece).row)
      (wgmma64B multiplySpec.n lane piece).column) := by
  have each (lane : Fin 128) :
      (∀ piece,(group.record lane).a piece=a (wgmma64A lane piece).row
        (tileReductionIndex p counter.toNat bound (wgmma64A lane piece).column)) ∧
      (∀ piece,(group.record lane).b piece=b
        (tileReductionIndex p counter.toNat bound (wgmma64B multiplySpec.n lane piece).row)
        (wgmma64B multiplySpec.n lane piece).column) := by
    have actualFound:=(matched lane).1
    obtain ⟨actualThread,emitter,inSource⟩:=graph_wgmma_point_in_source_thread p profile initial
      a b pre e w complete (group.id lane) (group.point lane) multiplySpec.n (group.record lane) actualFound
    obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre actualThread
      (e.execution.oracle actualThread) (e.execution.steps actualThread) (complete actualThread)
    obtain ⟨actualSource⟩:=graph_source_thread_inventory p profile initial a b pre e w
      admitted complete actualThread snapshot
    obtain ⟨actualCounter,actualClock,actualMember,actualBound,pointEq,clockEq⟩:=
      source_thread_issue_iteration p profile initial a b pre e w complete actualThread actualSource
        (group.id lane) (group.point lane) multiplySpec.n (group.record lane) actualFound emitter
    have counterEq:=source_wgmma_same_generation_same_counter p profile initial a b pre e w
      constraints admitted complete thread actualThread source actualSource counter actualCounter
        clock actualClock member actualMember operation (group.id lane)
          ⟨(geometry p).threadId thread,clock-3,0,0⟩ (group.point lane)
            multiplySpec.n multiplySpec.n record (group.record lane) found actualFound rfl pointEq
              (matched lane).2.1.symm (matched lane).2.2.2.1.symm
    subst actualCounter
    have canonical : (w.graph e).wgmmaIssue? (group.id lane)=some
        (⟨(geometry p).threadId actualThread,actualClock-3,0,0⟩,
          ⟨multiplySpec.n,group.record lane⟩) := by
      rw [pointEq] at actualFound
      exact actualFound
    have values:=source_wgmma_record_matrix_values p profile initial a b pre e w constraints
      admitted complete producerSnapshot copies actualThread snapshot actualSource counter actualClock
        actualMember bound (group.id lane) (group.record lane) canonical
    have actualLane : wgmmaThreadLane ((geometry p).threadId actualThread)=lane := by
      rw [←emitter]
      exact (matched lane).2.2.1
    simpa only [actualLane] using values
  exact ⟨fun lane=>(each lane).1,fun lane=>(each lane).2⟩

theorem source_wgmma_group_matrix_values
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p)) (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (bound : counter.toNat < p.slices.toNat)
    (operation : Nat) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,record⟩))
    (group : WgmmaGroup multiplySpec.n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation
      ⟨(geometry p).threadId thread,clock-3,0,0⟩ record group) :
    (∀ row k,wgmma64AValue group.record row k=a row (tileReductionIndex p counter.toNat bound k)) ∧
    (∀ k column,wgmma64BValue group.record k column=b (tileReductionIndex p counter.toNat bound k) column) := by
  have fragments:=source_wgmma_group_matrix_fragments p profile initial a b pre e w constraints
    admitted complete producerSnapshot copies thread source counter clock member bound operation record
      found group matched
  exact ⟨wgmma64AValue_of_fragments group.record (fun row k=>a row (tileReductionIndex p counter.toNat bound k))
    fragments.1,wgmma64BValue_of_fragments group.record
      (fun k column=>b (tileReductionIndex p counter.toNat bound k) column) fragments.2⟩

#print axioms source_wgmma_group_matrix_fragments
#print axioms source_wgmma_group_matrix_values
end HopperMatmulParam
