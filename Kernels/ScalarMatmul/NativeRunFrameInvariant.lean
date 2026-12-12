import Kernels.ScalarMatmul.NativeRunFrameStates

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev entryState (p : Params) (thread : ThreadCoord (geometry p)) :=
  parameterPrefix p thread (parameterArguments p) 6

abbrev loopEntry (p : Params) (thread : ThreadCoord (geometry p)) :=
  initialPrefix p thread (entryState p thread) p.m p.n p.k p.a p.b 9

abbrev aStart (p : Params) (thread : ThreadCoord (geometry p)) := p.a+rowProduct p thread p.k*4
abbrev bStart (p : Params) (thread : ThreadCoord (geometry p)) := p.b+colBytes p thread

abbrev loopState (p : Params) (thread : ThreadCoord (geometry p)) (history : List IterationData) :=
  historyState p thread (loopEntry p thread) p.k (aStart p thread) (bStart p thread)
    (strideBytes p.n) history

/-- Actual source history, not an extra Kernel Pre or a second evaluator.
The empty history and actual successful reads construct these facts. -/
structure ActiveHistory (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle) where
  rowActive : rowInactive p thread p.m=false
  colActive : colInactive p thread p.n=false
  history : List IterationData
  valid : HistoryValid p thread oracle (loopEntry p thread) p.k
    (aStart p thread) (bStart p thread) (strideBytes p.n) history
  bound : history.length≤p.k.toNat

/-- These register and control facts follow from the six fixed parameters
and pure source instructions, independently of candidate consistency. -/
theorem loop_entry_invariant (p : Params) (thread : ThreadCoord (geometry p))
    (rowActive : rowInactive p thread p.m=false) (colActive : colInactive p thread p.n=false) :
    LoopInvariant (loopEntry p thread) p.k 0 0 (aStart p thread) (bStart p thread) (strideBytes p.n) := by
  let s := entryState p thread
  have parameters := parameter_prefix_frame p thread (parameterArguments p) 6 (by decide)
  have coordinates := coordinate_prefix_frame p thread s 8 (by decide)
  have frame := initial_prefix_frame p thread s p.m p.n p.k p.a p.b 9 (by decide)
  have values := initial_loop_registers p thread s p.m p.n p.k p.a p.b rowActive colActive
  have inner := initial_keeps_parameter_registers p thread s p.m p.n p.k p.a p.b 5 rowActive colActive
  have oldInner := parameter_prefix_register p thread (parameterArguments p) 5
  have pc : s.pc=6 := parameters.1
  have running : s.status=.running := parameters.2.1
  change LoopInvariant (initialPrefix p thread s p.m p.n p.k p.a p.b 9) p.k 0 0 _ _ _
  refine ⟨?_,?_,values.1,?_,values.2.1,values.2.2.2.1,values.2.2.2.2.1,values.2.2.2.2.2.1⟩
  · have dispatch : (afterColGuard p thread s p.m p.n).pc=18 := by
      simp only [afterColGuard,colActive,Bool.false_eq_true,reduceIte,afterColCompare,
        afterRowGuard,rowActive,afterRowCompare,MachineState.write,MachineState.advance]
      rw [coordinates.1,pc]
    simpa only [dispatch] using frame.1
  · have dispatch : (afterColGuard p thread s p.m p.n).status=.running := by
      simp only [afterColGuard,colActive,Bool.false_eq_true,reduceIte,afterColCompare,
        afterRowGuard,rowActive,afterRowCompare,MachineState.write,MachineState.advance]
      exact coordinates.2.1.trans running
    exact frame.2.1.trans dispatch
  · exact inner.trans oldInner

theorem loop_state_invariant (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) :
    LoopInvariant (loopState p thread h.history) p.k h.history.length (historyAccumulator h.history)
      (pointerAfter (aStart p thread) 4 h.history.length)
      (pointerAfter (bStart p thread) (strideBytes p.n) h.history.length) (strideBytes p.n) :=
  history_invariant p thread oracle (loopEntry p thread) p.k (aStart p thread) (bStart p thread)
    (strideBytes p.n) (loop_entry_invariant p thread h.rowActive h.colActive) h.history h.valid

def matrixCell (p : Params) (thread : ThreadCoord (geometry p)) (j : Nat) : MatrixInput → Nat
  | .a => row p thread*p.k.toNat+j
  | .b => j*p.n.toNat+col p thread

def matrixPointer (p : Params) (thread : ThreadCoord (geometry p)) (j : Nat) : MatrixInput → BitVec 64
  | .a => pointerAfter (aStart p thread) 4 j
  | .b => pointerAfter (bStart p thread) (strideBytes p.n) j

/-- The original active-row/column guards and loop bound give actual cells
inside the ORIGINAL allocations. No Consistent or expected answer is used. -/
theorem matrix_cell_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (h : ActiveHistory p thread oracle) (active : h.history.length<p.k.toNat) (input : MatrixInput) :
    matrixCell p thread h.history.length input<p.elements (matrixBuffer input) := by
  have hr := active_row_lt p thread pre.rowNoWrap h.rowActive
  have hc := active_col_lt p thread pre.colNoWrap h.colActive
  cases input
  · exact matrix_cell_lt hr active
  · exact matrix_cell_lt active hc

theorem matrix_pointer_closed (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (j : Nat) (input : MatrixInput) :
    matrixPointer p thread j input=elementAddress p (matrixBuffer input) (matrixCell p thread j input) := by
  cases input
  · exact input_a_pointer_closed p thread pre.rowNoWrap j
  · exact input_b_pointer_closed p thread pre.colNoWrap j

#print axioms loop_entry_invariant
#print axioms loop_state_invariant
#print axioms matrix_cell_bound
#print axioms matrix_pointer_closed
end
end ScalarMatmul.NativeFrame
