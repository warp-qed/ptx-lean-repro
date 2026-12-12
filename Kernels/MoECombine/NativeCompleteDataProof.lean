import Kernels.MoECombine.NativeControlFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

/-- The actual complete original run has a full source normal form.
No memory-consistency premise is needed for launch parameters or control. -/
theorem original_complete_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (steps : Nat)
    (complete : (runState p profile thread oracle steps).status=.exited) :
    ∃ d : ThreadData,d.valid p thread ∧ d.launchAndQueries p oracle ∧
      runState p profile thread oracle steps=d.final p thread := by
  let answers:=parameterArguments p
  let s:=entryState p thread
  have frame:=parameter_prefix_frame p thread answers 5 (by omega)
  have reached : runState p profile thread oracle 5=s:=actual_parameter_prefix p profile thread oracle 5 (by omega)
  have rowGuard : runState p profile thread oracle 15=afterRowGuard p thread s p.arena.n:=
    (run_row_guard p profile thread oracle).trans (congrArg (fun state=>afterRowGuard p thread state p.arena.n) reached)
  cases activeRow : rowInactive p thread p.arena.n with
  | true=>
    have running : (runState p profile thread oracle 15).status=.running:=by
      rw [rowGuard]
      simp only [afterRowGuard,activeRow,↓reduceIte,afterRowCompare,MachineState.advance,MachineState.write]
      exact (coordinate_prefix_frame p thread s 8 (by omega)).2.1.trans frame.2.1
    have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
      oracle steps 15 complete running
    have final:=row_out_of_range_exits p profile thread oracle s p.arena.n frame.2.1 activeRow rowGuard
    have exited : (runState p profile thread oracle 16).status=.exited:=by rw [final];rfl
    have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) oracle 16 (steps-16) exited
    have count : 16+(steps-16)=steps:=by omega
    rw [count] at freeze
    let d : ThreadData:=⟨answers,.rowInactive⟩
    exact ⟨d,⟨fun _=>rfl,activeRow⟩,⟨fun _=>rfl,trivial⟩,freeze.trans final⟩
  | false=>
    have colGuard : runState p profile thread oracle 17=afterColGuard p thread s p.arena.n p.arena.h:=
      (run_col_guard p profile thread oracle activeRow).trans
        (congrArg (fun state=>afterColGuard p thread state p.arena.n p.arena.h) reached)
    cases activeCol : colInactive p thread p.arena.h with
    | true=>
      have running : (runState p profile thread oracle 17).status=.running:=by
        rw [colGuard]
        simp only [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,activeCol,
          Bool.false_eq_true,reduceIte,MachineState.advance,MachineState.write]
        exact (coordinate_prefix_frame p thread s 8 (by omega)).2.1.trans frame.2.1
      have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
        oracle steps 17 complete running
      have final:=col_out_of_range_exits p profile thread oracle s p.arena.n p.arena.h frame.2.1 activeRow activeCol colGuard
      have exited : (runState p profile thread oracle 18).status=.exited:=by rw [final];rfl
      have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) oracle 18 (steps-18) exited
      have count : 18+(steps-18)=steps:=by omega
      rw [count] at freeze
      let d : ThreadData:=⟨answers,.colInactive⟩
      exact ⟨d,⟨fun _=>rfl,activeRow,activeCol⟩,⟨fun _=>rfl,trivial⟩,freeze.trans final⟩
    | false=>
      have entryFrame:=active_entry_frame p thread s activeRow activeCol
      have entry : runState p profile thread oracle 24=activeEntry p thread s:=
        (run_active_entry p profile thread oracle activeRow activeCol).trans (congrArg (activeEntry p thread) reached)
      have registers:=address_registers (afterColGuard p thread s p.arena.n p.arena.h)
        (rowWord p thread) (colWord p thread) p.arena.h (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
      obtain ⟨left,right,readA,readB,write,oA,oB,aA,aB,aW,bound,final⟩:=
        complete_active_body p profile thread oracle steps (activeEntry p thread s)
          (p.arena.pointer 6+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
          (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
          (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)
          complete entry (entryFrame.2.1.trans frame.2.1) (by rw [entryFrame.1,frame.1]) registers.1 registers.2.1 registers.2.2
      rw [entryFrame.2.2.1,frame.2.2.1] at oA oB
      let d : ThreadData:=⟨answers,.active left right readA readB write⟩
      exact ⟨d,⟨fun _=>rfl,activeRow,activeCol,aA,aB,aW⟩,⟨fun _=>rfl,oA,oB⟩,final⟩

#print axioms run_row_guard
#print axioms run_col_guard
#print axioms run_active_entry
#print axioms original_complete_data
end MoECombine.NativeFrame
