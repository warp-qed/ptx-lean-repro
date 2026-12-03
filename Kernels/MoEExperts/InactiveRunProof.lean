import Kernels.MoEExperts.ActiveRunProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem complete_row_inactive (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited)
    (guard : runState p profile thread O 20=afterRowGuard p thread (runState p profile thread O 9) p.arena.n)
    (inactive : rowInactive p thread p.arena.n=true) :
    21≤steps ∧ runState p profile thread O steps=
      exitResult p thread (afterRowGuard p thread (runState p profile thread O 9) p.arena.n) := by
  have base:=complete_parameter_prefix p profile thread O steps complete 9 (by omega)
  have frame:=expert_state_frame p thread (runState p profile thread O 9)
  have running : (runState p profile thread O 20).status=.running:=by
    rw [guard]
    simp [afterRowGuard,afterRowCompare,inactive,MachineState.advance,MachineState.write,
      frame.2.1,base.2.1]
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 20 complete running
  have final:=row_out_of_range_exits p profile thread O _ p.arena.n base.2.1 inactive guard
  have exited : (runState p profile thread O 21).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 21 (steps-21) exited
  have count : 21+(steps-21)=steps:=by omega
  rw [count] at freeze
  exact ⟨by omega,freeze.trans final⟩

theorem complete_col_inactive (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited)
    (guard : runState p profile thread O 22=afterColGuard p thread (runState p profile thread O 9) p.arena.n p.arena.h)
    (activeRow : rowInactive p thread p.arena.n=false) (inactive : colInactive p thread p.arena.h=true) :
    23≤steps ∧ runState p profile thread O steps=
      exitResult p thread (afterColGuard p thread (runState p profile thread O 9) p.arena.n p.arena.h) := by
  have base:=complete_parameter_prefix p profile thread O steps complete 9 (by omega)
  have frame:=expert_state_frame p thread (runState p profile thread O 9)
  have running : (runState p profile thread O 22).status=.running:=by
    rw [guard]
    simp [afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,inactive,
      MachineState.advance,MachineState.write,frame.2.1,base.2.1]
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p) O
    steps 22 complete running
  have final:=col_out_of_range_exits p profile thread O _ p.arena.n p.arena.h base.2.1 activeRow inactive guard
  have exited : (runState p profile thread O 23).status=.exited:=by rw [final];rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 23 (steps-23) exited
  have count : 23+(steps-23)=steps:=by omega
  rw [count] at freeze
  exact ⟨by omega,freeze.trans final⟩

#print axioms complete_row_inactive
#print axioms complete_col_inactive
end MoEExperts
