import Kernels.AmpereTiledMatmul.FirstCopyProof
namespace AmpereTiledMatmul
open PTX.Model

def copyCommitted (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (s.emitKinds (geometry p) thread [.asyncCommit .copy]).advance
def copyWaited (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  ((copyCommitted p thread s).emitKinds (geometry p) thread [.asyncWait ⟨.copy,0,.full⟩]).advance
def copyPublished (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  ((copyWaited p thread s).emitKinds (geometry p) thread
    [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance

theorem actual_copy_commit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p) O (.asyncCommit .copy)=
      .ok (copyCommitted p thread s) := rfl

theorem actual_copy_wait (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (copyCommitted p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.asyncWait ⟨.copy,0,.full⟩)=.ok (copyWaited p thread s) := rfl

theorem actual_copy_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (copyWaited p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)=.ok (copyPublished p thread s) := rfl

theorem publication_control_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (copyPublished p thread s).pc=s.pc+3 ∧
    (copyPublished p thread s).instruction=s.instruction+3 ∧
    (copyPublished p thread s).status=s.status ∧
    (copyPublished p thread s).query=s.query ∧
    (copyPublished p thread s).registers=s.registers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem publication_actual_events (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (copyPublished p thread s).events=s.events++
      [⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.asyncCommit .copy⟩,
       ⟨.program ⟨(geometry p).threadId thread,s.instruction+1,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
       ⟨.program ⟨(geometry p).threadId thread,s.instruction+2,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩,
       ⟨.program ⟨(geometry p).threadId thread,s.instruction+2,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩] := by
  simp [copyPublished,copyWaited,copyCommitted,MachineState.emitKinds,MachineState.advance,List.append_assoc]

theorem publication_after_actual_copies (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (h79 : runState p profile thread O 79=s) (hpc : s.pc=79) (hs : s.status=.running) :
    runState p profile thread O 82=copyPublished p thread s := by
  have h80:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 79
    s (copyCommitted p thread s) (.asyncCommit .copy)
    h79 hs (by rw [hpc];rfl) (actual_copy_commit p profile thread O s)
  change runState p profile thread O 80=_ at h80
  have commitPC : (copyCommitted p thread s).pc=80 := by change s.pc+1=80;rw [hpc]
  have h81:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 80
    (copyCommitted p thread s) (copyWaited p thread s) (.asyncWait ⟨.copy,0,.full⟩)
    h80 hs (by rw [commitPC];rfl) (actual_copy_wait p profile thread O s)
  change runState p profile thread O 81=_ at h81
  have waitPC : (copyWaited p thread s).pc=81 := by change s.pc+2=81;rw [hpc]
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 81
    (copyWaited p thread s) (copyPublished p thread s)
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    h81 hs (by rw [waitPC];rfl) (actual_copy_barrier p profile thread O s)

#print axioms actual_copy_barrier
#print axioms publication_actual_events
#print axioms publication_after_actual_copies
end AmpereTiledMatmul
