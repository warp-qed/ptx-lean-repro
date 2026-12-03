import Kernels.AmpereTiledMatmul.CoordinateProof
namespace AmpereTiledMatmul
open PTX.Model

def tileInactive (p : Params) (thread : ThreadCoord (geometry p)) (m n : Word) : Bool :=
  integerCompare .ge false (tileWord p thread) (countWord m n)

def afterTileCompare (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) : MachineState :=
  (coordinatePrefix p thread m n s 12).advance.write 0 (.predicate (tileInactive p thread m n))

def afterTileGuard (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) : MachineState :=
  if tileInactive p thread m n then
    {(afterTileCompare p thread m n s).advance with pc:=108}
  else (afterTileCompare p thread m n s).advance

def exitResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  {s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩]}

theorem actual_tile_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState) :
    (coordinatePrefix p thread m n s 12).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none)) =
      .ok (afterTileCompare p thread m n s) := by
  have values:=coordinates_actual_tiles p thread m n s
  simp [afterTileCompare,tileInactive,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.operand,MachineState.bits,values.1,values.2.1,IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_tile_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hs : s.status=.running) :
    (afterTileCompare p thread m n s).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 108)⟩=afterTileGuard p thread m n s := by
  have hstatus:=(coordinate_prefix_frame p thread m n s 12 (by decide)).2.1.trans hs
  cases h : tileInactive p thread m n <;>
    simp [afterTileCompare,afterTileGuard,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hstatus,pure,Except.pure]

theorem tile_guard_of_coordinates (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hpc : s.pc=6) (hs : s.status=.running)
    (h18 : runState p profile thread O 18=coordinatePrefix p thread m n s 12) :
    runState p profile thread O 20=afterTileGuard p thread m n s := by
  have frame:=coordinate_prefix_frame p thread m n s 12 (by decide)
  have h19:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 18
    (coordinatePrefix p thread m n s 12) (afterTileCompare p thread m n s)
    (.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none))
    h18 (frame.2.1.trans hs) (by rw [frame.1,hpc];rfl)
    (actual_tile_compare p profile thread O m n s)
  change runState p profile thread O 19=_ at h19
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 19)=_
  rw [h19]
  have hstatus : (afterTileCompare p thread m n s).status=.running := by
    simpa only [afterTileCompare,MachineState.write,MachineState.advance] using frame.2.1.trans hs
  have hcomparePC : (afterTileCompare p thread m n s).pc=19 := by
    change (coordinatePrefix p thread m n s 12).pc+1=19
    rw [frame.1,hpc]
  simp only [MachineState.tick,hstatus,hcomparePC]
  change (afterTileCompare p thread m n s).step (geometry p) thread profile (memory p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 108)⟩=_
  exact actual_tile_branch p profile thread O m n s hs

theorem complete_actual_dispatch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ m n : Word,runState p profile thread O 20=
      afterTileGuard p thread m n (runState p profile thread O 6) := by
  obtain ⟨m,n,h18,_,_⟩:=complete_actual_coordinates p profile thread O steps hexit
  obtain ⟨hpc,hs,_,_,_⟩:=complete_parameter_prefix p profile thread O steps hexit 6 (by decide)
  exact ⟨m,n,tile_guard_of_coordinates p profile thread O m n _ hpc hs h18⟩

theorem dispatch_frame (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) :
    (afterTileGuard p thread m n s).status=s.status ∧
    (afterTileGuard p thread m n s).query=s.query ∧
    (afterTileGuard p thread m n s).events=s.events ∧
    (afterTileGuard p thread m n s).instruction=s.instruction+14 := by
  have frame:=coordinate_prefix_frame p thread m n s 12 (by decide)
  cases h : tileInactive p thread m n <;>
    simp only [afterTileGuard,h,Bool.false_eq_true,reduceIte,afterTileCompare,
      MachineState.write,MachineState.advance]
  all_goals exact ⟨frame.2.1,frame.2.2.1,frame.2.2.2.2,by omega⟩

theorem inactive_actual_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n : Word) (s : MachineState)
    (hs : s.status=.running) (inactive : tileInactive p thread m n=true)
    (h20 : runState p profile thread O 20=afterTileGuard p thread m n s) :
    runState p profile thread O 21=exitResult p thread (afterTileGuard p thread m n s) := by
  have hstatus : (afterTileGuard p thread m n s).status=.running :=
    (dispatch_frame p thread m n s).1.trans hs
  have hpc : (afterTileGuard p thread m n s).pc=108 := by
    simp [afterTileGuard,inactive]
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 20
    _ _ (.scalar .exit) h20 hstatus (by rw [hpc];rfl) (by
      simp [exitResult,MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,geometry,LaunchGeometry.threadId,
        pure,Except.pure])

theorem active_dispatch_pc (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) (hpc : s.pc=6)
    (active : tileInactive p thread m n=false) :
    (afterTileGuard p thread m n s).pc=20 := by
  have frame:=coordinate_prefix_frame p thread m n s 12 (by decide)
  simp only [afterTileGuard,active,Bool.false_eq_true,reduceIte,afterTileCompare,
    MachineState.write,MachineState.advance]
  rw [frame.1,hpc]

#print axioms actual_tile_compare
#print axioms actual_tile_branch
#print axioms complete_actual_dispatch
#print axioms inactive_actual_exit
end AmpereTiledMatmul
