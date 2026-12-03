import Kernels.MoEExperts.CoordinateProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem run_coordinates_of_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=9) (running : s.status=.running)
    (reached : runState p profile thread O 9=s) :
    ∀ count,count≤8 → runState p profile thread O (9+count)=coordinatePrefix p thread s count := by
  intro count bound
  induction count with
  | zero=>exact reached
  | succ count ih=>
    let i : Fin 8:=⟨count,by omega⟩
    have frame:=coordinate_prefix_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (9+count)
      (coordinatePrefix p thread s count) (coordinatePrefix p thread s (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact coordinate_source_fetch i) (actual_coordinate_step p profile thread O s i)
#print axioms run_coordinates_of_prefix
end MoEExperts
