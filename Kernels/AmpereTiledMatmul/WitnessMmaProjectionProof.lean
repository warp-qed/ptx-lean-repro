import Kernels.AmpereTiledMatmul.WitnessGraphMmaInventoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def mmaEventPoint (event : Event SymbolicByte) : Option ProgramPoint:=
  match event.origin,event.kind with
  | .program point,.mma16816 _=>some point
  | _,_=>none
def mmaPoints (events : List (Event SymbolicByte)) : List ProgramPoint:=events.filterMap mmaEventPoint

theorem mma_points_append (first second : List (Event SymbolicByte)) :
    mmaPoints (first++second)=mmaPoints first++mmaPoints second := List.filterMap_append

theorem mma_points_nil (events : List (Event SymbolicByte))
    (none : ∀ event record,event∈events → event.kind=.mma16816 record → False) :
    mmaPoints events=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  cases origin : event.origin <;> cases kind : event.kind <;>
    simp only [mmaEventPoint,origin,kind]
  all_goals exact False.elim (none event _ member kind)

theorem copy_mma_points (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) :
    mmaPoints (cpAsyncEvents ((geometry p).threadId thread) instruction read write)=[] := by
  apply mma_points_nil
  intro event record member kind
  exact copy_events_no_mma p thread instruction read write event record member kind

theorem publication_mma_points (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    mmaPoints (copyPublished p thread s).events=mmaPoints s.events := by
  rw [publication_actual_events]
  simp [mmaPoints,List.filterMap_append,mmaEventPoint]

theorem matrix_load_mma_points {spec : LdMatrixInstruction} (d : MachineState.LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    mmaPoints (d.next s geometry thread).events=mmaPoints s.events := by
  rw [d.emitted_events]
  simp [mmaPoints,List.filterMap_append,List.filterMap_map,Function.comp_def,mmaEventPoint]

theorem mma_next_points (d : MachineState.MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction) :
    mmaPoints (d.next s geometry thread spec).events=
      mmaPoints s.events++[⟨geometry.threadId thread,s.instruction,0,0⟩] := by
  rw [d.emitted_event]
  simp [mmaPoints,List.filterMap_append,mmaEventPoint]

theorem tail_mma_points (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    mmaPoints (tailPrefix p thread s a b counter 4).events=mmaPoints s.events := by
  simp [tailPrefix,tailBarrier,tailDst,MachineState.emitKinds,MachineState.write,MachineState.advance,
    mmaPoints,List.filterMap_append,mmaEventPoint]

theorem store_next_mma_points (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    mmaPoints (storeNext p thread s access).events=mmaPoints s.events := by
  simp [storeNext,MachineState.emitMemory,MachineState.advance,mmaPoints,List.filterMap_append,mmaEventPoint]

theorem exit_mma_points (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    mmaPoints (exitResult p thread s).events=mmaPoints s.events := by
  change mmaPoints (s.events++[_])=_
  simp [mmaPoints,List.filterMap_append,mmaEventPoint]

#print axioms mma_points_nil
#print axioms matrix_load_mma_points
#print axioms mma_next_points
#print axioms tail_mma_points
end AmpereTiledMatmul.Witness
