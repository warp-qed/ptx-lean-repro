import Kernels.AmpereTiledMatmul.WitnessActualLdEventsProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def ldEventPoint (event : Event SymbolicByte) : Option ProgramPoint:=
  match event.origin,event.kind with
  | .program point,.ldMatrix _=>some point
  | _,_=>none
def ldPoints (events : List (Event SymbolicByte)) : List ProgramPoint:=events.filterMap ldEventPoint

theorem ld_points_append (first second : List (Event SymbolicByte)) :
    ldPoints (first++second)=ldPoints first++ldPoints second := List.filterMap_append

theorem copy_ld_points (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) :
    ldPoints (cpAsyncEvents ((geometry p).threadId thread) instruction read write)=[] := by
  cases read <;> simp [cpAsyncEvents,ldPoints,ldEventPoint]

theorem publication_ld_points (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    ldPoints (copyPublished p thread s).events=ldPoints s.events := by
  rw [publication_actual_events]
  simp [ldPoints,List.filterMap_append,ldEventPoint]

theorem matrix_load_ld_points {spec : LdMatrixInstruction} (d : MachineState.LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    ldPoints (d.next s geometry thread).events=
      ldPoints s.events++[⟨geometry.threadId thread,s.instruction,0,0⟩] := by
  rw [d.emitted_events]
  simp [ldPoints,List.filterMap_append,List.filterMap_map,Function.comp_def,ldEventPoint]

theorem mma_next_ld_points (d : MachineState.MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction) :
    ldPoints (d.next s geometry thread spec).events=ldPoints s.events := by
  rw [d.emitted_event]
  simp [ldPoints,List.filterMap_append,ldEventPoint]

theorem tail_ld_points (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    ldPoints (tailPrefix p thread s a b counter 4).events=ldPoints s.events := by
  simp [tailPrefix,tailBarrier,tailDst,MachineState.emitKinds,MachineState.write,MachineState.advance,
    ldPoints,List.filterMap_append,ldEventPoint]

theorem store_next_ld_points (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    ldPoints (storeNext p thread s access).events=ldPoints s.events := by
  simp [storeNext,MachineState.emitMemory,MachineState.advance,ldPoints,List.filterMap_append,ldEventPoint]

theorem exit_ld_points (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    ldPoints (exitResult p thread s).events=ldPoints s.events := by
  change ldPoints (s.events++[_])=_
  simp [ldPoints,List.filterMap_append,ldEventPoint]

theorem parameter_result_ld_points (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) :
    ldPoints (parameterResult p thread s slot value encoded size).events=ldPoints s.events := by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    ldPoints,List.filterMap_append,ldEventPoint]

theorem parameter_prefix_ld_points (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → ldPoints (parameterPrefix p thread answers count).events=[] := by
  intro count bound
  induction count with
  | zero=>
    simp [parameterPrefix,MachineState.initial,ldPoints,ldEventPoint]
  | succ count ih=>
    have active : count<6:=by omega
    simp only [parameterPrefix,active,↓reduceDIte,parameter_result_ld_points]
    exact ih (by omega)

theorem entry_ld_points (p : Params) (thread : ThreadCoord (geometry p)) :
    ldPoints (entry p thread).events=[] := by
  let s6:=start p thread
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  change ldPoints (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).events=[]
  rw [shared,copies,tile]
  exact parameter_prefix_ld_points p thread (answers p) 6 (by decide)

theorem inactive_final_ld_points (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    ldPoints (runState p profile thread tail 21).events=[] := by
  rw [actual_inactive_exit p profile thread tail inactive,exit_ld_points,
    (dispatch_frame p thread p.m p.n (start p thread)).2.2.1]
  exact parameter_prefix_ld_points p thread (answers p) 6 (by decide)

#print axioms matrix_load_ld_points
#print axioms entry_ld_points
#print axioms inactive_final_ld_points
end AmpereTiledMatmul.Witness
