import Kernels.AmpereTiledMatmul.WitnessLdProtocolProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Proof-only projection of BOTH original barrier event forms. false is
arrival, true is return; this does not generate or pair model events. -/
def barrierProjection (returning : Bool) (event : Event SymbolicByte) :
    Option (ProgramPoint × BarrierUse):=
  if returning then event.barrierReturn? else event.barrierArrival?
def barrierRecords (returning : Bool) (events : List (Event SymbolicByte)) :
    List (ProgramPoint × BarrierUse):=events.filterMap (barrierProjection returning)
def barrierSlot (returning : Bool) : Nat:=if returning then 1 else 0

theorem barrier_records_append (returning : Bool) (first second : List (Event SymbolicByte)) :
    barrierRecords returning (first++second)=
      barrierRecords returning first++barrierRecords returning second := List.filterMap_append

theorem copy_barrier_records (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) :
    barrierRecords returning (cpAsyncEvents ((geometry p).threadId thread) instruction read write)=[] := by
  cases returning <;> cases read <;> rfl

theorem publication_barrier_records (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (s : MachineState) :
    barrierRecords returning (copyPublished p thread s).events=barrierRecords returning s.events++
      [(⟨(geometry p).threadId thread,s.instruction+2,barrierSlot returning,barrierSlot returning⟩,
        ⟨0,none,true⟩)] := by
  rw [publication_actual_events]
  cases returning <;> simp [barrierRecords,barrierProjection,barrierSlot,List.filterMap_append,
    Event.barrierArrival?,Event.barrierReturn?]

theorem matrix_load_barrier_records (returning : Bool) {spec : LdMatrixInstruction}
    (data : MachineState.LdMatrixData spec) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    barrierRecords returning (data.next s geometry thread).events=barrierRecords returning s.events := by
  rw [data.emitted_events]
  cases returning <;> simp [barrierRecords,barrierProjection,List.filterMap_append,List.filterMap_map,
    Event.barrierArrival?,Event.barrierReturn?]

theorem mma_next_barrier_records (returning : Bool) (data : MachineState.MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction) :
    barrierRecords returning (data.next s geometry thread spec).events=barrierRecords returning s.events := by
  rw [data.emitted_event]
  cases returning <;> simp [barrierRecords,barrierProjection,List.filterMap_append,
    Event.barrierArrival?,Event.barrierReturn?]

theorem tail_barrier_records (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    barrierRecords returning (tailPrefix p thread s a b counter 4).events=barrierRecords returning s.events++
      [(⟨(geometry p).threadId thread,s.instruction,barrierSlot returning,barrierSlot returning⟩,
        ⟨0,none,true⟩)] := by
  cases returning <;> simp [tailPrefix,tailBarrier,tailDst,MachineState.emitKinds,MachineState.write,
    MachineState.advance,barrierRecords,barrierProjection,barrierSlot,List.filterMap_append,
    Event.barrierArrival?,Event.barrierReturn?]

theorem store_next_barrier_records (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (access : MemoryAccess SymbolicByte) :
    barrierRecords returning (storeNext p thread s access).events=barrierRecords returning s.events := by
  cases returning <;> simp [storeNext,MachineState.emitMemory,MachineState.advance,barrierRecords,
    barrierProjection,List.filterMap_append,Event.barrierArrival?,Event.barrierReturn?]

theorem exit_barrier_records (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (s : MachineState) :
    barrierRecords returning (exitResult p thread s).events=barrierRecords returning s.events := by
  change barrierRecords returning (s.events++[_])=_
  cases returning <;> simp [barrierRecords,barrierProjection,List.filterMap_append,
    Event.barrierArrival?,Event.barrierReturn?]

theorem parameter_result_barrier_records (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (slot : ParameterSlot)
    (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    barrierRecords returning (parameterResult p thread s slot value encoded size).events=
      barrierRecords returning s.events := by
  cases returning <;> simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    barrierRecords,barrierProjection,List.filterMap_append,Event.barrierArrival?,Event.barrierReturn?]

theorem parameter_prefix_barrier_records (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → barrierRecords returning (parameterPrefix p thread answers count).events=[] := by
  intro count bound
  induction count with
  | zero=>cases returning <;> rfl
  | succ count ih=>
    have active : count<6:=by omega
    simp only [parameterPrefix,active,↓reduceDIte,parameter_result_barrier_records]
    exact ih (by omega)

theorem entry_barrier_records (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p)) :
    barrierRecords returning (entry p thread).events=[] := by
  let s6:=start p thread
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  change barrierRecords returning (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).events=[]
  rw [shared,copies,tile]
  exact parameter_prefix_barrier_records returning p thread (answers p) 6 (by decide)

theorem inactive_final_barrier_records (returning : Bool) (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    barrierRecords returning (runState p profile thread tail 21).events=[] := by
  rw [actual_inactive_exit p profile thread tail inactive,exit_barrier_records,
    (dispatch_frame p thread p.m p.n (start p thread)).2.2.1]
  exact parameter_prefix_barrier_records returning p thread (answers p) 6 (by decide)

#print axioms publication_barrier_records
#print axioms tail_barrier_records
#print axioms entry_barrier_records
#print axioms inactive_final_barrier_records
end AmpereTiledMatmul.Witness
