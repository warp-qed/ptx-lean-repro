import Kernels.AmpereTiledMatmul.WitnessBarrierProtocolProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Proof-only identities of native events; boundary/observer events are
excluded from this projection, not from the model or actual execution. -/
def nativeOrigin (event : Event SymbolicByte) : Option EventOrigin:=
  match event.origin with
  | .program point=>some (.program point)
  | .asynchronous issuer clock agent slot=>some (.asynchronous issuer clock agent slot)
  | _=>none
def nativeOrigins (events : List (Event SymbolicByte)) : List EventOrigin:=
  events.filterMap nativeOrigin

theorem native_origins_append (first second : List (Event SymbolicByte)) :
    nativeOrigins (first++second)=nativeOrigins first++nativeOrigins second := List.filterMap_append

theorem copy_native_origins (issuer : ThreadId) (clock : Nat)
    (read write : MemoryAccess SymbolicByte) :
    nativeOrigins (cpAsyncEvents issuer clock (some read) write)=
      [.program ⟨issuer,clock,0,0⟩,.asynchronous issuer clock 0 0,.asynchronous issuer clock 0 1] := rfl

theorem publication_native_origins (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    nativeOrigins (copyPublished p thread s).events=nativeOrigins s.events++
      [.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
       .program ⟨(geometry p).threadId thread,s.instruction+1,0,0⟩,
       .program ⟨(geometry p).threadId thread,s.instruction+2,0,0⟩,
       .program ⟨(geometry p).threadId thread,s.instruction+2,1,1⟩] := by
  rw [publication_actual_events]
  simp [nativeOrigins,List.filterMap_append,nativeOrigin]

theorem matrix_load_native_origins {spec : LdMatrixInstruction} (data : MachineState.LdMatrixData spec)
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (identity : data.order=EventOrder.identity (2*spec.count.registers)) :
    nativeOrigins (data.next s geometry thread).events=
      nativeOrigins s.events++[.program ⟨geometry.threadId thread,s.instruction,0,0⟩]++
        (List.finRange (2*spec.count.registers)).map (fun i=>
          .program ⟨geometry.threadId thread,s.instruction,i.val+1,i.val+1⟩) := by
  rw [data.emitted_events]
  simp [nativeOrigins,List.filterMap_append,List.filterMap_map,Function.comp_def,
    nativeOrigin,MachineState.LdMatrixData.controlEvent,MachineState.LdMatrixData.readEvent,
    identity,EventOrder.identity]

theorem mma_next_native_origins (data : MachineState.MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction) :
    nativeOrigins (data.next s geometry thread spec).events=
      nativeOrigins s.events++[.program ⟨geometry.threadId thread,s.instruction,0,0⟩] := by
  rw [data.emitted_event]
  simp [nativeOrigins,List.filterMap_append,nativeOrigin]

theorem tail_native_origins (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    nativeOrigins (tailPrefix p thread s a b counter 4).events=nativeOrigins s.events++
      [.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
       .program ⟨(geometry p).threadId thread,s.instruction,1,1⟩] := by
  simp [tailPrefix,tailBarrier,tailDst,MachineState.emitKinds,MachineState.write,MachineState.advance,
    nativeOrigins,List.filterMap_append,nativeOrigin]

theorem store_next_native_origins (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) :
    nativeOrigins (storeNext p thread s access).events=
      nativeOrigins s.events++[.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩] := by
  simp [storeNext,MachineState.emitMemory,MachineState.advance,nativeOrigins,List.filterMap_append,nativeOrigin]

theorem exit_native_origins (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    nativeOrigins (exitResult p thread s).events=
      nativeOrigins s.events++[.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩] := by
  change nativeOrigins (s.events++[_])=_
  simp [nativeOrigins,List.filterMap_append,nativeOrigin]

theorem parameter_result_native_origins (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) :
    nativeOrigins (parameterResult p thread s slot value encoded size).events=
      nativeOrigins s.events++[.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩] := by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    nativeOrigins,List.filterMap_append,nativeOrigin]

theorem parameter_prefix_native_origins (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 →
      nativeOrigins (parameterPrefix p thread answers count).events=
        (List.range (count+1)).map (fun clock=>EventOrigin.program ⟨(geometry p).threadId thread,clock,0,0⟩) := by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have active : count<6:=by omega
    have clock:=(parameter_prefix_frame p thread answers count (by omega)).2.2.2
    simp only [parameterPrefix,active,↓reduceDIte,parameter_result_native_origins,ih (by omega),clock]
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem entry_native_origins (p : Params) (thread : ThreadCoord (geometry p)) :
    nativeOrigins (entry p thread).events=
      (List.range 7).map (fun clock=>EventOrigin.program ⟨(geometry p).threadId thread,clock,0,0⟩) := by
  let s6:=start p thread
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  change nativeOrigins (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).events=_
  rw [shared,copies,tile]
  exact parameter_prefix_native_origins p thread (answers p) 6 (by decide)

#print axioms matrix_load_native_origins
#print axioms parameter_prefix_native_origins
#print axioms entry_native_origins
end AmpereTiledMatmul.Witness
