import Common.PTX.OrdinaryInputRules
import Kernels.HopperMatmul.WitnessSourceLoopProof
import Common.PTX.RealMemoryForwardRules
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The four actual store displacements fit the source's signed32 immediate. -/
private theorem output_displacement_fixed (element : Fin 4) :
    BitVec.ofInt 64 ((Int.ofNat (outputDelta element)).bmod 4294967296)=
      BitVec.ofNat 64 (outputDelta element):=by
  fin_cases element <;> rfl

/-- The source's actual output cell is allocated and aligned under original
Pre. This constructs the common byte access,without assuming a successful run. -/
theorem output_access_exists
    (p : Params) (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (element : Fin 4) (value : ℝ) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      access.footprint.space=.global p.launch.device:=by
  let coordinate:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element
  let offset:=4*(coordinate.row.val*8+coordinate.column.val)
  have row:=coordinate.row.isLt
  have column:=coordinate.column.isLt
  change coordinate.column.val<8 at column
  have span : offset+4≤p.byteLength .c:=by
    change offset+4≤2048
    dsimp only [offset]
    omega
  have aligned : (p.c.toNat+offset)%4=0:=by
    have alignment:=pre.aligned .c
    change p.c.toNat%4=0 at alignment
    simp [offset,Nat.add_mod,alignment]
  obtain ⟨access,made⟩:=buffer_access_exists p initial a b pre thread .c offset
    ⟨4,by decide,realBytes .f32 value⟩ span aligned
  have raw : ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))=
      BitVec.ofNat 64 (p.c.toNat+offset):=by
    rw [BitVec.add_assoc,actual_output_cell_address p thread element,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access:=by rw [raw];exact made
  obtain ⟨address,resolved,spaceEq,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p) ((geometry p).threadId thread) .global _ ⟨4,by decide,realBytes .f32 value⟩ 4 access actual
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  change some (MemorySpace.global p.launch.device)=some address.space at projected
  exact ⟨access,actual,spaceEq.trans (Option.some.inj projected).symm⟩

/-- Construct and execute all four actual f32 source stores,retaining their
StoreTrace and common access checks. Stores consume no ordinary-data queries. -/
theorem original_output_writes_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry : MachineState) (index : Nat)
    (values : Fin 4 → ℝ) (reached : runState p profile thread O index=entry)
    (pc : entry.pc=63) (running : entry.status=.running)
    (pointer : entry.registers 26=some (.bits 64 (p.c+outputOffset (threadWord p thread))))
    (registers : ∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 (values element))) :
    ∃ written,runState p profile thread O (index+4)=written ∧
      StoreTrace p thread (p.c+outputOffset (threadWord p thread)) values entry 4 written:=by
  have storePrefixes : ∀ count,count≤4 → ∃ written,runState p profile thread O (index+count)=written ∧
      StoreTrace p thread (p.c+outputOffset (threadWord p thread)) values entry count written:=by
    intro count bound
    induction count with
    | zero=>exact ⟨entry,by simpa only [Nat.add_zero] using reached,.empty⟩
    | succ count ih=>
      obtain ⟨state,executed,trace⟩:=ih (by omega)
      let element : Fin 4:=⟨count,by omega⟩
      have frame:=trace.frame
      obtain ⟨access,made,space⟩:=output_access_exists p initial a b pre thread element (values element)
      have pointerHere : state.registers 26=some (.bits 64 (p.c+outputOffset (threadWord p thread))):=
        (congrFun frame.2.2.2.2 26).trans pointer
      have valueHere : state.registers (30+element.val)=some (.real .f32 (values element)):=
        (congrFun frame.2.2.2.2 (30+element.val)).trans (registers element)
      have pointerRead : state.memoryPointer (geometry p) thread (outputStoreAddress element)=
          .ok ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element)):=by
        simp [outputStoreAddress,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
          pointerHere,bind,pure,Except.bind,Except.pure]
        exact output_displacement_fixed element
      have valueRead : state.operand (geometry p) thread (.register (30+element.val))=.ok (.real .f32 (values element)):=by
        simp [MachineState.operand,valueHere,pure,Except.pure]
      have evaluated:=RealMemory.actual_store (geometry p) thread (memory p) state
        (.register (30+element.val)) (outputStoreAddress element) _ (values element) access
        pointerRead valueRead made (by rw [space];rfl)
        (by rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,space])
      have writtenRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
        (index+count) state (RealMemory.writeResult (geometry p) thread state access)
        (.store (outputStoreSpec element)) executed (frame.2.1.trans running)
        (by rw [frame.1,pc];exact output_store_source element) evaluated
      refine ⟨_,?_,.write trace (by omega) access made⟩
      simpa only [Nat.add_assoc] using writtenRun
  exact storePrefixes 4 (by decide)

/-- Execute the actual nine address instructions,four output writes and ret
under original Pre,without using Complete to obtain any of those operations. -/
theorem original_output_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (entry : MachineState) (index : Nat)
    (values : Fin 4 → ℝ) (reached : runState p profile thread O index=entry)
    (pc : entry.pc=54) (running : entry.status=.running)
    (threadIndex : entry.registers 5=some (.bits 32 (threadWord p thread)))
    (base : entry.registers 22=some (.bits 64 p.c))
    (registers : ∀ element : Fin 4,entry.registers (30+element.val)=some (.real .f32 (values element))) :
    ∃ snapshot : OutputSnapshot p thread (threadWord p thread) p.c values entry,
      runState p profile thread O (index+14)=snapshot.final ∧
      snapshot.final.status=.exited ∧ snapshot.final.query=entry.query:=by
  have addressRun:=run_output_address p profile thread O (threadWord p thread) p.c entry index
    pc running threadIndex base reached 9 (by decide)
  have addressFrame:=output_frame (threadWord p thread) p.c entry 9 (by decide)
  have addressPC : (outputPrefix (threadWord p thread) p.c entry 9).pc=63:=by rw [addressFrame.1,pc]
  have addressRunning : (outputPrefix (threadWord p thread) p.c entry 9).status=.running:=addressFrame.2.1.trans running
  have addressRegisters : ∀ element : Fin 4,(outputPrefix (threadWord p thread) p.c entry 9).registers
      (30+element.val)=some (.real .f32 (values element)):=fun element=>
    (output_preserves_accumulators (threadWord p thread) p.c entry element).trans (registers element)
  obtain ⟨written,writtenRun,trace⟩:=original_output_writes_exists p profile initial a b pre thread O
    (outputPrefix (threadWord p thread) p.c entry 9) (index+9) values addressRun addressPC addressRunning
    (output_pointer_register (threadWord p thread) p.c entry) addressRegisters
  have frame:=trace.frame
  have writtenPC : written.pc=67:=by rw [frame.1,addressPC]
  have writtenRunning : written.status=.running:=frame.2.1.trans addressRunning
  have exitedRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
    (index+9+4) written (exitState p thread written) (.scalar .exit) writtenRun writtenRunning
    (by rw [writtenPC];exact exit_source) rfl
  let snapshot : OutputSnapshot p thread (threadWord p thread) p.c values entry:=⟨written,trace⟩
  refine ⟨snapshot,?_,rfl,?_⟩
  · simpa only [Nat.add_assoc,OutputSnapshot.final,snapshot] using exitedRun
  · change written.query=entry.query
    exact frame.2.2.1.trans addressFrame.2.2.1

#print axioms output_access_exists
#print axioms original_output_writes_exists
#print axioms original_output_exists
end HopperMatmul.Witness
