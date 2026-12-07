import Kernels.HopperMatmulParam.OutputBytePositionProof
import Kernels.HopperMatmulParam.MemoryRaceFoundationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure TaggedOutputWrite
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) where
  thread : ThreadCoord (geometry p)
  snapshot : RawExecutionSnapshot p initial profile thread
    (e.execution.oracle thread) (e.execution.steps thread)
  element : Fin 4
  access : MemoryAccess SymbolicByte
  size : access.footprint.size=4
  made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
    ((p.c+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))
      ⟨4,by decide,realBytes .f32 (snapshot.values element)⟩ 4=.ok access
  physical : access.atPhysical (memory p initial).layout byte value
  here : (w.graph e).event? id=some
    ⟨.program ⟨(geometry p).threadId thread,
      (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9).instruction+element.val,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩
  found : (w.graph e).memory? id=some
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩
  index : Fin access.footprint.size
  position : byte=⟨2,4*((wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val*8+
    (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val)+index.val⟩
  payload : value=realBytes .f32 (snapshot.values element) (index.cast size)

theorem graph_tagged_output_write
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes id byte value) (allocation : byte.allocation=2) :
    Nonempty (TaggedOutputWrite p profile initial e w id byte value) := by
  obtain ⟨operation,found,access,selected,physical⟩:=written
  change (w.graph e).memory? id=some operation at found
  have global:=graph_write_to_C_is_global p profile initial a b pre e complete w
    id operation access found selected byte value allocation physical
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨site,inDomain,rfl,eventHere⟩
  · obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
    have inFinal : event∈snapshot.output.final.events := by
      change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    obtain ⟨element,made,eventEq⟩:=snapshot.global_write_source a b pre event operation access
      inFinal memoryHere selected ⟨p.launch.device,global⟩
    have output:=(snapshot.entry.fixed_inputs p initial profile a b pre thread (e.execution.oracle thread)).2.2.1
    rw [output] at made
    have actualMemory : (w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
      simp [ExecutionGraph.memory?,eventHere,eventEq,Event.memory?]
    obtain ⟨address,resolved,space,base,size,payload,rest⟩:=MachineState.makeMemoryAccess_sound
      (memory p initial) ((geometry p).threadId thread) .global _ _ 4 access made
    obtain ⟨index,layout,actualValue⟩:=access.atPhysical_iff_index _ byte value |>.mp physical
    have actualLayout:=actual_output_store_byte_position p initial a b pre thread element
      (snapshot.values element) access made index
    have position:=Option.some.inj (layout.symm.trans actualLayout)
    have payloadValue:=access.payload_apply_of_heq (realBytes .f32 (snapshot.values element)) size payload index
    refine ⟨⟨thread,snapshot,element,access,size,made,physical,?_,actualMemory,index,position,
      actualValue.symm.trans payloadValue⟩⟩
    rw [eventEq] at eventHere
    exact eventHere
  · cases selected

theorem TaggedOutputWrite.same_write
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {first last : Nat} {byte : PhysicalByte} {firstValue lastValue : SymbolicByte}
    (left : TaggedOutputWrite p profile initial e w first byte firstValue)
    (right : TaggedOutputWrite p profile initial e w last byte lastValue)
    (constraints : CandidateConstraints e w) : first=last := by
  let firstPosition:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId left.thread)) left.element
  let lastPosition:=wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId right.thread)) right.element
  have firstIndex : left.index.val < 4 := by rw [←left.size];exact left.index.isLt
  have lastIndex : right.index.val < 4 := by rw [←right.size];exact right.index.isLt
  have offsets:=congrArg PhysicalByte.offset (left.position.symm.trans right.position)
  change 4*(firstPosition.row.val*8+firstPosition.column.val)+left.index.val=
    4*(lastPosition.row.val*8+lastPosition.column.val)+right.index.val at offsets
  have firstColumn : firstPosition.column.val < 8:=firstPosition.column.isLt
  have lastColumn : lastPosition.column.val < 8:=lastPosition.column.isLt
  have rows : firstPosition.row=lastPosition.row := Fin.ext (by omega)
  have columns : firstPosition.column=lastPosition.column := Fin.ext (by omega)
  have positionEq : firstPosition=lastPosition :=
    congrArg₂ MatrixPosition.mk rows columns
  have owner:=congrArg (fun position : MatrixPosition 64 8=>wgmma64COwner 0 position.row position.column) positionEq
  change wgmma64COwner 0 (wgmma64C 0 _ _).row (wgmma64C 0 _ _).column=
    wgmma64COwner 0 (wgmma64C 0 _ _).row (wgmma64C 0 _ _).column at owner
  have owners := (wgmma64C_owner_unique 0
    (wgmmaThreadLane ((geometry p).threadId left.thread)) left.element).symm.trans
      (owner.trans (wgmma64C_owner_unique 0
        (wgmmaThreadLane ((geometry p).threadId right.thread)) right.element))
  have laneEq:=congrArg Prod.fst owners
  have elementEq:=congrArg Prod.snd owners
  have threadEq : left.thread=right.thread := (geometry p).threadId_injective
    (warpgroup_lane_identifies_thread _ _ (all_same_warpgroup p left.thread right.thread) laneEq)
  have firstEnd : (e.execution.finalState left.thread).instruction=left.snapshot.output.final.instruction:=
    congrArg MachineState.instruction left.snapshot.completedRun
  have lastEnd : (e.execution.finalState right.thread).instruction=right.snapshot.output.final.instruction:=
    congrArg MachineState.instruction right.snapshot.completedRun
  have endEq:=firstEnd.symm.trans
    ((congrArg (fun thread=>(e.execution.finalState thread).instruction) threadEq).trans lastEnd)
  change left.snapshot.output.written.instruction+1=right.snapshot.output.written.instruction+1 at endEq
  have firstClock:=left.snapshot.output.trace.frame.2.2.2.1
  have lastClock:=right.snapshot.output.trace.frame.2.2.2.1
  have clockEq : (outputPrefix (threadWord p left.thread) left.snapshot.entry.output left.snapshot.loopFinal 9).instruction=
      (outputPrefix (threadWord p right.thread) right.snapshot.entry.output right.snapshot.loopFinal 9).instruction := by omega
  have firstPoint:=(w.graph e).program_point_of_event first _ _ left.here rfl
  have lastPoint:=(w.graph e).program_point_of_event last _ _ right.here rfl
  have samePoint :
      (⟨(geometry p).threadId left.thread,
        (outputPrefix (threadWord p left.thread) left.snapshot.entry.output left.snapshot.loopFinal 9).instruction+left.element.val,0,0⟩ : ProgramPoint)=
      ⟨(geometry p).threadId right.thread,
        (outputPrefix (threadWord p right.thread) right.snapshot.entry.output right.snapshot.loopFinal 9).instruction+right.element.val,0,0⟩ := by
    exact congrArg₂ (fun owner clock=>ProgramPoint.mk owner clock 0 0)
      (congrArg ((geometry p).threadId) threadEq)
      (congrArg₂ Nat.add clockEq (congrArg Fin.val elementEq))
  rw [samePoint] at firstPoint
  exact constraints.programPoints first last _ firstPoint lastPoint

#print axioms graph_tagged_output_write
#print axioms TaggedOutputWrite.same_write
end HopperMatmulParam
