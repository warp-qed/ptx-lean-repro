import Kernels.MoEExperts.ThreadDataProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def outputEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩
def exitEvent (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,.threadExit⟩
def ThreadData.events (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
  (List.finRange 9).map (fun slot=>parameterEvent p thread slot (d.answers slot).encoded (d.answers slot).size)++
  (match d.outcome with
    | .rowInactive | .colInactive=>[]
    | .unselected _ route write=>[routeEvent p thread 28 route,outputEvent p thread 37 write]
    | .selected _ route history write=>
      [routeEvent p thread 28 route]++historyEvents p thread 39 history++
      [outputEvent p thread (46+9*history.length) write])++
  [exitEvent p thread d.exitInstruction]

theorem parameter_prefix_events (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    (parameterPrefix p thread answers 9).events=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
      (List.finRange 9).map (fun slot=>parameterEvent p thread slot (answers slot).encoded (answers slot).size) := by
  simp [parameterPrefix,parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    MachineState.initial,parameterEvent,List.finRange]

theorem selected_entry_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    (selectedEntry p thread s value access).instruction=s.instruction+29 ∧
    (selectedEntry p thread s value access).query=s.query+1 ∧
    (selectedEntry p thread s value access).events=
      s.events++[routeEvent p thread (s.instruction+18) access]:=by
  have before:=route_stage_frame p thread s value access activeRow activeCol
  have after:=initial_frame p thread (routeStageState p thread s value access) 7 (by omega)
  exact ⟨by change (initialPrefix p thread _ 7).instruction=_;rw [after.2.2.2.1,before.2.2.2.1],
    after.2.2.1.trans before.2.2.1,after.2.2.2.2.trans before.2.2.2.2.1⟩

theorem unselected_final_events (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (value : BitVec 32) (route write : MemoryAccess SymbolicByte)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    (unselectedFinal p thread s value route write).events=
      s.events++[routeEvent p thread (s.instruction+18) route,
        outputEvent p thread (s.instruction+27) write,exitEvent p thread (s.instruction+28)]:=by
  have dispatch:=route_stage_frame p thread s value route activeRow activeCol
  have output:=output_prefix_frame (routeStageState p thread s value route)
    (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5 (by omega)
  simp only [unselectedFinal,exitResult,outputResult,RealMemory.writeResult,
    MachineState.advance,MachineState.emitMemory,output.2.2.2.1,output.2.2.2.2,
    dispatch.2.2.2.1,dispatch.2.2.2.2.1]
  simp [outputEvent,exitEvent,List.append_assoc,Nat.add_assoc]

theorem selected_final_events (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (s : MachineState) (value : BitVec 32) (route write : MemoryAccess SymbolicByte)
    (history : List IterationData)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (valid : HistoryValid p thread O (selectedEntry p thread s value route) p.arena.d
      (p.arena.pointer 3+xRowBytes p thread)
      (selectedWeight p thread+columnBytes p thread) (strideBytes p) history) :
    (selectedFinal p thread s value route history write).events=
      s.events++[routeEvent p thread (s.instruction+18) route]++
        historyEvents p thread (s.instruction+29) history++
        [outputEvent p thread (s.instruction+36+9*history.length) write,
          exitEvent p thread (s.instruction+37+9*history.length)]:=by
  let entry:=selectedEntry p thread s value route
  let lastState:=historyState p thread entry p.arena.d
    (p.arena.pointer 3+xRowBytes p thread)
    (selectedWeight p thread+columnBytes p thread) (strideBytes p) history
  have initial:=selected_entry_frame p thread s value route activeRow activeCol
  have metadata:=history_metadata p thread O entry p.arena.d
    (p.arena.pointer 3+xRowBytes p thread)
    (selectedWeight p thread+columnBytes p thread) (strideBytes p) history valid
  have historyE:=history_events p thread O entry p.arena.d
    (p.arena.pointer 3+xRowBytes p thread)
    (selectedWeight p thread+columnBytes p thread) (strideBytes p) history valid
  have stopClock : (loopGuarded lastState p.arena.d history.length).instruction=lastState.instruction+2:=by
    cases h : loopInactive p.arena.d history.length <;>
      simp [loopGuarded,loopCompared,h,MachineState.write,MachineState.advance,Nat.add_assoc]
  have stopEvents : (loopGuarded lastState p.arena.d history.length).events=lastState.events:=by
    cases h : loopInactive p.arena.d history.length <;>
      simp [loopGuarded,loopCompared,h,MachineState.write,MachineState.advance]
  have output:=output_prefix_frame (loopGuarded lastState p.arena.d history.length)
    (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5 (by omega)
  change (exitResult p thread (outputResult p thread
    (outputPrefix (loopGuarded lastState p.arena.d history.length)
      (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread) 5) write)).events=_
  simp only [exitResult,outputResult,RealMemory.writeResult,MachineState.advance,MachineState.emitMemory,
    output.2.2.2.1,output.2.2.2.2,stopClock,stopEvents]
  change (lastState.events++[outputEvent p thread (lastState.instruction+2+5) write])++
    [exitEvent p thread (lastState.instruction+2+5+1)]=_
  change (historyState p thread entry p.arena.d
    (p.arena.pointer 3+xRowBytes p thread)
    (selectedWeight p thread+columnBytes p thread) (strideBytes p) history).events=_ at historyE
  have lastClock : lastState.instruction=entry.instruction+9*history.length:=metadata.2
  rw [historyE,lastClock]
  change (entry.events++historyEvents p thread entry.instruction history++
    [outputEvent p thread (entry.instruction+9*history.length+2+5) write])++
    [exitEvent p thread (entry.instruction+9*history.length+2+5+1)]=_
  rw [initial.1,initial.2.2]
  have c1 : s.instruction+29+9*history.length+2+5=s.instruction+36+9*history.length:=by omega
  have c2 : s.instruction+29+9*history.length+2+5+1=s.instruction+37+9*history.length:=by omega
  rw [c2,c1]
  simp [List.append_assoc]

#print axioms parameter_prefix_events
#print axioms selected_entry_frame
#print axioms unselected_final_events
#print axioms selected_final_events
end MoEExperts
