import Kernels.AmpereTiledMatmul.BootstrapObserved
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def parameterSequence (cta : Fin 2) (lane : Fin 32) : List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry params).threadId (thread cta lane),0,0,0⟩,.threadStart⟩]++
  (List.finRange 6).map (fun slot=>
    parameterEvent params (thread cta lane) slot (answers cta slot).encoded (answers cta slot).size)

theorem start_events (cta : Fin 2) (lane : Fin 32) :
    (start cta lane).events=parameterSequence cta lane := rfl

def publicationSequence (lane : Fin 32) : List (Event SymbolicByte) :=
  cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 78
    (some (copyReadA lane)) (copyWriteA lane)++
  cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 79
    (some (copyReadB lane)) (copyWriteB lane)++
  [⟨.program ⟨(geometry params).threadId (thread 1 lane),80,0,0⟩,.asyncCommit .copy⟩,
   ⟨.program ⟨(geometry params).threadId (thread 1 lane),81,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
   ⟨.program ⟨(geometry params).threadId (thread 1 lane),82,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩,
   ⟨.program ⟨(geometry params).threadId (thread 1 lane),82,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩]

theorem after_b_events (lane : Fin 32) :
    (afterCopyB lane).events=parameterSequence 1 lane++
      cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 78
        (some (copyReadA lane)) (copyWriteA lane)++
      cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 79
        (some (copyReadB lane)) (copyWriteB lane) := by
  have a : (afterCopyA lane).events=(guarded 1 lane).events++
      cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 78
        (some (copyReadA lane)) (copyWriteA lane) := by
    simp only [afterCopyA,MachineState.advance,(guarded_control 1 lane).2.2.2]
  have b : (afterCopyB lane).events=(afterCopyA lane).events++
      cpAsyncEvents ((geometry params).threadId (thread 1 lane)) 79
        (some (copyReadB lane)) (copyWriteB lane) := by
    simp only [afterCopyB,MachineState.advance,(after_a_control lane).2.2.2]
  rw [b,a,guarded_events,start_events]

theorem publication_events (lane : Fin 32) :
    (published lane).events=parameterSequence 1 lane++publicationSequence lane := by
  have h:=publication_actual_events params (thread 1 lane) (afterCopyB lane)
  change (copyPublished params (thread 1 lane) (afterCopyB lane)).events=_
  rw [h,after_b_events,(after_b_control lane).2.2.2]
  simp only [publicationSequence,List.append_assoc]

def matrixEvents (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec)
    (lane : Fin 32) (pc clock : Nat) : List (Event SymbolicByte) :=
  [⟨.program ⟨(geometry params).threadId (thread 1 lane),clock,0,0⟩,
    .ldMatrix (d.record {pc:=pc})⟩]++
  (List.finRange (2*spec.count.registers)).map (fun i=>
    ⟨.program ⟨(geometry params).threadId (thread 1 lane),clock,i.val+1,(d.order.rank i).val+1⟩,
      .memory ⟨.gpuThread ((geometry params).threadId (thread 1 lane)),.load,
        ⟨.weak,none,.generic⟩,some (d.accesses i),none⟩⟩)

theorem matrix_events (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec)
    (lane : Fin 32) (s : MachineState) (pc clock : Nat) (hp : s.pc=pc) (hi : s.instruction=clock) :
    (d.next s (geometry params) (thread 1 lane)).events=s.events++matrixEvents spec d lane pc clock := by
  rw [d.emitted_events]
  simp only [matrixEvents,MachineState.LdMatrixData.record,hp,hi,List.append_assoc]

theorem loaded_a_events (lane : Fin 32) :
    (loadedA lane).events=parameterSequence 1 lane++publicationSequence lane++
      matrixEvents loadAInstruction (dataA lane) lane 82 83 := by
  have h:=matrix_events loadAInstruction (dataA lane) lane (published lane) 82 83
    (published_control lane).1 (published_control lane).2.2.2
  change ((dataA lane).next (published lane) (geometry params) (thread 1 lane)).events=_
  rw [h,publication_events]

theorem loaded_b_events (lane : Fin 32) :
    (loadedB lane).events=parameterSequence 1 lane++publicationSequence lane++
      matrixEvents loadAInstruction (dataA lane) lane 82 83++
      matrixEvents loadBInstruction (dataB lane) lane 83 84 := by
  have h:=matrix_events loadBInstruction (dataB lane) lane (loadedA lane) 83 84
    (loaded_a_control lane).1 (loaded_a_control lane).2.2.2
  change ((dataB lane).next (loadedA lane) (geometry params) (thread 1 lane)).events=_
  rw [h,loaded_a_events]

noncomputable def matrixMultiplyEvent (lane : Fin 32) : Event SymbolicByte :=
  ⟨.program ⟨(geometry params).threadId (thread 1 lane),85,0,0⟩,
    .mma16816 (mmaData.record {pc:=84} mmaInstruction)⟩

theorem multiplied_events (lane : Fin 32) :
    (multiplied lane).events=parameterSequence 1 lane++publicationSequence lane++
      matrixEvents loadAInstruction (dataA lane) lane 82 83++
      matrixEvents loadBInstruction (dataB lane) lane 83 84++[matrixMultiplyEvent lane] := by
  have h:=MachineState.MmaData.emitted_event mmaData (loadedB lane)
    (geometry params) (thread 1 lane) mmaInstruction
  change (mmaData.next (loadedB lane) (geometry params) (thread 1 lane) mmaInstruction).events=_
  rw [h,loaded_b_events]
  simp only [matrixMultiplyEvent,MachineState.MmaData.record,
    (loaded_b_control lane).1,(loaded_b_control lane).2.2.2]

theorem tail_events (p : Params) (t : ThreadCoord (geometry p)) (s : MachineState)
    (a b : BitVec 64) (counter : Word) :
    (tailPrefix p t s a b counter 4).events=s.events++
      [⟨.program ⟨(geometry p).threadId t,s.instruction,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩,
       ⟨.program ⟨(geometry p).threadId t,s.instruction,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩] := by
  simp [tailPrefix,tailBarrier,MachineState.emitKinds,MachineState.write,MachineState.advance]

noncomputable def activeSequence (lane : Fin 32) : List (Event SymbolicByte) :=
  publicationSequence lane++
    matrixEvents loadAInstruction (dataA lane) lane 82 83++
    matrixEvents loadBInstruction (dataB lane) lane 83 84++[matrixMultiplyEvent lane]++
    [⟨.program ⟨(geometry params).threadId (thread 1 lane),86,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩,
     ⟨.program ⟨(geometry params).threadId (thread 1 lane),86,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩]

theorem cycle_end_events (lane : Fin 32) :
    (cycleEnd lane).events=parameterSequence 1 lane++activeSequence lane := by
  have h:=tail_events params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0
  change (tailPrefix params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0 4).events=_
  rw [h,multiplied_events,(multiplied_control lane).2.2.2]
  simp only [activeSequence,List.append_assoc]

#print axioms start_events
#print axioms after_b_events
#print axioms publication_events
#print axioms matrix_events
#print axioms loaded_a_events
#print axioms loaded_b_events
#print axioms multiplied_events
#print axioms tail_events
#print axioms cycle_end_events
end AmpereTiledMatmul.ParameterDependencyForward
