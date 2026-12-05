import Kernels.MoERouting.ConstructiveRunRules
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem run_thread_data (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p O) :
    runState p profile thread O 20=d.final p thread := by
  let s:=d.state p thread
  have h4 : runState p profile thread O 4=s :=
    run_parameters_of_answers p profile thread O d.answers ha.1 4 (by omega)
  obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread d.answers 4 (by omega)
  change s.pc=4 at hpc
  change s.status=.running at hs
  change s.query=0 at hq
  have hl : s.registers 7=some (.bits 64 d.leftPtr) :=
    (parameter_prefix_register p thread d.answers 0).trans (congrArg some hd.1)
  have hr : s.registers 8=some (.bits 64 d.rightPtr) :=
    (parameter_prefix_register p thread d.answers 1).trans (congrArg some hd.2.1)
  have hout : s.registers 9=some (.bits 64 d.outputPtr) :=
    (parameter_prefix_register p thread d.answers 2).trans (congrArg some hd.2.2.1)
  have hn : s.registers 1=some (.bits 32 d.n) :=
    (parameter_prefix_register p thread d.answers 3).trans (congrArg some hd.2.2.2.1)
  have h10:=run_guard_of_parameters p profile thread O s d.n hpc hs hn h4
  have valid:=hd.2.2.2.2
  have answers:=ha.2
  cases outcome : d.outcome with
  | inactive=>
    rw [outcome] at valid
    have h11:=inactive_run_exits p profile thread O s d.n hs valid h10
    have exited : (runState p profile thread O 11).status=.exited := by rw [h11];rfl
    have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O 11 9 exited
    change runState p profile thread O 20=runState p profile thread O 11 at freeze
    rw [freeze,h11]
    simp only [ThreadData.final,outcome]
    rfl
  | active left right read0 read1 write=>
    rw [outcome] at valid answers
    have h12:=active_run_input_pointer p profile thread O s d.n d.leftPtr hpc hs hl valid.1 h10
    let inputState:=afterInputPointer p thread s d.n d.leftPtr
    have inputRunning : inputState.status=.running := by
      simp [inputState,afterInputPointer,afterOffset,afterGuard,valid.1,afterCompare,afterIndex,
        afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hs]
    have inputPC : inputState.pc=12 := by
      simp [inputState,afterInputPointer,afterOffset,afterGuard,valid.1,afterCompare,afterIndex,
        afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc]
    have input : inputState.evalLoad (geometry p) thread (memory p) O inputLoad=
        .ok (inputResult p thread inputState left read0) :=
      actual_input_load p thread inputState O
        (d.leftPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) left read0
        (by change Except.ok ((d.leftPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_;simp)
        (by simpa [inputState,afterInputPointer,afterOffset,afterGuard,valid.1,afterCompare,afterIndex,
          afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hq] using answers.1)
        valid.2.1
    have h13:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 12
      inputState (inputResult p thread inputState left read0) (.load inputLoad) h12 inputRunning
      (by rw [inputPC];rfl) input
    let first:=inputResult p thread inputState left read0
    have firstRunning : first.status=.running := inputRunning
    have firstPC : first.pc=13 := by change inputState.pc+1=13;omega
    have firstRight : first.registers 8=some (.bits 64 d.rightPtr) := by
      simpa [first,inputState,inputResult,afterInputPointer,afterOffset,afterGuard,valid.1,afterCompare,
        afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using hr
    have firstOffset : first.registers 10=some (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) := by
      simp [first,inputState,inputResult,afterInputPointer,afterOffset,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put]
    let pointer:=secondPointer first d.rightPtr (BitVec.ofNat 64 ((indexWord p thread).toNat*4))
    have h14:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 13
      first pointer (.scalar (.integerBinary .add false .w64 11 (.register 8) (.register 10)))
      h13 firstRunning (by rw [firstPC];rfl)
      (actual_second_pointer p profile thread O first _ _ firstRight firstOffset)
    have pointerRunning : pointer.status=.running := firstRunning
    have pointerPC : pointer.pc=14 := by change first.pc+1=14;omega
    have loadRight : pointer.evalLoad (geometry p) thread (memory p) O secondLoad=
        .ok (secondResult p thread pointer right read1) :=
      actual_second_load p thread pointer O
        (d.rightPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) right read1
        (by change Except.ok ((d.rightPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_;simp)
        (by simpa [pointer,first,inputState,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,valid.1,
          afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,
          MachineState.emitMemory,hq] using answers.2)
        valid.2.2.1
    let both:=secondResult p thread pointer right read1
    have h15:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 14
      pointer both (.load secondLoad) h14 pointerRunning (by rw [pointerPC];rfl) loadRight
    have bothRunning : both.status=.running := pointerRunning
    have bothPC : both.pc=15 := by change pointer.pc+1=15;omega
    have leftReg : both.registers 12=some (.real .f32 left) := by
      simp [both,pointer,first,secondResult,secondPointer,inputResult,MachineState.write,
        MachineState.advance,MachineState.emitMemory,PTX.put]
    have rightReg : both.registers 13=some (.real .f32 right) := by
      simp [both,secondResult,MachineState.write,PTX.put]
    have h17:=actual_decision_segment p thread profile O 15 both left right h15 bothRunning bothPC leftReg rightReg
    change runState p profile thread O 17=selectedState both left right at h17
    let result:=decisionState p thread s d.n d.leftPtr d.rightPtr left right read0 read1
    have resultRunning : result.status=.running := bothRunning
    have resultPC : result.pc=17 := by change both.pc+1+1=17;omega
    have resultOutput : result.registers 9=some (.bits 64 d.outputPtr) := by
      simpa [result,decisionState,scorePairState,selectedState,compared,secondResult,secondPointer,
        inputResult,afterInputPointer,afterOffset,afterGuard,valid.1,afterCompare,afterIndex,
        afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using hout
    have resultOffset : result.registers 10=some (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) := by
      simp [result,decisionState,scorePairState,selectedState,compared,secondResult,secondPointer,
        inputResult,afterInputPointer,afterOffset,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put]
    have resultValue : result.registers 6=some (.bits 32 (routeWord left right)) :=
      actual_route_register _ left right
    let beforeStore:=outputPointer result d.outputPtr (BitVec.ofNat 64 ((indexWord p thread).toNat*4))
    have h18:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 17
      result beforeStore (.scalar (.integerBinary .add false .w64 11 (.register 9) (.register 10)))
      h17 resultRunning (by rw [resultPC];rfl)
      (actual_route_pointer p profile thread O result _ _ resultOutput resultOffset)
    have storeRunning : beforeStore.status=.running := resultRunning
    have storePC : beforeStore.pc=18 := by change result.pc+1=18;omega
    have storeValue : beforeStore.registers 6=some (.bits 32 (routeWord left right)) := by
      simpa [beforeStore,outputPointer,MachineState.write,MachineState.advance,PTX.put] using resultValue
    have store : beforeStore.evalStore (geometry p) thread (memory p) outputStore=
        .ok (outputResult p thread beforeStore write) :=
      actual_output_store p thread beforeStore
        (d.outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) (routeWord left right) write
        (by change Except.ok ((d.outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_;simp)
        storeValue valid.2.2.2
    have h19:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 18
      beforeStore (outputResult p thread beforeStore write) (.store outputStore) h18 storeRunning
      (by rw [storePC];rfl) store
    have afterStoreRunning : (outputResult p thread beforeStore write).status=.running := storeRunning
    have afterStorePC : (outputResult p thread beforeStore write).pc=19 := by change beforeStore.pc+1=19;omega
    have h20:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 19
      (outputResult p thread beforeStore write) (exitResult p thread (outputResult p thread beforeStore write))
      (.scalar .exit) h19 afterStoreRunning (by rw [afterStorePC];rfl) rfl
    simpa only [ThreadData.final,outcome] using h20

#print axioms run_thread_data
end MoERouting
