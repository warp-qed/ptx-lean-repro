import Kernels.MoERouting.CorrectnessProof
import Common.PTX.IndependentWriterWitnessRules
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem run_parameters_of_answers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : ∀ slot,ParameterArgument slot)
    (ho : ∀ slot,(answers slot).value=(parameterArguments p slot).value) (count : Nat) (hc : count≤4) :
    runState p profile thread O count=parameterPrefix p thread answers count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<4:=by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    let s:=parameterPrefix p thread answers count
    obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread answers count (by omega)
    have hstep:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O count
      s (parameterResult p thread s slot (answers slot).value (answers slot).encoded (answers slot).size)
      (.load (parameterLoad slot)) (ih (by omega)) hs
      (by change program[(parameterPrefix p thread answers count).pc]?=_;rw [hpc];exact source_parameter_fetch slot)
      (by
        have same : answers slot=parameterArguments p slot:=
          parameter_argument_value_injective _ _ (ho slot)
        simpa only [MachineState.evalOpcode,←same] using actual_parameter_load p thread s slot O)
    change runState p profile thread O (count+1)=_ at hstep
    rw [hstep]
    simp [parameterPrefix,hlt,slot,s]
#print axioms run_parameters_of_answers

theorem run_index_of_parameters (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (hpc : s.pc=4) (hs : s.status=.running) (h4 : runState p profile thread O 4=s) :
    runState p profile thread O 8=afterIndex p thread s := by
  have h6 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 4
    s (afterBlock p thread s)
    (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))) h4 hs
    (by rw [hpc];rfl) (actual_move_block p profile thread O _)
  change runState p profile thread O 5=_ at h6
  have h7 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 5
    (afterBlock p thread s)
    (afterBlockSize p thread s)
    (.scalar (.move (.unsigned .w32) 3 (.special .ntidX))) h6
    (by simpa only [afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_block_size p profile thread O _)
  change runState p profile thread O 6=_ at h7
  have h8 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 6
    (afterBlockSize p thread s)
    (afterLocal p thread s)
    (.scalar (.move (.unsigned .w32) 4 (.special .tidX))) h7
    (by simpa only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_local p profile thread O _)
  change runState p profile thread O 7=_ at h8
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 7
    (afterLocal p thread s)
    (afterIndex p thread s)
    (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))) h8
    (by simpa only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_mad p profile thread O _)

theorem run_guard_of_parameters (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hpc : s.pc=4) (hs : s.status=.running) (hrn : s.registers 1=some (.bits 32 n))
    (h5 : runState p profile thread O 4=s) :
    runState p profile thread O 10=afterGuard p thread s n := by
  have h9:=run_index_of_parameters p profile thread O s hpc hs h5
  have h10 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 8
    (afterIndex p thread s)
    (afterCompare p thread s n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)) h9
    (by simpa only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_compare p profile thread O _ n hrn)
  change runState p profile thread O 9=_ at h10
  change MachineState.tick program (geometry p) thread profile (memory p) O (runState p profile thread O 9)=_
  rw [h10]
  have hcs : (afterCompare p thread s n).status=.running := by
    simpa only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance] using hs
  have hcpc : (afterCompare p thread s n).pc=9 := by
    simp only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc]
  simp only [MachineState.tick,hcs,hcpc]
  change (afterCompare p thread s n).step (geometry p) thread
    profile (memory p) O ⟨some ⟨0,false⟩,.scalar (.branch 19)⟩=_
  exact actual_index_branch p profile thread O _ n hs

#print axioms run_index_of_parameters
#print axioms run_guard_of_parameters

theorem actual_input_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread inputLoad.address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory p) O inputLoad=.ok (inputResult p thread s x access) := by
  simp only [MachineState.evalLoad]
  rw [hp]
  simp [inputLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,ha,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,inputResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem actual_second_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread secondLoad.address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory p) O secondLoad=.ok (secondResult p thread s x access) := by
  simp only [MachineState.evalLoad]
  rw [hp]
  simp [secondLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,ha,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,secondResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem actual_output_store (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (raw : BitVec 64) (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread outputStore.address=.ok raw)
    (hv : s.registers 6=some (.bits 32 value))
    (ha : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      (encodeInteger .w32 value) 4=.ok access) :
    s.evalStore (geometry p) thread (memory p) outputStore=.ok (outputResult p thread s access) := by
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.bits 32 value) := by
    simp [outputStore,MachineState.operand,hv]
  have hspace:=(actual_global4_shape p thread raw _ rfl access ha).1
  have typed : MachineState.requireType outputStore.type (.bits 32 value)=.ok (.bits 32 value) := rfl
  have encoded : encodeMemoryValue outputStore.type (.bits 32 value)=some (encodeInteger .w32 value) := rfl
  have size : (encodeInteger .w32 value).size=4 := rfl
  simp only [MachineState.evalStore,hp,bind,Except.bind,hop,typed,encoded,Except.pure]
  simp [size,outputStore,ha,hspace,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,outputResult,
    pure,bind,Except.bind,Except.pure,Except.mapError]

#print axioms actual_input_load
#print axioms actual_second_load
#print axioms actual_output_store
end MoERouting
