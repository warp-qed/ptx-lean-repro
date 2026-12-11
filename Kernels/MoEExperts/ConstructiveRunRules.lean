import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Kernels.MoEExperts.ConstructiveIterationProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem run_parameters_of_answers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : ∀ slot,ParameterArgument slot)
    (ho : ∀ slot,(answers slot).value=(parameterArguments p slot).value) (count : Nat) (hc : count≤9) :
    runState p profile thread O count=parameterPrefix p thread answers count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<9:=by omega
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

theorem actual_global4_shape (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (encoded : EncodedScalar) (size : encoded.size=4)
    (access : MemoryAccess SymbolicByte)
    (h : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      encoded 4=.ok access) :
    access.footprint.space=.global p.launch.device ∧ access.footprint.size=4 ∧
      access.footprint.base.toNat%4=0 := by
  obtain ⟨address,hr,hs,hbase,hsize,_,_,_,halign,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread) .global raw
      encoded 4 access h
  have spaceEq:=congrArg (Option.map ByteAddress.space) hr
  change some (MemorySpace.global p.launch.device)=some address.space at spaceEq
  exact ⟨hs.trans (Option.some.inj spaceEq).symm,hsize.trans size,by simpa [hbase] using halign⟩


theorem global_access_writable (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (valid : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    ordinaryStoreWritable access.footprint.space=true := by
  rw [(actual_global4_shape p thread raw _ rfl access valid).1]
  rfl
#print axioms actual_global4_shape
#print axioms global_access_writable


theorem actual_route_load (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (s : MachineState) (raw : BitVec 64) (value : BitVec 32) (access : MemoryAccess SymbolicByte)
    (pointer : s.memoryPointer (geometry p) thread routeLoad.address=.ok raw)
    (answer : O s.query=.scalar (.bits 32 value))
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
      (encodeInteger .w32 value) 4=.ok access) :
    s.evalLoad (geometry p) thread (memory p) O routeLoad=.ok (routeResult p thread s value access):=by
  have ordinary : (memory p).addressing.entryParameterAddress ((geometry p).threadId thread) .global raw=.ok none:=rfl
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory p) routeLoad raw
    (by decide) pointer (by rfl)
  have encoded : encodeMemoryValue routeLoad.type (.bits 32 value)=
      some (encodeInteger .w32 value):=rfl
  have size : (encodeInteger .w32 value).size=4:=rfl
  have source : MachineState.readLoadValue (memory p) ((geometry p).threadId thread)
      O s.query routeLoad.space raw routeLoad.type=.ok (.bits 32 value) := by
    simp [ordinary,MachineState.readLoadValue,routeLoad,MachineState.readOracle,
      MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,IntegerWidth.bits,answer,
      pure,bind,Except.bind,Except.pure,Except.mapError]
  simp only [MachineState.evalLoad]
  rw [pointer]
  simp only [bind,Except.bind]
  rw [source]
  rw [cursor]
  simp only [bind,Except.bind,encoded,Except.pure]
  simp [routeLoad,size,actual,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,routeResult,
    pure,bind,Except.bind,Except.pure,Except.mapError]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem run_output_and_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (current : Nat) (s : MachineState)
    (r c h : BitVec 32) (base : BitVec 64) (acc : ℝ) (write : MemoryAccess SymbolicByte)
    (reached : runState p profile thread O current=s) (pc : s.pc=47) (running : s.status=.running)
    (hr : s.registers 15=some (.bits 32 r)) (hc : s.registers 11=some (.bits 32 c))
    (hh : s.registers 7=some (.bits 32 h)) (hp : s.registers 46=some (.bits 64 base))
    (ha : s.registers 100=some (.real .f32 acc))
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress r c h base) ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok write) :
    runState p profile thread O (current+7)=
      exitResult p thread (outputResult p thread (outputPrefix s r c h base 5) write):=by
  let target:=outputPrefix s r c h base 5
  have segmentRun:=run_output_of_prefix p profile thread O s current r c h base pc running hr hc hh hp reached 5 (by omega)
  have frame:=output_prefix_frame s r c h base 5 (by omega)
  have registers:=output_prefix_registers s r c h base
  have targetRunning : target.status=.running:=frame.2.1.trans running
  have targetPC : target.pc=52:=by change (outputPrefix s r c h base 5).pc=52;rw [frame.1,pc]
  have pointerReg : target.registers 57=some (.bits 64 (outputAddress r c h base)):=registers.1
  have valueReg : target.registers 100=some (.real .f32 acc):=registers.2.trans ha
  have pointer : target.memoryPointer (geometry p) thread ⟨.register 57,0⟩=.ok (outputAddress r c h base):=by
    simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,pointerReg,bind,Except.bind,pure,Except.pure]
  have valueHere : target.operand (geometry p) thread (.register 100)=.ok (.real .f32 acc):=by
    simp [MachineState.operand,valueReg]
  have evaluated:=RealMemory.actual_store (geometry p) thread (memory p) target (.register 100)
    ⟨.register 57,0⟩ (outputAddress r c h base) acc write pointer valueHere actual
    (global_access_writable p thread _ acc write actual)
    (by
      rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl]
      have writable:=global_access_writable p thread _ acc write actual
      cases kind : write.footprint.space <;> first | rfl | simp [ordinaryStoreWritable,kind] at writable)
  have stored:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+5)
    target (outputResult p thread target write) (.store outputStore)
    segmentRun targetRunning (by rw [targetPC];exact output_store_source_fetch) evaluated
  have storedPC : (outputResult p thread target write).pc=53:=by change target.pc+1=53;omega
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (current+6)
    (outputResult p thread target write) (exitResult p thread (outputResult p thread target write))
    (.scalar .exit) stored targetRunning (by rw [storedPC];exact output_exit_source_fetch) rfl

#print axioms actual_route_load
#print axioms run_output_and_exit
end MoEExperts
