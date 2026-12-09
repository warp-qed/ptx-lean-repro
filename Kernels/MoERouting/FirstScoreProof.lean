import Common.Proof.Execution.Memory.OrdinaryLoadCursorRules
import Common.Proof.Execution.Memory.LoadSourceRules
import Kernels.MoERouting.DispatchProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def afterOffset (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  (afterGuard p thread s n).advance.write 10
    (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4)))
def afterInputPointer (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (xptr : BitVec 64) : MachineState :=
  (afterOffset p thread s n).advance.write 11
    (.bits 64 (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)))
def inputLoad : ScalarLoad :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,12,⟨.register 11,0⟩⟩
def inputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (x : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write 12 (.real .f32 x)

theorem actual_wide_offset (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hinactive : inactive p thread n=false) :
    (afterGuard p thread s n).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.product .wide false .w32 10 (.register 5) (.immediate (.bits 32 4))))=
      .ok (afterOffset p thread s n) := by
  simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
    MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,
    MachineState.productBits,MachineState.productWidth,integerWideProduct,indexWord,
    pure,bind,Except.bind,Except.pure]
  simp [BitVec.cast,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]

theorem actual_input_pointer (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (xptr : BitVec 64) (hx : s.registers 7=some (.bits 64 xptr)) :
    (afterOffset p thread s n).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.integerBinary .add false .w64 11 (.register 7) (.register 10)))=
      .ok (afterInputPointer p thread s n xptr) := by
  cases h : inactive p thread n <;>
    simp [afterInputPointer,afterOffset,afterGuard,h,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,MachineState.operand,MachineState.bits,
      MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,hx,
      MachineState.chooseInteger,integerBinary,
      pure,bind,Except.bind,Except.pure] <;> rfl

theorem active_run_input_pointer (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (n : BitVec 32) (xptr : BitVec 64)
    (hpc : s.pc=4) (hs : s.status=.running) (hx : s.registers 7=some (.bits 64 xptr))
    (hinactive : inactive p thread n=false)
    (h11 : runState p profile thread O 10=afterGuard p thread s n) :
    runState p profile thread O 12=afterInputPointer p thread s n xptr := by
  have h12 := MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 10
    (afterGuard p thread s n) (afterOffset p thread s n)
    (.scalar (.product .wide false .w32 10 (.register 5) (.immediate (.bits 32 4)))) h11
    (by simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs])
    (by simp [afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc,program])
    (actual_wide_offset p profile thread O s n hinactive)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 11
    (afterOffset p thread s n) (afterInputPointer p thread s n xptr)
    (.scalar (.integerBinary .add false .w64 11 (.register 7) (.register 10))) h12
    (by simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hs])
    (by simp [afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc,program])
    (actual_input_pointer p profile thread O s n xptr hx)

theorem successful_input_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory p) O inputLoad=.ok next) :
    ∃ (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer (geometry p) thread inputLoad.address=.ok raw ∧
      O s.query=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global raw
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      next=inputResult p thread s x access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O inputLoad h
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    (memory p) ((geometry p).threadId thread) O s.query inputLoad.space raw inputLoad.type value (by decide) (by first | rfl | cases input <;> rfl) ho
  obtain ⟨x,rfl⟩ := real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have cursor:=MachineState.loadNextQuery_of_ordinary s (geometry p) thread (memory p)
    inputLoad raw (by decide) hr (by rfl)
  rw [cursor] at hn
  exact ⟨raw,x,access,hr,oracleRead,haccess,hn⟩

theorem complete_active_input (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (n : BitVec 32) (xptr : BitVec 64)
    (hexit : (runState p profile thread O steps).status=.exited)
    (hx : (runState p profile thread O 4).registers 7=some (.bits 64 xptr))
    (hinactive : inactive p thread n=false)
    (h11 : runState p profile thread O 10=afterGuard p thread (runState p profile thread O 4) n) :
    ∃ (x : ℝ) (access : MemoryAccess SymbolicByte),
      O 0=.scalar (.real .f32 x) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access ∧
      runState p profile thread O 13=
        inputResult p thread (afterInputPointer p thread (runState p profile thread O 4) n xptr) x access := by
  obtain ⟨hpc,hs,hq,hi,_⟩ := complete_parameter_prefix p profile thread O steps hexit 4 (by omega)
  have h13 := active_run_input_pointer p profile thread O _ n xptr hpc hs hx hinactive h11
  have h13s : (runState p profile thread O 12).status=.running := by
    rw [h13]
    simp [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
      afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hs]
  have h13pc : (runState p profile thread O 12).pc=12 := by
    rw [h13]
    simp [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
      afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc]
  have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps 12 hexit h13s
  obtain ⟨next,heval,h14⟩ := MachineState.run_unconditional_load_success_of_exit program
    (geometry p) thread profile (memory p) O steps 12 inputLoad hexit hbefore h13s
    (by rw [h13pc];rfl)
  change (runState p profile thread O 12).evalLoad (geometry p) thread (memory p) O inputLoad=.ok next at heval
  change runState p profile thread O 13=next at h14
  rw [h13] at heval
  obtain ⟨raw,x,access,hr,ho,haccess,hn⟩ := successful_input_load p thread _ next O heval
  have hraw : raw=xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4) := by
    have hptr : (afterInputPointer p thread (runState p profile thread O 4) n xptr).memoryPointer
      (geometry p) thread inputLoad.address=
        .ok (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) := by
      change Except.ok ((xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_
      simp
    exact Except.ok.inj (hr.symm.trans hptr)
  subst raw
  refine ⟨x,access,?_,haccess,h14.trans hn⟩
  simpa [afterInputPointer,afterOffset,afterGuard,hinactive,afterCompare,afterIndex,afterLocal,
    afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hq] using ho

#print axioms actual_wide_offset
#print axioms actual_input_pointer
#print axioms active_run_input_pointer
#print axioms successful_input_load
#print axioms complete_active_input
end MoERouting
