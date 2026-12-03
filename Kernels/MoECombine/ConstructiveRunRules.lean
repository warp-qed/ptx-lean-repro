import Kernels.MoECombine.ConstructiveBodyProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem run_parameters_of_answers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : ∀ slot,ParameterAnswer slot)
    (ho : ∀ slot,O slot.val=.scalar (answers slot).value) (count : Nat) (hc : count≤5) :
    runState p profile thread O count=parameterPrefix p thread answers count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<5:=by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    let s:=parameterPrefix p thread answers count
    obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread answers count (by omega)
    have hstep:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O count
      s (parameterResult p thread s slot (answers slot).value (answers slot).encoded (answers slot).size)
      (.load (parameterLoad slot)) (ih (by omega)) hs
      (by change program[(parameterPrefix p thread answers count).pc]?=_;rw [hpc];exact source_parameter_fetch slot)
      (actual_parameter_load p thread s slot (answers slot).value (answers slot).encoded
        (answers slot).size (answers slot).typed (answers slot).encoding O
        (by change O (parameterPrefix p thread answers count).query=_;rw [hq];exact ho slot))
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

end MoECombine
