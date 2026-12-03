import Kernels.AmpereTiledMatmul.BootstrapStoreAccess
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def storeResult (s : MachineState) (cta : Fin 2) (lane : Fin 32)
    (access : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory (geometry params) (thread cta lane)
    ⟨.gpuThread ((geometry params).threadId (thread cta lane)),.store,⟨.weak,none,.generic⟩,
      none,some access⟩).advance

theorem actual_store_eval (s : MachineState) (cta : Fin 2) (lane : Fin 32) (i : Fin 4)
    (hp : s.memoryPointer (geometry params) (thread cta lane) (outputStore i).address=
      .ok (outputStorePointer cta lane i))
    (hv : s.registers (49+i.val)=some (.real .f32 0)) :
    s.evalStore (geometry params) (thread cta lane) (memory params) (outputStore i)=
      .ok (storeResult s cta lane (outputStoreAccess cta lane i)) := by
  have hop : s.operand (geometry params) (thread cta lane) (outputStore i).value=
      .ok (.real .f32 0) := by simp [outputStore,MachineState.operand,hv]
  have ha:=valid_output_store_access cta lane i
  change MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread cta lane))
    .global (outputStorePointer cta lane i) ⟨4,by decide,realBytes .f32 0⟩ 4=
      .ok (outputStoreAccess cta lane i) at ha
  have hspace : (outputStoreAccess cta lane i).footprint.space=.global 0 := rfl
  simp only [MachineState.evalStore]
  rw [hp]
  simp only [bind,Except.bind]
  rw [hop]
  simp [outputStore,MachineState.requireType,ScalarType.accepts,encodeMemoryValue,
    FloatFormat.bytes,ha,hspace,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,storeResult,
    pure,bind,Except.bind,Except.pure,Except.mapError]

noncomputable def storePrefix (cta : Fin 2) (lane : Fin 32) : Nat → MachineState
  | 0=>beforeStores cta lane
  | count+1=>
    let previous:=storePrefix cta lane count
    if h : count<4 then storeResult previous cta lane (outputStoreAccess cta lane ⟨count,h⟩)
    else previous

theorem store_result_frame (s : MachineState) (cta : Fin 2) (lane : Fin 32)
    (access : MemoryAccess SymbolicByte) :
    (storeResult s cta lane access).pc=s.pc+1 ∧
    (storeResult s cta lane access).status=s.status ∧
    (storeResult s cta lane access).query=s.query ∧
    (storeResult s cta lane access).instruction=s.instruction+1 ∧
    (storeResult s cta lane access).registers=s.registers :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem store_prefix_frame (cta : Fin 2) (lane : Fin 32) (count : Nat) (bound : count≤4) :
    (storePrefix cta lane count).pc=(beforeStores cta lane).pc+count ∧
    (storePrefix cta lane count).status=(beforeStores cta lane).status ∧
    (storePrefix cta lane count).query=(beforeStores cta lane).query ∧
    (storePrefix cta lane count).instruction=(beforeStores cta lane).instruction+count ∧
    (storePrefix cta lane count).registers=(beforeStores cta lane).registers := by
  induction count with
  | zero=>simp [storePrefix]
  | succ count ih=>
    have active : count<4 := by omega
    obtain ⟨pc,status,query,clock,registers⟩:=ih (by omega)
    have f:=store_result_frame (storePrefix cta lane count) cta lane
      (outputStoreAccess cta lane ⟨count,active⟩)
    simp only [storePrefix,active,reduceDIte]
    exact ⟨f.1.trans (congrArg (fun n : Nat=>n+1) pc),f.2.1.trans status,
      f.2.2.1.trans query,
      by rw [f.2.2.2.1,clock];omega,
      f.2.2.2.2.trans registers⟩

theorem store_prefix_pointer (cta : Fin 2) (lane : Fin 32) (count : Nat) (bound : count≤4)
    (i : Fin 4) :
    (storePrefix cta lane count).memoryPointer (geometry params) (thread cta lane)
      (outputStore i).address=.ok (outputStorePointer cta lane i) := by
  have frame:=(store_prefix_frame cta lane count bound).2.2.2.2
  have pointers:=before_stores_addresses cta lane
  fin_cases i <;>
    simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      outputStore,outputStorePointer,frame,pointers.1,pointers.2,pure,Except.pure,bind,Except.bind]

theorem actual_store_prefix (profile : MachineProfile) (cta : Fin 2) (lane : Fin 32)
    (O : Oracle) (index : Nat)
    (hstart : runState params profile (thread cta lane) O index=beforeStores cta lane) :
    ∀ count,count≤4 → runState params profile (thread cta lane) O (index+count)=
      storePrefix cta lane count := by
  intro count bound
  induction count with
  | zero=>exact hstart
  | succ count ih=>
    let i : Fin 4:=⟨count,by omega⟩
    have f:=store_prefix_frame cta lane count (by omega)
    have control:=before_stores_control cta lane
    have value : (storePrefix cta lane count).registers (49+i.val)=some (.real .f32 0) := by
      rw [f.2.2.2.2]
      exact before_stores_values cta lane i
    have step:=actual_store_eval (storePrefix cta lane count) cta lane i
      (store_prefix_pointer cta lane count (by omega) i) value
    exact MachineState.run_step_of_eval program (geometry params) (thread cta lane) profile
      (memory params) O (index+count) _ _ (.store (outputStore i))
      (ih (by omega)) (f.2.1.trans control.2.1)
      (by rw [f.1,control.1];exact output_store_source_fetch i)
      (by simpa only [MachineState.evalOpcode,storePrefix,show count<4 by omega,reduceDIte,i] using step)

#print axioms actual_store_eval
#print axioms store_result_frame
#print axioms store_prefix_frame
#print axioms store_prefix_pointer
#print axioms actual_store_prefix
end AmpereTiledMatmul.ParameterDependencyForward
