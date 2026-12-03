import Kernels.AmpereTiledMatmul.BootstrapOutputAddress
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def outputStore (i : Fin 4) : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register (49+i.val),
    ⟨.register (if i.val<2 then 37 else 38),BitVec.ofNat 32 (4*(i.val%2))⟩⟩
def outputStorePointer (cta : Fin 2) (lane : Fin 32) (i : Fin 4) : BitVec 64 :=
  (if i.val<2 then outputFirstAddress params (thread cta lane) params.n (inputs cta).c
   else outputSecondAddress params (thread cta lane) params.n (inputs cta).c)+
    BitVec.ofNat 64 (4*(i.val%2))
noncomputable def outputPayload : EncodedScalar :=
  ⟨4,by decide,realBytes .f32 0⟩
noncomputable def outputStoreAccess (cta : Fin 2) (lane : Fin 32) (i : Fin 4) :
    MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,outputStorePointer cta lane i,4,by decide,by
    fin_cases cta <;> fin_cases lane <;> fin_cases i <;> decide⟩,outputPayload.bytes⟩

theorem output_store_source_fetch (i : Fin 4) :
    program[104+i.val]?=some ⟨none,.store (outputStore i)⟩ := by fin_cases i <;> rfl

theorem valid_output_store_access (cta : Fin 2) (lane : Fin 32) (i : Fin 4) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread cta lane))
      .global (outputStorePointer cta lane i) outputPayload 4=.ok (outputStoreAccess cta lane i) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread cta lane)) .global (outputStorePointer cta lane i)
    outputPayload 4 ⟨.global 0,outputStorePointer cta lane i⟩
  · fin_cases cta <;> fin_cases lane <;> fin_cases i <;> decide
  · decide
  · fin_cases cta <;> fin_cases lane <;> fin_cases i <;> decide
  · fin_cases cta <;> fin_cases lane <;> fin_cases i <;> decide
  · intro byte
    fin_cases cta <;> fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide
  · intro byte
    fin_cases cta <;> fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide

theorem before_stores_addresses (cta : Fin 2) (lane : Fin 32) :
    (beforeStores cta lane).registers 37=
      some (.bits 64 (outputFirstAddress params (thread cta lane) params.n (inputs cta).c)) ∧
    (beforeStores cta lane).registers 38=
      some (.bits 64 (outputSecondAddress params (thread cta lane) params.n (inputs cta).c)) := by
  fin_cases cta
  · exact output_address_results params (thread 0 lane) params.n (inputs 0).c (guarded 0 lane)
  · exact output_address_results params (thread 1 lane) params.n (inputs 1).c (outputEntry lane)

theorem output_address_preserves_accumulators (p : Params) (t : ThreadCoord (geometry p))
    (n : Word) (c : BitVec 64) (s : MachineState) (i : Fin 4) :
    (outputAddressPrefix p t n c s 14).registers (49+i.val)=s.registers (49+i.val) := by
  fin_cases i <;>
    simp [outputAddressPrefix,outputAddressDst,MachineState.write,MachineState.advance,PTX.put]

theorem before_stores_values (cta : Fin 2) (lane : Fin 32) (i : Fin 4) :
    (beforeStores cta lane).registers (49+i.val)=some (.real .f32 0) := by
  fin_cases cta
  · exact (output_address_preserves_accumulators params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) i).trans ((guarded_registers 0 lane).accumulators i)
  · have regs:=LoopRegisters.after_guard params (thread 1 lane) (inputs 1)
      (activeSourceA lane+32) (activeSourceB lane+32) 16 (fun _=>0) (cycleEnd lane)
      (cycle_end_registers lane)
    exact (output_address_preserves_accumulators params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) i).trans (regs.accumulators i)

theorem before_stores_control (cta : Fin 2) (lane : Fin 32) :
    (beforeStores cta lane).pc=104 ∧ (beforeStores cta lane).status=.running ∧
    (beforeStores cta lane).query=(if cta.val=0 then 6 else 32) ∧
    (beforeStores cta lane).instruction=(if cta.val=0 then 92 else 107) := by
  fin_cases cta
  · have f:=output_address_frame params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) 14 (by decide)
    have h:=guarded_control 0 lane
    exact ⟨f.1.trans (congrArg (fun n : Nat=>n+14) h.1),f.2.1.trans h.2.1,
      f.2.2.1.trans h.2.2.1,f.2.2.2.1.trans (congrArg (fun n : Nat=>n+14) h.2.2.2)⟩
  · have f:=output_address_frame params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) 14 (by decide)
    have h:=output_entry_control lane
    exact ⟨f.1.trans (congrArg (fun n : Nat=>n+14) h.1),f.2.1.trans h.2.1,
      f.2.2.1.trans h.2.2.1,f.2.2.2.1.trans (congrArg (fun n : Nat=>n+14) h.2.2.2)⟩

#print axioms output_store_source_fetch
#print axioms valid_output_store_access
#print axioms before_stores_addresses
#print axioms output_address_preserves_accumulators
#print axioms before_stores_values
#print axioms before_stores_control
end AmpereTiledMatmul.ParameterDependencyForward
