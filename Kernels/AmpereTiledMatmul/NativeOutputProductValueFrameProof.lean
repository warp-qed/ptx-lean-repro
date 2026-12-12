import Kernels.AmpereTiledMatmul.NativeOutputHistoryFrameProof
import Kernels.AmpereTiledMatmul.OutputProductValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The four actual output instructions encode the specified matrix product
in the enlarged completed execution. Original data evidence is reused only
after deriving complete state equality; no old consistency is assumed. -/
theorem actual_output_products (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ i : Fin 4,OutputStoreData p thread (outputProducts p initial a b pre thread active) i
      (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val))
      (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1)) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,regs,history⟩:=
    actual_active_output_entry_with_history p profile larger extension initial a b pre e complete w constraints thread active
  have values:=accumulation_history_full_product p profile initial a b pre larger extension e complete w constraints
    thread active last history
  have exactProduct : last=outputProducts p initial a b pre thread active:=funext values
  have oldOutput := (completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*(p.k.toNat/16))).trans runOutput
  let entry:=outputAddressPrefix p thread p.n p.c output 14
  have runEntry:=AmpereTiledMatmul.actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs oldOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at runEntry
  have frame:=output_address_frame p thread p.n p.c output 14 (by decide)
  have entryPC : entry.pc=104:=by rw [frame.1,pc]
  have entryStatus : entry.status=.running:=frame.2.1.trans status
  have pointers:=output_address_results p thread p.n p.c output
  have accumulators (i : Fin 4) : entry.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p thread p.n p.c output i).trans (regs.accumulators i)
  have oldComplete := original_complete p profile initial a b pre larger extension e complete w constraints thread
  obtain ⟨_,_,_,_,_,stores⟩:=actual_output_store_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (91+15*(p.k.toNat/16)) oldComplete entry last runEntry entryPC entryStatus
    pointers.1 pointers.2 accumulators 4 (by decide)
  intro i
  have actual := stores i i.isLt
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)+i.val),
    completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)+i.val+1),exactProduct] at actual
  exact actual

#print axioms actual_output_products
end AmpereTiledMatmul.NativeFrame
