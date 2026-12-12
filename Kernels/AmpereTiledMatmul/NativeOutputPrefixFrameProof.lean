import Kernels.AmpereTiledMatmul.NativeOutputProductValueFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_output_store_prefix_clock (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (count : Nat) (bound : count≤4) :
    (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).status=.running ∧
    (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).instruction=
      92+15*(p.k.toNat/16)+count := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,regs⟩:=
    actual_active_output_entry p profile larger extension initial a b pre e complete thread active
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
  obtain ⟨_,running,_,_,_,_⟩:=actual_output_store_prefix p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (91+15*(p.k.toNat/16)) oldComplete entry last runEntry entryPC entryStatus
    pointers.1 pointers.2 accumulators count bound
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) program_admitted (91+15*(p.k.toNat/16)+count) running
  change (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)).instruction=
    91+15*(p.k.toNat/16)+count+1 at clock
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)+count)] at running clock
  exact ⟨running,by convert clock using 1 <;> omega⟩

#print axioms actual_output_store_prefix_clock
end AmpereTiledMatmul.NativeFrame
