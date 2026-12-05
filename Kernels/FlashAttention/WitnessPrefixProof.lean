
import Kernels.FlashAttention.WitnessOracleProof
namespace FlashAttention.Witness
open PTX.Model

theorem run_coordinates {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (runStart : runState (initial:=initial) p profile thread O 8=s) (pc : s.pc=8) (running : s.status=.running) :
    ∀ count,count≤8 → runState (initial:=initial) p profile thread O (8+count)=coordinatePrefix p thread s count := by
  intro count bound
  induction count with
  | zero=>exact runStart
  | succ count ih=>
    let i : Fin 8:=⟨count,by omega⟩
    have frame:=coordinate_prefix_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (8+count)
      (coordinatePrefix p thread s count) (coordinatePrefix p thread s (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega)) (frame.2.1.trans running)
      (by rw [frame.1,pc];exact coordinate_source_fetch i) (actual_coordinate_step (initial:=initial) p profile thread O s i)

theorem initialized_loop_registers (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (parameters : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterExpectedValue p alpha slot))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) (hkey : keyZero p.n=false) :
    Outer.LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ 0 (initialPrefix p thread s 13) := by
  have indices:=initial_loop_registers p thread s hrow hcol hkey
  constructor
  · exact (initial_keeps_parameter_registers p thread s 5 hrow hcol hkey).trans (parameters 5)
  · exact (initial_keeps_parameter_registers p thread s 6 hrow hcol hkey).trans (parameters 6)
  · exact indices.1
  · simpa only [Outer.q_row_pointer_closed p thread pre.rowNoWrap] using indices.2.1
  · simpa [elementAddress,Params.pointer] using indices.2.2.1
  · simpa only [elementAddress,Params.pointer,Nat.zero_mul,Nat.zero_add,
      column_bytes_closed p thread pre.colNoWrap] using indices.2.2.2.1
  · simpa only [Outer.dimension_stride_closed] using indices.2.2.2.2.1
  · exact indices.2.2.2.2.2.1.trans (congrArg (fun pointer=>some (Scalar.bits 64 pointer))
      (expected_output_closed p thread pre.rowNoWrap pre.colNoWrap))
  · exact (initial_keeps_parameter_registers p thread s 7 hrow hcol hkey).trans (parameters 7)

theorem witness_initial_entry (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∃ entry : MachineState,
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 35=entry ∧
      entry.pc=35 ∧ entry.status=.running ∧ entry.query=0 ∧
      Outer.LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ 0 entry := by
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have parameters (slot : ParameterSlot) :
      start.registers (slotDst slot)=some (parameterExpectedValue p alpha slot) :=
    parameter_prefix_register p thread answers slot
  have hrow:=row_active_of_lt p thread pre.rowNoWrap hr
  have hcol:=col_active_of_lt p thread pre.colNoWrap hc
  have hkey:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1
    (parameters 4) coordinatesRun
  have colRun:=col_guard_of_row_prefix (initial:=initial) p profile thread O start p.m p.d parameterFrame.1 parameterFrame.2.1
    (parameters 6) hrow rowRun
  have keyRun:=key_guard_of_col_prefix (initial:=initial) p profile thread O start p.m p.d p.n parameterFrame.1 parameterFrame.2.1
    (parameters 5) hrow hcol colRun
  have initRun:=initial_prefix_of_dispatch (initial:=initial) p profile thread O start alpha parameterFrame.1 parameterFrame.2.1
    parameters hrow hcol hkey keyRun 13 (by omega)
  let entry:=initialPrefix p thread start 13
  have initFrame:=initial_prefix_frame p thread start 13 (by omega)
  have coordinates:=coordinate_prefix_frame p thread start 8 (by omega)
  refine ⟨entry,initRun,?_,?_,?_,initialized_loop_registers p initial q k v alpha pre thread start parameters hr hc hrow hcol hkey⟩
  · change (initialPrefix p thread start 13).pc=35
    rw [initFrame.1]
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.1,parameterFrame.1]
  · change (initialPrefix p thread start 13).status=.running
    rw [initFrame.2.1]
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans parameterFrame.2.1
  · change (initialPrefix p thread start 13).query=0
    rw [initFrame.2.2.1]
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.2.1.trans parameterFrame.2.2.1

#print axioms run_coordinates
#print axioms initialized_loop_registers
#print axioms witness_initial_entry
end FlashAttention.Witness
