import Kernels.FlashAttention.DispatchProof
namespace FlashAttention
open PTX.Model

private theorem write_regs (state : MachineState) (dst : Register) (value : Scalar) :
    (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl

def rowElements (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (rowWord p thread) p.d

def colBytes (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (colWord p thread) (4 : BitVec 32)

def initialDst (i : Fin 13) : Register :=
  match i.val with
  | 0 | 1 | 2=>15 | 3=>16 | 4=>22 | 5=>17 | 6 | 7=>18
  | 8 | 9 | 10 | 11=>21 | _=>9

def initialValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 13) : Scalar :=
  match i.val with
  | 0=>.bits 64 (rowElements p thread)
  | 1=>.bits 64 (rowElements p thread*4)
  | 2=>.bits 64 (p.q+rowElements p thread*4)
  | 3=>.bits 64 p.k
  | 4=>.bits 64 (colBytes p thread)
  | 5=>.bits 64 (p.v+colBytes p thread)
  | 6=>.bits 64 (p.d.setWidth 64)
  | 7=>.bits 64 (p.d.setWidth 64*4)
  | 8=>.bits 64 (rowElements p thread)
  | 9=>.bits 64 (rowElements p thread*4)
  | 10=>.bits 64 (rowElements p thread*4+colBytes p thread)
  | 11=>.bits 64 (p.o+(rowElements p thread*4+colBytes p thread))
  | _=>.bits 32 0

def initialOpcode (i : Fin 13) : ScalarOpcode :=
  match i.val with
  | 0=>.product .wide false .w32 15 (.register 8) (.register 3)
  | 1=>.product .low false .w64 15 (.register 15) (.immediate (.bits 64 4))
  | 2=>.integerBinary .add false .w64 15 (.register 11) (.register 15)
  | 3=>.move (.unsigned .w64) 16 (.register 12)
  | 4=>.product .wide false .w32 22 (.register 7) (.immediate (.bits 32 4))
  | 5=>.integerBinary .add false .w64 17 (.register 13) (.register 22)
  | 6=>.integerConvert ⟨false,.w32,false,.w64⟩ 18 (.register 3)
  | 7=>.product .low false .w64 18 (.register 18) (.immediate (.bits 64 4))
  | 8=>.product .wide false .w32 21 (.register 8) (.register 3)
  | 9=>.product .low false .w64 21 (.register 21) (.immediate (.bits 64 4))
  | 10=>.integerBinary .add false .w64 21 (.register 21) (.register 22)
  | 11=>.integerBinary .add false .w64 21 (.register 14) (.register 21)
  | _=>.move (.unsigned .w32) 9 (.immediate (.bits 32 0))

def initialPrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Nat → MachineState
  | 0=>afterKeyGuard p thread s p.m p.d p.n
  | count+1=>
    let previous:=initialPrefix p thread s count
    if h : count<13 then previous.advance.write (initialDst ⟨count,h⟩) (initialValue p thread ⟨count,h⟩)
    else previous

theorem initial_source_fetch (i : Fin 13) :
    program[22+i.val]?=some ⟨none,.scalar (initialOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_initial_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (alpha : ℝ)
    (hparams : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterExpectedValue p alpha slot))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false)
    (hkey : keyZero p.n=false) (i : Fin 13) :
    (initialPrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
      (.scalar (initialOpcode i))=.ok (initialPrefix p thread s (i.val+1)) := by
  have hq : s.registers 11=some (.bits 64 p.q):=hparams 0
  have hk : s.registers 12=some (.bits 64 p.k):=hparams 1
  have hv : s.registers 13=some (.bits 64 p.v):=hparams 2
  have ho : s.registers 14=some (.bits 64 p.o):=hparams 3
  have hd : s.registers 3=some (.bits 32 p.d):=hparams 6
  have hc:=(coordinates_actual_indices p thread s).1
  have hr:=(coordinates_actual_indices p thread s).2
  have keepq : (coordinatePrefix p thread s 8).registers 11=some (.bits 64 p.q) :=(coordinates_keep_parameter_registers p thread s 0).trans hq
  have keepk : (coordinatePrefix p thread s 8).registers 12=some (.bits 64 p.k) :=(coordinates_keep_parameter_registers p thread s 1).trans hk
  have keepv : (coordinatePrefix p thread s 8).registers 13=some (.bits 64 p.v) :=(coordinates_keep_parameter_registers p thread s 2).trans hv
  have keepo : (coordinatePrefix p thread s 8).registers 14=some (.bits 64 p.o) :=(coordinates_keep_parameter_registers p thread s 3).trans ho
  have keepd : (coordinatePrefix p thread s 8).registers 3=some (.bits 32 p.d) :=(coordinates_keep_parameter_registers p thread s 6).trans hd
  fin_cases i <;>
    simp [initialPrefix,initialOpcode,initialValue,initialDst,rowElements,colBytes,
      afterKeyGuard,afterKeyCompare,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,
      hrow,hcol,hkey,MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.requireType,ScalarType.accepts,
      write_regs,MachineState.advance,PTX.put,MachineState.productBits,MachineState.productWidth,
      MachineState.writeIntegerResult,
      hc,hr,keepq,keepk,keepv,keepo,keepd,hq,hk,hv,ho,hd,IntegerWidth.bits,
      IntegerConversion.apply,integerBinary,MachineState.chooseInteger,pure,Except.pure,bind,Except.bind]
  all_goals rfl
#print axioms initial_source_fetch
#print axioms actual_initial_step

theorem initial_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (count : Nat) (hc : count≤13) :
    (initialPrefix p thread s count).pc=(afterKeyGuard p thread s p.m p.d p.n).pc+count ∧
    (initialPrefix p thread s count).status=(afterKeyGuard p thread s p.m p.d p.n).status ∧
    (initialPrefix p thread s count).query=(afterKeyGuard p thread s p.m p.d p.n).query ∧
    (initialPrefix p thread s count).instruction=(afterKeyGuard p thread s p.m p.d p.n).instruction+count ∧
    (initialPrefix p thread s count).events=(afterKeyGuard p thread s p.m p.d p.n).events := by
  induction count with
  | zero=>simp [initialPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<13:=by omega
    simp only [initialPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem initial_prefix_of_dispatch {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (alpha : ℝ)
    (hpc : s.pc=8) (hs : s.status=.running)
    (hparams : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (parameterExpectedValue p alpha slot))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false)
    (hkey : keyZero p.n=false)
    (h22 : runState (initial:=initial) p profile thread O 22=afterKeyGuard p thread s p.m p.d p.n) :
    ∀ count,count≤13 → runState (initial:=initial) p profile thread O (22+count)=initialPrefix p thread s count := by
  have coordinates:=coordinate_prefix_frame p thread s 8 (by decide)
  have baseStatus : (afterKeyGuard p thread s p.m p.d p.n).status=.running := by
    simpa only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance] using coordinates.2.1.trans hs
  have basePC : (afterKeyGuard p thread s p.m p.d p.n).pc=22 := by
    simp only [afterKeyGuard,hkey,Bool.false_eq_true,reduceIte,afterKeyCompare,
      afterColGuard,hcol,afterColCompare,afterRowGuard,hrow,afterRowCompare,
      MachineState.write,MachineState.advance]
    rw [coordinates.1,hpc]
  intro count hc
  induction count with
  | zero=>exact h22
  | succ count ih=>
    let i : Fin 13:=⟨count,by omega⟩
    have frame:=initial_prefix_frame p thread s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (22+count)
      (initialPrefix p thread s count) (initialPrefix p thread s (count+1))
      (.scalar (initialOpcode i)) (ih (by omega)) (frame.2.1.trans baseStatus)
      (by rw [frame.1,basePC];exact initial_source_fetch i)
      (actual_initial_step (initial:=initial) p profile thread O s alpha hparams hrow hcol hkey i)

theorem consistent_initial_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false) :
    ∀ count,count≤13 → runState (initial:=initial) p profile thread (e.execution.oracle thread) (22+count)=
      initialPrefix p thread (runState (initial:=initial) p profile thread (e.execution.oracle thread) 8) count := by
  obtain ⟨hpc,hs,_⟩:=complete_parameter_prefix (initial:=initial) p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) 8 (by omega)
  exact initial_prefix_of_dispatch (initial:=initial) p profile thread (e.execution.oracle thread) _ alpha hpc hs
    (consistent_parameter_registers p profile initial q k v alpha pre e consistent complete thread)
    hrow hcol (active_keys_nonzero p initial q k v alpha pre thread hrow hcol)
    (consistent_key_guard p profile initial q k v alpha pre e consistent complete thread hrow hcol)

theorem initial_keeps_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot)
    (hrow : rowInactive p thread p.m=false) (hcol : colInactive p thread p.d=false)
    (hkey : keyZero p.n=false) :
    (initialPrefix p thread s 13).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;>
    simp [initialPrefix,initialDst,afterKeyGuard,afterKeyCompare,afterColGuard,afterColCompare,
      afterRowGuard,afterRowCompare,hrow,hcol,hkey,coordinatePrefix,coordinateDst,slotDst,
      write_regs,MachineState.advance,PTX.put]

theorem initial_loop_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (hrow : rowInactive p thread p.m=false)
    (hcol : colInactive p thread p.d=false) (hkey : keyZero p.n=false) :
    (initialPrefix p thread s 13).registers 9=some (.bits 32 0) ∧
    (initialPrefix p thread s 13).registers 15=some (.bits 64 (p.q+rowElements p thread*4)) ∧
    (initialPrefix p thread s 13).registers 16=some (.bits 64 p.k) ∧
    (initialPrefix p thread s 13).registers 17=some (.bits 64 (p.v+colBytes p thread)) ∧
    (initialPrefix p thread s 13).registers 18=some (.bits 64 (p.d.setWidth 64*4)) ∧
    (initialPrefix p thread s 13).registers 21=
      some (.bits 64 (p.o+(rowElements p thread*4+colBytes p thread))) ∧
    (initialPrefix p thread s 13).registers 7=some (.bits 32 (colWord p thread)) ∧
    (initialPrefix p thread s 13).registers 8=some (.bits 32 (rowWord p thread)) := by
  simp [initialPrefix,initialDst,initialValue,afterKeyGuard,afterKeyCompare,afterColGuard,
    afterColCompare,afterRowGuard,afterRowCompare,hrow,hcol,hkey,coordinatePrefix,coordinateDst,
    coordinateValue,write_regs,MachineState.advance,PTX.put]
#print axioms initial_prefix_frame
#print axioms initial_prefix_of_dispatch
#print axioms consistent_initial_prefix
#print axioms initial_keeps_parameter_registers
#print axioms initial_loop_registers
end FlashAttention
