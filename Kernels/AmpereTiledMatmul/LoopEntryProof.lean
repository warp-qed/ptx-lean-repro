import Kernels.AmpereTiledMatmul.ActualPrefixProof
namespace AmpereTiledMatmul
open PTX.Model

private theorem write_regs (state : MachineState) (dst : Register) (value : Scalar) :
    (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl
private theorem advance_regs (state : MachineState) :
    state.advance.registers=state.registers := rfl
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure InitialLoopRegisters (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (a b : BitVec 64) (state : MachineState) : Prop where
  aSource : state.registers 34=some (.bits 64 (aCopySource p thread n k a))
  bSource : state.registers 35=some (.bits 64 (bCopySource p thread n k b))
  aCopy : state.registers 13=some (.bits 32 (sharedACopy p thread))
  bCopy : state.registers 14=some (.bits 32 (sharedBCopy p thread))
  aRow : state.registers 15=some (.bits 32 (sharedARow p thread))
  bRow : state.registers 16=some (.bits 32 (sharedBRow p thread))
  inner : state.registers 3=some (.bits 32 k)
  counter : state.registers 20=some (.bits 32 0)
  accumulators : ∀ i : Fin 4,state.registers (49+i.val)=some (.real .f32 0)

theorem initialized_loop_registers (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState)
    (hk : s.registers 3=some (.bits 32 k)) (active : tileInactive p thread m n=false) :
    InitialLoopRegisters p thread n k a b (sharedInitPrefix p thread m n k a b s 29) := by
  have regs:=copy_pointer_registers p thread m n k a b s active
  have keepK:=(coordinates_keep_parameters p thread m n s 5).trans hk
  have copyK : (copyPointerPrefix p thread m n k a b s 20).registers 3=some (.bits 32 k) := by
    simpa [copyPointerPrefix,copyPointerDst,tileAddressPrefix,tileAddressDst,
      afterTileGuard,afterTileCompare,active,slotDst,write_regs,advance_regs,PTX.put] using keepK
  constructor
  all_goals first
    | solve
      | simp [sharedInitPrefix,sharedInitDst,sharedInitValue,write_regs,
          advance_regs,PTX.put,regs.1,regs.2.1,copyK]
    | solve
      | intro i;fin_cases i <;>
          simp [sharedInitPrefix,sharedInitDst,sharedInitValue,write_regs,
            advance_regs,PTX.put]

def firstLoopInactive (k : Word) : Bool := integerCompare .ge false (0 : Word) k
def afterFirstLoopCompare (s : MachineState) (k : Word) : MachineState :=
  s.advance.write 0 (.predicate (firstLoopInactive k))
def afterFirstLoopGuard (s : MachineState) (k : Word) : MachineState :=
  if firstLoopInactive k then {(afterFirstLoopCompare s k).advance with pc:=90}
  else (afterFirstLoopCompare s k).advance

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl

theorem actual_first_loop_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (n k : Word) (a b : BitVec 64)
    (s : MachineState) (regs : InitialLoopRegisters p thread n k a b s) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))=
      .ok (afterFirstLoopCompare s k) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,bits32_exact,
    IntegerWidth.bits,regs.inner,regs.counter,afterFirstLoopCompare,firstLoopInactive,
    combinePredicates,pure,Except.pure,bind,Except.bind]

theorem actual_first_loop_branch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (k : Word) (s : MachineState)
    (hs : s.status=.running) :
    (afterFirstLoopCompare s k).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=afterFirstLoopGuard s k := by
  cases h : firstLoopInactive k <;>
    simp [afterFirstLoopCompare,afterFirstLoopGuard,h,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,hs,pure,Except.pure]

theorem actual_first_loop_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (n k : Word) (a b : BitVec 64)
    (s : MachineState) (regs : InitialLoopRegisters p thread n k a b s)
    (hpc : s.pc=75) (hs : s.status=.running) (h75 : runState p profile thread O 75=s) :
    runState p profile thread O 77=afterFirstLoopGuard s k := by
  have h76:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 75
    s (afterFirstLoopCompare s k)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none))
    h75 hs (by rw [hpc];rfl) (actual_first_loop_compare p profile thread O n k a b s regs)
  change runState p profile thread O 76=_ at h76
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 76)=_
  rw [h76]
  have hstatus : (afterFirstLoopCompare s k).status=.running := hs
  have hcomparePC : (afterFirstLoopCompare s k).pc=76 := by
    change s.pc+1=76
    rw [hpc]
  simp only [MachineState.tick,hstatus,hcomparePC]
  change (afterFirstLoopCompare s k).step (geometry p) thread profile (memory p) O
    ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩=_
  exact actual_first_loop_branch p profile thread O k s hs

theorem first_loop_inactive_iff (k : Word) : firstLoopInactive k=true ↔ k=0 := by
  simp [firstLoopInactive,integerCompare,BitVec.ule]
  constructor
  · intro hz;exact BitVec.eq_of_toNat_eq hz
  · intro hz;rw [hz];rfl

#print axioms initialized_loop_registers
#print axioms actual_first_loop_guard
#print axioms first_loop_inactive_iff
end AmpereTiledMatmul
