import Kernels.AmpereTiledMatmul.CopyPointerProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem write_regs (state : MachineState) (dst : Register) (value : Scalar) :
    (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl

private theorem advance_regs (state : MachineState) :
    state.advance.registers=state.registers := rfl

def warpSharedBase (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  warpWord p thread*768
def sharedACopy (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  warpSharedBase p thread+integerShift true false (laneWord p thread) 4
def sharedBCopy (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  warpSharedBase p thread+(integerShift true false (laneWord p thread) 3+512)
def aRowPart (lane : Word) : Word :=
  integerShift true false (lane &&& 7) 5+integerShift true false (lane &&& 8) 5
def aLdmatrixOffset (lane : Word) : Word :=
  aRowPart lane+integerShift true false (integerShift false false lane 4) 4
def bLdmatrixOffset (lane : Word) : Word :=
  integerShift true false (lane &&& 7) 5+
    integerShift true false (integerShift false false lane 3) 4+512
def sharedARow (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  warpSharedBase p thread+aLdmatrixOffset (laneWord p thread)
def sharedBRow (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  warpSharedBase p thread+bLdmatrixOffset (laneWord p thread)

def sharedInitDst (i : Fin 29) : Register :=
  match i.val with
  | 0 | 2=>12 | 1=>19 | 3 | 4=>13 | 5 | 6 | 7=>14
  | 8 | 9 | 12 | 15 | 16=>15
  | 10 | 11 | 13 | 14 | 17 | 18 | 21 | 22 | 23=>16
  | 19 | 20=>17 | 24=>49 | 25=>50 | 26=>51 | 27=>52 | _=>20
def sharedInitOpcode (i : Fin 29) : ScalarOpcode :=
  match i.val with
  | 0=>.product .low false .w32 12 (.register 8) (.immediate (.bits 32 768))
  | 1=>.move (.unsigned .w32) 19 (.immediate (.bits 32 0))
  | 2=>.integerBinary .add false .w32 12 (.register 12) (.register 19)
  | 3=>.shift true false .w32 13 (.register 7) (.immediate (.bits 32 4))
  | 4=>.integerBinary .add false .w32 13 (.register 12) (.register 13)
  | 5=>.shift true false .w32 14 (.register 7) (.immediate (.bits 32 3))
  | 6=>.integerBinary .add false .w32 14 (.register 14) (.immediate (.bits 32 512))
  | 7=>.integerBinary .add false .w32 14 (.register 12) (.register 14)
  | 8=>.integerBinary .bitAnd false .w32 15 (.register 7) (.immediate (.bits 32 7))
  | 9=>.shift true false .w32 15 (.register 15) (.immediate (.bits 32 5))
  | 10=>.integerBinary .bitAnd false .w32 16 (.register 7) (.immediate (.bits 32 8))
  | 11=>.shift true false .w32 16 (.register 16) (.immediate (.bits 32 5))
  | 12=>.integerBinary .add false .w32 15 (.register 15) (.register 16)
  | 13=>.shift false false .w32 16 (.register 7) (.immediate (.bits 32 4))
  | 14=>.shift true false .w32 16 (.register 16) (.immediate (.bits 32 4))
  | 15=>.integerBinary .add false .w32 15 (.register 15) (.register 16)
  | 16=>.integerBinary .add false .w32 15 (.register 12) (.register 15)
  | 17=>.integerBinary .bitAnd false .w32 16 (.register 7) (.immediate (.bits 32 7))
  | 18=>.shift true false .w32 16 (.register 16) (.immediate (.bits 32 5))
  | 19=>.shift false false .w32 17 (.register 7) (.immediate (.bits 32 3))
  | 20=>.shift true false .w32 17 (.register 17) (.immediate (.bits 32 4))
  | 21=>.integerBinary .add false .w32 16 (.register 16) (.register 17)
  | 22=>.integerBinary .add false .w32 16 (.register 16) (.immediate (.bits 32 512))
  | 23=>.integerBinary .add false .w32 16 (.register 12) (.register 16)
  | 24=>.move (.float .f32) 49 (.immediate (.real .f32 0))
  | 25=>.move (.float .f32) 50 (.immediate (.real .f32 0))
  | 26=>.move (.float .f32) 51 (.immediate (.real .f32 0))
  | 27=>.move (.float .f32) 52 (.immediate (.real .f32 0))
  | _=>.move (.unsigned .w32) 20 (.immediate (.bits 32 0))

def sharedInitValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 29) : Scalar :=
  let lane:=laneWord p thread
  match i.val with
  | 0 | 2=>.bits 32 (warpSharedBase p thread)
  | 1=>.bits 32 0
  | 3=>.bits 32 (integerShift true false lane 4)
  | 4=>.bits 32 (sharedACopy p thread)
  | 5=>.bits 32 (integerShift true false lane 3)
  | 6=>.bits 32 (integerShift true false lane 3+512)
  | 7=>.bits 32 (sharedBCopy p thread)
  | 8 | 17=>.bits 32 (lane &&& 7)
  | 9 | 18=>.bits 32 (integerShift true false (lane &&& 7) 5)
  | 10=>.bits 32 (lane &&& 8)
  | 11=>.bits 32 (integerShift true false (lane &&& 8) 5)
  | 12=>.bits 32 (aRowPart lane)
  | 13=>.bits 32 (integerShift false false lane 4)
  | 14=>.bits 32 (integerShift true false (integerShift false false lane 4) 4)
  | 15=>.bits 32 (aLdmatrixOffset lane)
  | 16=>.bits 32 (sharedARow p thread)
  | 19=>.bits 32 (integerShift false false lane 3)
  | 20=>.bits 32 (integerShift true false (integerShift false false lane 3) 4)
  | 21=>.bits 32 (integerShift true false (lane &&& 7) 5+
      integerShift true false (integerShift false false lane 3) 4)
  | 22=>.bits 32 (bLdmatrixOffset lane)
  | 23=>.bits 32 (sharedBRow p thread)
  | 24 | 25 | 26 | 27=>.real .f32 0
  | _=>.bits 32 0

def sharedInitPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) : Nat → MachineState
  | 0=>copyPointerPrefix p thread m n k a b s 20
  | count+1=>
    let previous:=sharedInitPrefix p thread m n k a b s count
    if h : count<29 then previous.advance.write (sharedInitDst ⟨count,h⟩)
      (sharedInitValue p thread ⟨count,h⟩)
    else previous

theorem shared_init_source_fetch (i : Fin 29) :
    program[46+i.val]?=some ⟨none,.scalar (sharedInitOpcode i)⟩ := by
  fin_cases i <;> rfl

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl

theorem copy_pointer_registers (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState)
    (active : tileInactive p thread m n=false) :
    (copyPointerPrefix p thread m n k a b s 20).registers 34=some (.bits 64 (aCopySource p thread n k a)) ∧
    (copyPointerPrefix p thread m n k a b s 20).registers 35=some (.bits 64 (bCopySource p thread n k b)) ∧
    (copyPointerPrefix p thread m n k a b s 20).registers 7=some (.bits 32 (laneWord p thread)) ∧
    (copyPointerPrefix p thread m n k a b s 20).registers 8=some (.bits 32 (warpWord p thread)) := by
  have lane:=(tile_address_registers p thread m n k s active).2.2.2.1
  have warp : (coordinatePrefix p thread m n s 12).registers 8=
      some (.bits 32 (warpWord p thread)) := by
    simp [coordinatePrefix,coordinateDst,coordinateValue,write_regs,advance_regs,PTX.put]
  simp [copyPointerPrefix,copyPointerDst,copyPointerValue,tileAddressPrefix,tileAddressDst,
    afterTileGuard,afterTileCompare,active,write_regs,advance_regs,PTX.put,
    warp,lane]
  exact (coordinates_actual_tiles p thread m n s).2.2

/-- A proof projection of the actual prefix register file. This is not an
execution relation or an alternative interpreter; the equality below is
derived from the existing actual-state prefix. -/
private def sharedInitRegisters (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) :
    Nat → (Register → Option Scalar)
  | 0=>(copyPointerPrefix p thread m n k a b s 20).registers
  | count+1=>
      let previous:=sharedInitRegisters p thread m n k a b s count
      if h : count<29 then PTX.put previous (sharedInitDst ⟨count,h⟩)
        (some (sharedInitValue p thread ⟨count,h⟩))
      else previous

private theorem shared_init_register_projection (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) (count : Nat) :
    (sharedInitPrefix p thread m n k a b s count).registers=
      sharedInitRegisters p thread m n k a b s count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    by_cases bound : count<29 <;>
      simp only [sharedInitPrefix,sharedInitRegisters,bound,reduceDIte,
        write_regs,advance_regs,ih]

theorem actual_shared_init_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (active : tileInactive p thread m n=false) (i : Fin 29) :
    (sharedInitPrefix p thread m n k a b s i.val).evalOpcode
      (geometry p) thread profile (memory p) O (.scalar (sharedInitOpcode i))=
      .ok (sharedInitPrefix p thread m n k a b s (i.val+1)) := by
  have regs:=copy_pointer_registers p thread m n k a b s active
  have registers:=shared_init_register_projection p thread m n k a b s i.val
  conv_rhs =>
    rw [sharedInitPrefix]
    simp only [i.isLt,reduceDIte]
  fin_cases i <;>
    simp [sharedInitOpcode,sharedInitDst,sharedInitValue,registers,sharedInitRegisters,
      warpSharedBase,sharedACopy,sharedBCopy,sharedARow,sharedBRow,aRowPart,aLdmatrixOffset,bLdmatrixOffset,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.requireType,
      ScalarType.accepts,MachineState.readMoveOperand,bits32_exact,
      MachineState.writeIntegerResult,MachineState.writeInputValue,MachineState.integer16Type,
      MachineState.writeMemoryValue,MachineState.canonicalInteger16Word,
      PTX.put,regs.2.2.1,regs.2.2.2,IntegerWidth.bits,
      integerBinary,MachineState.chooseInteger,MachineState.productBits,MachineState.productWidth,
      pure,Except.pure,bind,Except.bind]
  all_goals first
    | rfl
    | exact congrArg (fun value : Word =>
        (sharedInitPrefix p thread m n k a b s 2).advance.write 12 (.bits 32 value))
        (BitVec.add_zero (warpWord p thread*768))

theorem shared_init_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) (count : Nat) (hc : count≤29) :
    (sharedInitPrefix p thread m n k a b s count).pc=(copyPointerPrefix p thread m n k a b s 20).pc+count ∧
    (sharedInitPrefix p thread m n k a b s count).status=(copyPointerPrefix p thread m n k a b s 20).status ∧
    (sharedInitPrefix p thread m n k a b s count).query=(copyPointerPrefix p thread m n k a b s 20).query ∧
    (sharedInitPrefix p thread m n k a b s count).instruction=(copyPointerPrefix p thread m n k a b s 20).instruction+count ∧
    (sharedInitPrefix p thread m n k a b s count).events=(copyPointerPrefix p thread m n k a b s 20).events := by
  induction count with
  | zero=>simp [sharedInitPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<29:=by omega
    simp only [sharedInitPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem actual_shared_init_of_copy_pointers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (hpc : s.pc=6) (hs : s.status=.running)
    (active : tileInactive p thread m n=false)
    (h46 : runState p profile thread O 46=copyPointerPrefix p thread m n k a b s 20) :
    ∀ count,count≤29 → runState p profile thread O (46+count)=
      sharedInitPrefix p thread m n k a b s count := by
  have tileFrame:=tile_address_prefix_frame p thread m n k s 6 (by decide)
  have copyFrame:=copy_pointer_prefix_frame p thread m n k a b s 20 (by decide)
  have copyPC : (copyPointerPrefix p thread m n k a b s 20).pc=46 := by
    rw [copyFrame.1,tileFrame.1,active_dispatch_pc p thread m n s hpc active]
  have copyStatus : (copyPointerPrefix p thread m n k a b s 20).status=.running :=
    copyFrame.2.1.trans (tileFrame.2.1.trans hs)
  intro count hc
  induction count with
  | zero=>exact h46
  | succ count ih=>
    let i : Fin 29:=⟨count,by omega⟩
    have frame:=shared_init_prefix_frame p thread m n k a b s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
      (46+count) _ _ (.scalar (sharedInitOpcode i)) (ih (by omega))
      (frame.2.1.trans copyStatus)
      (by rw [frame.1,copyPC];exact shared_init_source_fetch i)
      (actual_shared_init_step p profile thread O m n k a b s active i)

#print axioms copy_pointer_registers
#print axioms actual_shared_init_step
#print axioms actual_shared_init_of_copy_pointers
end AmpereTiledMatmul
