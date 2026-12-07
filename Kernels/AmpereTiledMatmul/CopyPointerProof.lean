import Kernels.AmpereTiledMatmul.TileAddressProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def laneARow (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  integerShift false false (laneWord p thread) 1
def laneAColumn (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  integerShift true false (laneWord p thread &&& 1) 3
def laneBColumn (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  integerShift false false (laneWord p thread) 2
def laneBRow (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  integerShift true false (laneWord p thread &&& 3) 2

def aCopyElements (p : Params) (thread : ThreadCoord (geometry p)) (n k : Word) : BitVec 64 :=
  (tileRowWord p thread n+(laneARow p thread).setWidth 64)*k.setWidth 64+
    (laneAColumn p thread).setWidth 64
def bCopyElements (p : Params) (thread : ThreadCoord (geometry p)) (n k : Word) : BitVec 64 :=
  (tileColWord p thread n+(laneBColumn p thread).setWidth 64)*k.setWidth 64+
    (laneBRow p thread).setWidth 64
def aCopySource (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (a : BitVec 64) : BitVec 64 :=
  a+integerShift true false (aCopyElements p thread n k) 1
def bCopySource (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (b : BitVec 64) : BitVec 64 :=
  b+integerShift true false (bCopyElements p thread n k) 1

def copyPointerDst (i : Fin 20) : Register :=
  match i.val with
  | 0 | 4 | 5 | 10 | 14 | 15=>18
  | 1 | 2 | 3 | 7 | 8 | 9=>34
  | 16=>36
  | _=>35
def copyPointerOpcode (i : Fin 20) : ScalarOpcode :=
  match i.val with
  | 0=>.shift false false .w32 18 (.register 7) (.immediate (.bits 32 1))
  | 1=>.integerConvert ⟨false,.w32,false,.w64⟩ 34 (.register 18)
  | 2=>.integerBinary .add false .w64 34 (.register 31) (.register 34)
  | 3=>.product .low false .w64 34 (.register 34) (.register 33)
  | 4=>.integerBinary .bitAnd false .w32 18 (.register 7) (.immediate (.bits 32 1))
  | 5=>.shift true false .w32 18 (.register 18) (.immediate (.bits 32 3))
  | 6=>.integerConvert ⟨false,.w32,false,.w64⟩ 35 (.register 18)
  | 7=>.integerBinary .add false .w64 34 (.register 34) (.register 35)
  | 8=>.shift true false .w64 34 (.register 34) (.immediate (.bits 32 1))
  | 9=>.integerBinary .add false .w64 34 (.register 25) (.register 34)
  | 10=>.shift false false .w32 18 (.register 7) (.immediate (.bits 32 2))
  | 11=>.integerConvert ⟨false,.w32,false,.w64⟩ 35 (.register 18)
  | 12=>.integerBinary .add false .w64 35 (.register 32) (.register 35)
  | 13=>.product .low false .w64 35 (.register 35) (.register 33)
  | 14=>.integerBinary .bitAnd false .w32 18 (.register 7) (.immediate (.bits 32 3))
  | 15=>.shift true false .w32 18 (.register 18) (.immediate (.bits 32 2))
  | 16=>.integerConvert ⟨false,.w32,false,.w64⟩ 36 (.register 18)
  | 17=>.integerBinary .add false .w64 35 (.register 35) (.register 36)
  | 18=>.shift true false .w64 35 (.register 35) (.immediate (.bits 32 1))
  | _=>.integerBinary .add false .w64 35 (.register 26) (.register 35)

def copyPointerValue (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (a b : BitVec 64) (i : Fin 20) : Scalar :=
  match i.val with
  | 0=>.bits 32 (laneARow p thread)
  | 1=>.bits 64 ((laneARow p thread).setWidth 64)
  | 2=>.bits 64 (tileRowWord p thread n+(laneARow p thread).setWidth 64)
  | 3=>.bits 64 ((tileRowWord p thread n+(laneARow p thread).setWidth 64)*k.setWidth 64)
  | 4=>.bits 32 (laneWord p thread &&& 1)
  | 5=>.bits 32 (laneAColumn p thread)
  | 6=>.bits 64 ((laneAColumn p thread).setWidth 64)
  | 7=>.bits 64 (aCopyElements p thread n k)
  | 8=>.bits 64 (integerShift true false (aCopyElements p thread n k) 1)
  | 9=>.bits 64 (aCopySource p thread n k a)
  | 10=>.bits 32 (laneBColumn p thread)
  | 11=>.bits 64 ((laneBColumn p thread).setWidth 64)
  | 12=>.bits 64 (tileColWord p thread n+(laneBColumn p thread).setWidth 64)
  | 13=>.bits 64 ((tileColWord p thread n+(laneBColumn p thread).setWidth 64)*k.setWidth 64)
  | 14=>.bits 32 (laneWord p thread &&& 3)
  | 15=>.bits 32 (laneBRow p thread)
  | 16=>.bits 64 ((laneBRow p thread).setWidth 64)
  | 17=>.bits 64 (bCopyElements p thread n k)
  | 18=>.bits 64 (integerShift true false (bCopyElements p thread n k) 1)
  | _=>.bits 64 (bCopySource p thread n k b)

def copyPointerPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) : Nat → MachineState
  | 0=>tileAddressPrefix p thread m n k s 6
  | count+1=>
    let previous:=copyPointerPrefix p thread m n k a b s count
    if h : count<20 then previous.advance.write (copyPointerDst ⟨count,h⟩)
      (copyPointerValue p thread n k a b ⟨count,h⟩)
    else previous

theorem copy_pointer_source_fetch (i : Fin 20) :
    program[26+i.val]?=some ⟨none,.scalar (copyPointerOpcode i)⟩ := by
  fin_cases i <;> rfl

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl
private theorem bits64_exact (value : BitVec 64) :
    MachineState.bits 64 (.bits 64 value)=.ok value := rfl

theorem tile_address_registers (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (s : MachineState) (active : tileInactive p thread m n=false) :
    (tileAddressPrefix p thread m n k s 6).registers 31=some (.bits 64 (tileRowWord p thread n)) ∧
    (tileAddressPrefix p thread m n k s 6).registers 32=some (.bits 64 (tileColWord p thread n)) ∧
    (tileAddressPrefix p thread m n k s 6).registers 33=some (.bits 64 (k.setWidth 64)) ∧
    (tileAddressPrefix p thread m n k s 6).registers 7=some (.bits 32 (laneWord p thread)) ∧
    (tileAddressPrefix p thread m n k s 6).registers 25=s.registers 25 ∧
    (tileAddressPrefix p thread m n k s 6).registers 26=s.registers 26 := by
  have lane:=(coordinates_actual_tiles p thread m n s).2.2
  have aKeep:=coordinates_keep_parameters p thread m n s 0
  have bKeep:=coordinates_keep_parameters p thread m n s 1
  simp [tileAddressPrefix,tileAddressDst,tileAddressValue,afterTileGuard,afterTileCompare,
    active,MachineState.write,MachineState.advance,PTX.put,lane,slotDst] at aKeep bKeep ⊢
  exact ⟨aKeep,bKeep⟩

theorem actual_copy_pointer_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (ha : s.registers 25=some (.bits 64 a))
    (hb : s.registers 26=some (.bits 64 b)) (active : tileInactive p thread m n=false)
    (i : Fin 20) :
    (copyPointerPrefix p thread m n k a b s i.val).evalOpcode
      (geometry p) thread profile (memory p) O (.scalar (copyPointerOpcode i))=
      .ok (copyPointerPrefix p thread m n k a b s (i.val+1)) := by
  have write_regs (state : MachineState) (dst : Register) (value : Scalar) :
      (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl
  obtain ⟨r31,r32,r33,r7,r25,r26⟩:=tile_address_registers p thread m n k s active
  have aReg:=r25.trans ha
  have bReg:=r26.trans hb
  fin_cases i <;>
    simp [copyPointerPrefix,copyPointerOpcode,copyPointerDst,copyPointerValue,
      aCopyElements,bCopyElements,aCopySource,bCopySource,laneARow,laneAColumn,laneBColumn,laneBRow,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
      MachineState.readMoveOperand,bits32_exact,bits64_exact,write_regs,
      MachineState.writeIntegerResult,
      MachineState.advance,PTX.put,r31,r32,r33,r7,aReg,bReg,IntegerWidth.bits,
      IntegerConversion.apply,integerBinary,MachineState.chooseInteger,
      MachineState.productBits,MachineState.productWidth,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem copy_pointer_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState) (count : Nat) (hc : count≤20) :
    (copyPointerPrefix p thread m n k a b s count).pc=(tileAddressPrefix p thread m n k s 6).pc+count ∧
    (copyPointerPrefix p thread m n k a b s count).status=(tileAddressPrefix p thread m n k s 6).status ∧
    (copyPointerPrefix p thread m n k a b s count).query=(tileAddressPrefix p thread m n k s 6).query ∧
    (copyPointerPrefix p thread m n k a b s count).instruction=(tileAddressPrefix p thread m n k s 6).instruction+count ∧
    (copyPointerPrefix p thread m n k a b s count).events=(tileAddressPrefix p thread m n k s 6).events := by
  induction count with
  | zero=>simp [copyPointerPrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<20:=by omega
    simp only [copyPointerPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem actual_copy_pointers_of_tile_addresses (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (a b : BitVec 64)
    (s : MachineState) (hpc : s.pc=6) (hs : s.status=.running)
    (ha : s.registers 25=some (.bits 64 a)) (hb : s.registers 26=some (.bits 64 b))
    (active : tileInactive p thread m n=false)
    (h26 : runState p profile thread O 26=tileAddressPrefix p thread m n k s 6) :
    ∀ count,count≤20 → runState p profile thread O (26+count)=
      copyPointerPrefix p thread m n k a b s count := by
  have tileFrame:=tile_address_prefix_frame p thread m n k s 6 (by decide)
  have tilePC : (tileAddressPrefix p thread m n k s 6).pc=26 := by
    rw [tileFrame.1,active_dispatch_pc p thread m n s hpc active]
  intro count hc
  induction count with
  | zero=>exact h26
  | succ count ih=>
    let i : Fin 20:=⟨count,by omega⟩
    have frame:=copy_pointer_prefix_frame p thread m n k a b s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
      (26+count) _ _ (.scalar (copyPointerOpcode i)) (ih (by omega))
      (frame.2.1.trans (tileFrame.2.1.trans hs))
      (by rw [frame.1,tilePC];exact copy_pointer_source_fetch i)
      (actual_copy_pointer_step p profile thread O m n k a b s ha hb active i)

#print axioms tile_address_registers
#print axioms actual_copy_pointer_step
#print axioms actual_copy_pointers_of_tile_addresses
end AmpereTiledMatmul
