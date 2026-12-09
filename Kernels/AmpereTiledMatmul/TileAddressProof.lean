import Common.Proof.Values.Integer16FrameRules
import Kernels.AmpereTiledMatmul.TileLayoutProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def columns64 (n : Word) : BitVec 64 := (colTilesWord n).setWidth 64
def tileRowWord (p : Params) (thread : ThreadCoord (geometry p)) (n : Word) : BitVec 64 :=
  integerShift true false ((tileWord p thread).udiv (columns64 n)) 4
def tileColWord (p : Params) (thread : ThreadCoord (geometry p)) (n : Word) : BitVec 64 :=
  integerShift true false ((tileWord p thread).umod (columns64 n)) 3

theorem active_columns_nonzero (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (active : tileInactive p thread m n=false) : columns64 n≠0 := by
  have hlt : (tileWord p thread).toNat<(countWord m n).toNat := by
    simpa [tileInactive,integerCompare,BitVec.ule] using active
  have hn : 0<n.toNat/8 := by
    rw [count_word_value] at hlt
    by_contra hz
    have he : n.toNat/8=0 := by omega
    simp [he] at hlt
  intro hz
  have hnat:=congrArg BitVec.toNat hz
  simp [columns64,BitVec.toNat_setWidth,col_tiles_word_value] at hnat
  omega

def tileAddressDst (i : Fin 6) : Register :=
  match i.val with | 0=>29 | 1 | 3=>31 | 2 | 4=>32 | _=>33

def tileAddressOpcode (i : Fin 6) : ScalarOpcode :=
  match i.val with
  | 0=>.integerConvert ⟨false,.w32,false,.w64⟩ 29 (.register 11)
  | 1=>.integerBinary .div false .w64 31 (.register 28) (.register 29)
  | 2=>.integerBinary .rem false .w64 32 (.register 28) (.register 29)
  | 3=>.shift true false .w64 31 (.register 31) (.immediate (.bits 32 4))
  | 4=>.shift true false .w64 32 (.register 32) (.immediate (.bits 32 3))
  | _=>.integerConvert ⟨false,.w32,false,.w64⟩ 33 (.register 3)

def tileAddressValue (p : Params) (thread : ThreadCoord (geometry p))
    (n k : Word) (i : Fin 6) : Scalar :=
  match i.val with
  | 0=>.bits 64 (columns64 n)
  | 1=>.bits 64 ((tileWord p thread).udiv (columns64 n))
  | 2=>.bits 64 ((tileWord p thread).umod (columns64 n))
  | 3=>.bits 64 (tileRowWord p thread n)
  | 4=>.bits 64 (tileColWord p thread n)
  | _=>.bits 64 (k.setWidth 64)

def tileAddressPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (s : MachineState) : Nat → MachineState
  | 0=>afterTileGuard p thread m n s
  | count+1=>
    let previous:=tileAddressPrefix p thread m n k s count
    if h : count<6 then previous.advance.write (tileAddressDst ⟨count,h⟩)
      (tileAddressValue p thread n k ⟨count,h⟩)
    else previous

theorem tile_address_source_fetch (i : Fin 6) :
    program[20+i.val]?=some ⟨none,.scalar (tileAddressOpcode i)⟩ := by
  fin_cases i <;> rfl

private theorem bits32_exact (value : BitVec 32) :
    MachineState.bits 32 (.bits 32 value)=.ok value := rfl
private theorem bits64_exact (value : BitVec 64) :
    MachineState.bits 64 (.bits 64 value)=.ok value := rfl

theorem actual_tile_address_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (s : MachineState)
    (hk : s.registers 3=some (.bits 32 k)) (active : tileInactive p thread m n=false)
    (i : Fin 6) :
    (tileAddressPrefix p thread m n k s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (tileAddressOpcode i))=
      .ok (tileAddressPrefix p thread m n k s (i.val+1)) := by
  have write_regs (state : MachineState) (dst : Register) (value : Scalar) :
      (state.write dst value).registers=PTX.put state.registers dst (some value) := rfl
  have denom:=active_columns_nonzero p thread m n active
  have nonzero : (colTilesWord n).setWidth 64≠(0#64) := denom
  have regs:=coordinates_actual_tiles p thread m n s
  have colreg : (coordinatePrefix p thread m n s 12).registers 11=
      some (.bits 32 (colTilesWord n)) := by
    simp [coordinatePrefix,coordinateDst,coordinateValue,MachineState.write,MachineState.advance,PTX.put]
  have kreg : (coordinatePrefix p thread m n s 12).registers 3=some (.bits 32 k) :=
    (coordinates_keep_parameters p thread m n s 5).trans hk
  fin_cases i <;>
    simp [tileAddressPrefix,tileAddressOpcode,tileAddressDst,tileAddressValue,
      afterTileGuard,afterTileCompare,active,tileRowWord,tileColWord,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,
      MachineState.readMoveOperand,bits32_exact,bits64_exact,write_regs,
      MachineState.advance,PTX.put,regs.1,regs.2.1,colreg,kreg,IntegerWidth.bits,
      IntegerConversion.apply,integerBinary,denom,nonzero,BitVec.cast_eq,MachineState.chooseInteger,
      columns64,pure,Except.pure,bind,Except.bind]
  all_goals first
    | rfl
    | (rw [if_neg nonzero];rfl)

theorem tile_address_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (s : MachineState) (count : Nat) (hc : count≤6) :
    (tileAddressPrefix p thread m n k s count).pc=(afterTileGuard p thread m n s).pc+count ∧
    (tileAddressPrefix p thread m n k s count).status=s.status ∧
    (tileAddressPrefix p thread m n k s count).query=s.query ∧
    (tileAddressPrefix p thread m n k s count).instruction=s.instruction+14+count ∧
    (tileAddressPrefix p thread m n k s count).events=s.events := by
  induction count with
  | zero=>
    have frame:=dispatch_frame p thread m n s
    exact ⟨by simp [tileAddressPrefix],frame.1,frame.2.1,by simpa [tileAddressPrefix] using frame.2.2.2,
      frame.2.2.1⟩
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<6:=by omega
    simp only [tileAddressPrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem actual_tile_addresses_of_dispatch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (m n k : Word) (s : MachineState)
    (hpc : s.pc=6) (hs : s.status=.running) (hk : s.registers 3=some (.bits 32 k))
    (active : tileInactive p thread m n=false)
    (h20 : runState p profile thread O 20=afterTileGuard p thread m n s) :
    ∀ count,count≤6 → runState p profile thread O (20+count)=
      tileAddressPrefix p thread m n k s count := by
  have basePC:=active_dispatch_pc p thread m n s hpc active
  intro count hc
  induction count with
  | zero=>exact h20
  | succ count ih=>
    let i : Fin 6:=⟨count,by omega⟩
    have frame:=tile_address_prefix_frame p thread m n k s count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (20+count)
      _ _ (.scalar (tileAddressOpcode i)) (ih (by omega)) (frame.2.1.trans hs)
      (by rw [frame.1,basePC];exact tile_address_source_fetch i)
      (actual_tile_address_step p profile thread O m n k s hk active i)

#print axioms active_columns_nonzero
#print axioms actual_tile_address_step
#print axioms actual_tile_addresses_of_dispatch
end AmpereTiledMatmul
