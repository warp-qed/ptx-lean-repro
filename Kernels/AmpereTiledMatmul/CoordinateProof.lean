import Kernels.AmpereTiledMatmul.Proof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- These are arbitrary values read by the actual hprefix, not the launch
specification's expected parameters. No read-value assumption is added to Pre. -/
theorem actual_parameter_dimensions (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ m n : Word,
      (runState p profile thread O 6).registers 1=some (.bits 32 m) ∧
      (runState p profile thread O 6).registers 2=some (.bits 32 n) := by
  obtain ⟨answers,_,hprefix⟩ := complete_parameter_normal_form p profile thread O steps hexit
  have hm := (answers 3).typed
  have hn := (answers 4).typed
  have rm := parameter_prefix_register p thread answers 3
  have rn := parameter_prefix_register p thread answers 4
  rw [hprefix 6 (by decide)]
  cases em : (answers 3).value with
  | predicate value => simp [em,slotType,ScalarType.accepts] at hm
  | real format value => simp [em,slotType,ScalarType.accepts] at hm
  | packedReal format values => simp [em,slotType,ScalarType.accepts] at hm
  | bits width value =>
    have widthEq : width=32 := by simpa [slotType,ScalarType.accepts,IntegerWidth.bits,em] using hm
    subst width
    cases en : (answers 4).value with
    | predicate value => simp [en,slotType,ScalarType.accepts] at hn
    | real format value => simp [en,slotType,ScalarType.accepts] at hn
    | packedReal format values => simp [en,slotType,ScalarType.accepts] at hn
    | bits width valueN =>
      have widthEq : width=32 := by simpa [slotType,ScalarType.accepts,IntegerWidth.bits,en] using hn
      subst width
      exact ⟨value,valueN,by simpa [slotDst,em] using rm,
        by simpa [slotDst,en] using rn⟩

def tidWord (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  BitVec.ofNat 32 thread.localThread.x.val
def ctaWord (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  BitVec.ofNat 32 thread.block.x.val
def blockWord (p : Params) : Word := BitVec.ofNat 32 (32*p.warps)
def laneWord (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  tidWord p thread &&& 31
def warpWord (p : Params) (thread : ThreadCoord (geometry p)) : Word :=
  integerShift false false (tidWord p thread) 5
def warpsWord (p : Params) : Word := integerShift false false (blockWord p) 5
def rowTilesWord (m : Word) : Word := integerShift false false m 4
def colTilesWord (n : Word) : Word := integerShift false false n 3
def tileWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (ctaWord p thread) (warpsWord p) +
    (warpWord p thread).setWidth 64
def countWord (m n : Word) : BitVec 64 :=
  integerWideProduct false (rowTilesWord m) (colTilesWord n)

def coordinateDst (i : Fin 12) : Register :=
  match i.val with
  | 0=>4 | 1=>5 | 2=>6 | 3=>7 | 4=>8 | 5=>9 | 6=>10 | 7=>11
  | 8 | 10=>28 | 9=>29 | _=>30

def coordinateOpcode (i : Fin 12) : ScalarOpcode :=
  match i.val with
  | 0=>.move (.unsigned .w32) 4 (.special .tidX)
  | 1=>.move (.unsigned .w32) 5 (.special .ctaidX)
  | 2=>.move (.unsigned .w32) 6 (.special .ntidX)
  | 3=>.integerBinary .bitAnd false .w32 7 (.register 4) (.immediate (.bits 32 31))
  | 4=>.shift false false .w32 8 (.register 4) (.immediate (.bits 32 5))
  | 5=>.shift false false .w32 9 (.register 6) (.immediate (.bits 32 5))
  | 6=>.shift false false .w32 10 (.register 1) (.immediate (.bits 32 4))
  | 7=>.shift false false .w32 11 (.register 2) (.immediate (.bits 32 3))
  | 8=>.product .wide false .w32 28 (.register 5) (.register 9)
  | 9=>.integerConvert ⟨false,.w32,false,.w64⟩ 29 (.register 8)
  | 10=>.integerBinary .add false .w64 28 (.register 28) (.register 29)
  | _=>.product .wide false .w32 30 (.register 10) (.register 11)

def coordinateValue (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (i : Fin 12) : Scalar :=
  match i.val with
  | 0=>.bits 32 (tidWord p thread)
  | 1=>.bits 32 (ctaWord p thread)
  | 2=>.bits 32 (blockWord p)
  | 3=>.bits 32 (laneWord p thread)
  | 4=>.bits 32 (warpWord p thread)
  | 5=>.bits 32 (warpsWord p)
  | 6=>.bits 32 (rowTilesWord m)
  | 7=>.bits 32 (colTilesWord n)
  | 8=>.bits 64 (integerWideProduct false (ctaWord p thread) (warpsWord p))
  | 9=>.bits 64 ((warpWord p thread).setWidth 64)
  | 10=>.bits 64 (tileWord p thread)
  | _=>.bits 64 (countWord m n)

def coordinatePrefix (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) : Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=coordinatePrefix p thread m n s count
    if h : count<12 then previous.advance.write (coordinateDst ⟨count,h⟩)
      (coordinateValue p thread m n ⟨count,h⟩)
    else previous

theorem coordinate_source_fetch (i : Fin 12) :
    program[6+i.val]?=some ⟨none,.scalar (coordinateOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_coordinate_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (m n : Word)
    (hm : s.registers 1=some (.bits 32 m)) (hn : s.registers 2=some (.bits 32 n))
    (i : Fin 12) :
    (coordinatePrefix p thread m n s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (coordinateOpcode i)) =
      .ok (coordinatePrefix p thread m n s (i.val+1)) := by
  fin_cases i <;>
    simp [coordinatePrefix,coordinateDst,coordinateValue,coordinateOpcode,
      tidWord,ctaWord,blockWord,laneWord,warpWord,warpsWord,rowTilesWord,colTilesWord,
      tileWord,countWord,hm,hn,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.readMoveOperand,MachineState.operand,MachineState.bits,
      MachineState.requireType,ScalarType.accepts,specialRegisterValue,geometry,
      MachineState.write,MachineState.advance,PTX.put,MachineState.productBits,
      MachineState.productWidth,IntegerWidth.bits,IntegerConversion.apply,
      integerBinary,MachineState.chooseInteger,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem coordinate_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) (count : Nat) (hc : count≤12) :
    (coordinatePrefix p thread m n s count).pc=s.pc+count ∧
    (coordinatePrefix p thread m n s count).status=s.status ∧
    (coordinatePrefix p thread m n s count).query=s.query ∧
    (coordinatePrefix p thread m n s count).instruction=s.instruction+count ∧
    (coordinatePrefix p thread m n s count).events=s.events := by
  induction count with
  | zero=>simp [coordinatePrefix]
  | succ count ih=>
    obtain ⟨hpc,hs,hq,hi,he⟩:=ih (by omega)
    have hlt : count<12:=by omega
    simp only [coordinatePrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem complete_coordinate_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (m n : Word)
    (hm : (runState p profile thread O 6).registers 1=some (.bits 32 m))
    (hn : (runState p profile thread O 6).registers 2=some (.bits 32 n)) :
    ∀ count,count≤12 →
      runState p profile thread O (6+count)=
        coordinatePrefix p thread m n (runState p profile thread O 6) count := by
  obtain ⟨hpc,hs,_,_,_⟩:=complete_parameter_prefix p profile thread O steps hexit 6 (by decide)
  intro count hc
  induction count with
  | zero=>rfl
  | succ count ih=>
    let i : Fin 12:=⟨count,by omega⟩
    have frame:=coordinate_prefix_frame p thread m n (runState p profile thread O 6) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
      (6+count) _ _ (.scalar (coordinateOpcode i)) (ih (by omega))
      (frame.2.1.trans hs)
      (by rw [frame.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step p profile thread O _ m n hm hn i)

theorem coordinates_keep_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) (slot : ParameterSlot) :
    (coordinatePrefix p thread m n s 12).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;> simp [coordinatePrefix,coordinateDst,slotDst,
    MachineState.write,MachineState.advance,PTX.put]

theorem coordinates_actual_tiles (p : Params) (thread : ThreadCoord (geometry p))
    (m n : Word) (s : MachineState) :
    (coordinatePrefix p thread m n s 12).registers 28=some (.bits 64 (tileWord p thread)) ∧
    (coordinatePrefix p thread m n s 12).registers 30=some (.bits 64 (countWord m n)) ∧
    (coordinatePrefix p thread m n s 12).registers 7=some (.bits 32 (laneWord p thread)) := by
  simp [coordinatePrefix,coordinateDst,coordinateValue,
    MachineState.write,MachineState.advance,PTX.put]

/-- Every complete actual candidate reaches this exact hprefix. m and n remain
the actual typed read values: this theorem does not identify them with p.m/p.n. -/
theorem complete_actual_coordinates (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∃ m n : Word,
      runState p profile thread O 18=
        coordinatePrefix p thread m n (runState p profile thread O 6) 12 ∧
      (runState p profile thread O 18).registers 28=some (.bits 64 (tileWord p thread)) ∧
      (runState p profile thread O 18).registers 30=some (.bits 64 (countWord m n)) := by
  obtain ⟨m,n,hm,hn⟩:=actual_parameter_dimensions p profile thread O steps hexit
  have hprefix:=complete_coordinate_prefix p profile thread O steps hexit m n hm hn 12 (by decide)
  have values:=coordinates_actual_tiles p thread m n (runState p profile thread O 6)
  exact ⟨m,n,hprefix,by rw [hprefix];exact values.1,by rw [hprefix];exact values.2.1⟩

#print axioms actual_parameter_dimensions
#print axioms actual_coordinate_step
#print axioms complete_actual_coordinates
end AmpereTiledMatmul
