import Kernels.MoEExperts.ParameterValueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
def row (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.y.val*p.block.y+thread.localThread.y.val
def col (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.x.val*p.block.x+thread.localThread.x.val
def colWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.x.val*BitVec.ofNat 32 p.block.x+BitVec.ofNat 32 thread.localThread.x.val
def rowWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.y.val*BitVec.ofNat 32 p.block.y+BitVec.ofNat 32 thread.localThread.y.val
def coordinateDst (i : Fin 8) : Register :=
  match i.val with
  | 0=>8
  | 1=>9
  | 2=>10
  | 3=>11
  | 4=>12
  | 5=>13
  | 6=>14
  | _=>15

def coordinateValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 8) : Scalar :=
  match i.val with
  | 0 => .bits 32 (BitVec.ofNat 32 thread.block.x.val)
  | 1 => .bits 32 (BitVec.ofNat 32 p.block.x)
  | 2 => .bits 32 (BitVec.ofNat 32 thread.localThread.x.val)
  | 3 => .bits 32 (colWord p thread)
  | 4 => .bits 32 (BitVec.ofNat 32 thread.block.y.val)
  | 5 => .bits 32 (BitVec.ofNat 32 p.block.y)
  | 6 => .bits 32 (BitVec.ofNat 32 thread.localThread.y.val)
  | _ => .bits 32 (rowWord p thread)

def coordinateOpcode (i : Fin 8) : ScalarOpcode :=
  match i.val with
  | 0=>.move (.unsigned .w32) 8 (.special .ctaidX)
  | 1=>.move (.unsigned .w32) 9 (.special .ntidX)
  | 2=>.move (.unsigned .w32) 10 (.special .tidX)
  | 3=>.integerMad .low false .w32 11 (.register 8) (.register 9) (.register 10)
  | 4=>.move (.unsigned .w32) 12 (.special .ctaidY)
  | 5=>.move (.unsigned .w32) 13 (.special .ntidY)
  | 6=>.move (.unsigned .w32) 14 (.special .tidY)
  | _=>.integerMad .low false .w32 15 (.register 12) (.register 13) (.register 14)

def coordinatePrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    Nat → MachineState
  | 0 => s
  | n+1 =>
    let previous := coordinatePrefix p thread s n
    if h : n<8 then previous.advance.write (coordinateDst ⟨n,h⟩) (coordinateValue p thread ⟨n,h⟩)
    else previous


theorem row_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    row p thread<p.grid.y*p.block.y := by
  have ht : thread.localThread.y.val<p.block.y := thread.localThread.y.isLt
  have hb : thread.block.y.val<p.grid.y := thread.block.y.isLt
  calc
    row p thread=thread.block.y.val*p.block.y+thread.localThread.y.val := rfl
    _<thread.block.y.val*p.block.y+p.block.y := Nat.add_lt_add_left ht _
    _=(thread.block.y.val+1)*p.block.y := (Nat.succ_mul _ _).symm
    _≤p.grid.y*p.block.y := Nat.mul_le_mul_right p.block.y hb

theorem col_lt_launch (p : Params) (thread : ThreadCoord (geometry p)) :
    col p thread<p.grid.x*p.block.x := by
  have ht : thread.localThread.x.val<p.block.x := thread.localThread.x.isLt
  have hb : thread.block.x.val<p.grid.x := thread.block.x.isLt
  calc
    col p thread=thread.block.x.val*p.block.x+thread.localThread.x.val := rfl
    _<thread.block.x.val*p.block.x+p.block.x := Nat.add_lt_add_left ht _
    _=(thread.block.x.val+1)*p.block.x := (Nat.succ_mul _ _).symm
    _≤p.grid.x*p.block.x := Nat.mul_le_mul_right p.block.x hb

theorem row_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid.y*p.block.y≤2^32) :
    ((BitVec.ofNat 32 thread.block.y.val*BitVec.ofNat 32 p.block.y)+
      BitVec.ofNat 32 thread.localThread.y.val).toNat=row p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (row_lt_launch p thread) hbound)

theorem col_word_no_wrap (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid.x*p.block.x≤2^32) :
    ((BitVec.ofNat 32 thread.block.x.val*BitVec.ofNat 32 p.block.x)+
      BitVec.ofNat 32 thread.localThread.x.val).toNat=col p thread := by
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (col_lt_launch p thread) hbound)


theorem coordinate_source_fetch (i : Fin 8) :
    program[9+i.val]? = some ⟨none,.scalar (coordinateOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_coordinate_step (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 8) :
    (coordinatePrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (coordinateOpcode i)) =
      .ok (coordinatePrefix p thread s (i.val+1)) := by
  fin_cases i <;>
    simp [coordinatePrefix,coordinateOpcode,coordinateValue,coordinateDst,colWord,rowWord,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
      MachineState.operand,MachineState.bits,MachineState.requireType,ScalarType.accepts,
      specialRegisterValue,geometry,MachineState.write,MachineState.advance,PTX.put,
      MachineState.productBits,MachineState.productWidth,IntegerWidth.bits,
      pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem coordinate_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (count : Nat) (hc : count≤8) :
    (coordinatePrefix p thread s count).pc=s.pc+count ∧
    (coordinatePrefix p thread s count).status=s.status ∧
    (coordinatePrefix p thread s count).query=s.query ∧
    (coordinatePrefix p thread s count).instruction=s.instruction+count ∧
    (coordinatePrefix p thread s count).events=s.events := by
  induction count with
  | zero => simp [coordinatePrefix]
  | succ count ih =>
    obtain ⟨hpc,hs,hq,hi,he⟩ := ih (by omega)
    have hlt : count<8 := by omega
    simp only [coordinatePrefix,hlt,reduceDIte,MachineState.write,MachineState.advance]
    exact ⟨by omega,hs,hq,by omega,he⟩

theorem complete_coordinates (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤8 →
      runState p profile thread O (9+count)=
        coordinatePrefix p thread (runState p profile thread O 9) count := by
  obtain ⟨hpc,hs,hq,hi,_⟩ :=
    complete_parameter_prefix p profile thread O steps hexit 9 (by omega)
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    let i : Fin 8 := ⟨count,by omega⟩
    have hframe := coordinate_prefix_frame p thread (runState p profile thread O 9) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (9+count)
      (coordinatePrefix p thread (runState p profile thread O 9) count)
      (coordinatePrefix p thread (runState p profile thread O 9) (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega))
      (hframe.2.1.trans hs)
      (by rw [hframe.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step p profile thread O _ i)

theorem coordinates_keep_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (coordinatePrefix p thread s 8).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;> simp [coordinatePrefix,coordinateDst,slotDst,
    MachineState.write,MachineState.advance,PTX.put]

theorem coordinates_actual_indices (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (coordinatePrefix p thread s 8).registers 11=some (.bits 32 (colWord p thread)) ∧
    (coordinatePrefix p thread s 8).registers 15=some (.bits 32 (rowWord p thread)) := by
  simp [coordinatePrefix,coordinateDst,coordinateValue,
    MachineState.write,MachineState.advance,PTX.put]


#print axioms row_lt_launch
#print axioms col_lt_launch
#print axioms row_word_no_wrap
#print axioms col_word_no_wrap
#print axioms coordinate_source_fetch
#print axioms actual_coordinate_step
#print axioms coordinate_prefix_frame
#print axioms complete_coordinates
#print axioms coordinates_keep_parameter_registers
#print axioms coordinates_actual_indices
end MoEExperts
