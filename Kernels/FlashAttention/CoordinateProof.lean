import Kernels.FlashAttention.ParameterValueProof
namespace FlashAttention
open PTX.Model

def colWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.x.val*BitVec.ofNat 32 p.blockCols+
    BitVec.ofNat 32 thread.localThread.x.val

def rowWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.y.val*BitVec.ofNat 32 p.blockRows+
    BitVec.ofNat 32 thread.localThread.y.val

def coordinateDst (i : Fin 8) : Register :=
  match i.val with | 0=>4 | 1=>5 | 2=>6 | 3=>7 | 4=>4 | 5=>5 | 6=>6 | _=>8

def coordinateValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 8) : Scalar :=
  match i.val with
  | 0 => .bits 32 (BitVec.ofNat 32 thread.block.x.val)
  | 1 => .bits 32 (BitVec.ofNat 32 p.blockCols)
  | 2 => .bits 32 (BitVec.ofNat 32 thread.localThread.x.val)
  | 3 => .bits 32 (colWord p thread)
  | 4 => .bits 32 (BitVec.ofNat 32 thread.block.y.val)
  | 5 => .bits 32 (BitVec.ofNat 32 p.blockRows)
  | 6 => .bits 32 (BitVec.ofNat 32 thread.localThread.y.val)
  | _ => .bits 32 (rowWord p thread)

def coordinateOpcode (i : Fin 8) : ScalarOpcode :=
  match i.val with
  | 0 => .move (.unsigned .w32) 4 (.special .ctaidX)
  | 1 => .move (.unsigned .w32) 5 (.special .ntidX)
  | 2 => .move (.unsigned .w32) 6 (.special .tidX)
  | 3 => .integerMad .low false .w32 7 (.register 4) (.register 5) (.register 6)
  | 4 => .move (.unsigned .w32) 4 (.special .ctaidY)
  | 5 => .move (.unsigned .w32) 5 (.special .ntidY)
  | 6 => .move (.unsigned .w32) 6 (.special .tidY)
  | _ => .integerMad .low false .w32 8 (.register 4) (.register 5) (.register 6)


def coordinatePrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    Nat → MachineState
  | 0 => s
  | n+1 =>
    let previous := coordinatePrefix p thread s n
    if h : n<8 then previous.advance.write (coordinateDst ⟨n,h⟩) (coordinateValue p thread ⟨n,h⟩)
    else previous

theorem coordinate_source_fetch (i : Fin 8) :
    program[8+i.val]? = some ⟨none,.scalar (coordinateOpcode i)⟩ := by
  fin_cases i <;> rfl

theorem actual_coordinate_step {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (i : Fin 8) :
    (coordinatePrefix p thread s i.val).evalOpcode (geometry p) thread profile (memory (initial:=initial) p) O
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

theorem complete_coordinates {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState (initial:=initial) p profile thread O steps).status=.exited) :
    ∀ count,count≤8 →
      runState (initial:=initial) p profile thread O (8+count)=
        coordinatePrefix p thread (runState (initial:=initial) p profile thread O 8) count := by
  obtain ⟨hpc,hs,hq,hi,_⟩ :=
    complete_parameter_prefix (initial:=initial) p profile thread O steps hexit 8 (by omega)
  intro count hc
  induction count with
  | zero => rfl
  | succ count ih =>
    let i : Fin 8 := ⟨count,by omega⟩
    have hframe := coordinate_prefix_frame p thread (runState (initial:=initial) p profile thread O 8) count (by omega)
    exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O (8+count)
      (coordinatePrefix p thread (runState (initial:=initial) p profile thread O 8) count)
      (coordinatePrefix p thread (runState (initial:=initial) p profile thread O 8) (count+1))
      (.scalar (coordinateOpcode i)) (ih (by omega))
      (hframe.2.1.trans hs)
      (by rw [hframe.1,hpc];exact coordinate_source_fetch i)
      (actual_coordinate_step (initial:=initial) p profile thread O _ i)

theorem coordinates_keep_parameter_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (coordinatePrefix p thread s 8).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;> simp [coordinatePrefix,coordinateDst,slotDst,
    MachineState.write,MachineState.advance,PTX.put]

theorem coordinates_actual_indices (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (coordinatePrefix p thread s 8).registers 7=some (.bits 32 (colWord p thread)) ∧
    (coordinatePrefix p thread s 8).registers 8=some (.bits 32 (rowWord p thread)) := by
  simp [coordinatePrefix,coordinateDst,coordinateValue,
    MachineState.write,MachineState.advance,PTX.put]

#print axioms coordinate_source_fetch
#print axioms actual_coordinate_step
#print axioms coordinate_prefix_frame
#print axioms complete_coordinates
#print axioms coordinates_keep_parameter_registers
#print axioms coordinates_actual_indices
end FlashAttention
