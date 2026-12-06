import Kernels.HopperMatmulParam.InitialTmaProof
import Kernels.HopperMatmulParam.LoopArithmeticProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem signed_tile_coordinate (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slice : Nat) (bound : slice<p.slices.toNat) :
    (BitVec.ofNat 32 (16*slice)).toInt=16*(slice:Int) := by
  have coordinateBound:=pre.coordinateRange
  change 16*p.slices.toNat≤2^31 at coordinateBound
  have small : 16*slice<2^32:=by omega
  have natural : (BitVec.ofNat 32 (16*slice)).toNat=16*slice:=Nat.mod_eq_of_lt small
  have positiveHalf : 2*(BitVec.ofNat 32 (16*slice)).toNat<2^32:=by rw [natural];omega
  rw [BitVec.toInt_eq_toNat_of_lt positiveHalf,natural]
  push_cast
  rfl

theorem initial_tma_coordinates (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (stage role : Fin 2) :
    (state.operand (geometry p) thread (initialTmaSpec stage role).x >>= MachineState.bits 32)=
      .ok (BitVec.ofNat 32 (16*stage.val)) ∧
    (state.operand (geometry p) thread (initialTmaSpec stage role).y >>= MachineState.bits 32)=.ok 0 ∧
    state.memoryPointer (geometry p) thread (initialTmaSpec stage role).destination=
      .ok (BitVec.ofNat 64 (tileOffset stage role)) := by
  simp [initialTmaSpec,MachineState.operand,MachineState.bits,MachineState.memoryPointer,
    MachineState.pointerBits,bind,pure,Except.bind,Except.pure]

theorem refill_x_word (counter tripCount : BitVec 32)
    (range : tripCount.toNat≤2^27) (before : counter.toNat<tripCount.toNat) :
    refillX counter=BitVec.ofNat 32 (16*(counter.toNat+2)) := by
  apply BitVec.eq_of_toNat_eq
  have shift : refillX counter=(refillCounter counter <<< 4):=by simp [refillX,integerShift]
  rw [shift,BitVec.toNat_shiftLeft,refill_counter_nat counter tripCount range before]
  simp [BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mul_comm]

theorem active_refill_x_register (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (active : (refillFlag counter tripCount && producer)=true) :
    (refillDispatch counter tripCount producer state).registers 10=some (.bits 32 (refillX counter)) := by
  cases flag : refillFlag counter tripCount <;> cases producing : producer <;>
    simp_all [refillDispatch,refillCoordinate,MachineState.write,PTX.put]

theorem refill_tma_coordinates (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (role : Fin 2) (coordinate : BitVec 32)
    (register : state.registers 10=some (.bits 32 coordinate)) :
    (state.operand (geometry p) thread (refillTmaSpec role).x >>= MachineState.bits 32)=.ok coordinate ∧
    (state.operand (geometry p) thread (refillTmaSpec role).y >>= MachineState.bits 32)=.ok 0 := by
  simp [refillTmaSpec,MachineState.operand,MachineState.bits,register,bind,pure,Except.bind,Except.pure]

#print axioms signed_tile_coordinate
#print axioms initial_tma_coordinates
#print axioms refill_x_word
#print axioms active_refill_x_register
#print axioms refill_tma_coordinates
end HopperMatmulParam
