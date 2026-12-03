import Kernels.MoECombine.AddressArithmeticProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def initialFor (p : Params)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) : InitialMemory := fun byte=>
  if input : byte.allocation=7 ∨ byte.allocation=8 then
    if inside : byte.offset<4*elements p then
      have positive : 0<p.arena.h.toNat:=by
        have product : 0<p.arena.n.toNat*p.arena.h.toNat:=by
          change byte.offset<4*(p.arena.n.toNat*p.arena.h.toNat) at inside
          omega
        exact Nat.pos_of_mul_pos_left product
      have element : byte.offset/4<p.arena.n.toNat*p.arena.h.toNat:=by
        change byte.offset<4*(p.arena.n.toNat*p.arena.h.toNat) at inside
        omega
      let i : Fin p.arena.n.toNat:=⟨(byte.offset/4)/p.arena.h.toNat,
        (Nat.div_lt_iff_lt_mul positive).mpr element⟩
      let j : Fin p.arena.h.toNat:=⟨(byte.offset/4)%p.arena.h.toNat,Nat.mod_lt _ positive⟩
      realBytes .f32 (if byte.allocation=7 then first i j else second i j) ⟨byte.offset%4,by change byte.offset%4<4;omega⟩
    else other byte
  else if parameter : byte.allocation=3 then
    if inside : byte.offset<32 then parameterByte p ⟨byte.offset,inside⟩ else other byte
  else other byte

theorem initialFor_parameters (p : Params)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (other : InitialMemory)
    (byte : Fin 32) : initialFor p first second other ⟨3,byte.val⟩=parameterByte p byte := by
  simp [initialFor,byte.isLt]

theorem initialFor_inputs (p : Params)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (other : InitialMemory)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    initialFor p first second other ⟨7,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (first i j) byte ∧
    initialFor p first second other ⟨8,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (second i j) byte := by
  have hi : i.val*p.arena.h.toNat+j.val<elements p:=matrix_cell_lt i.isLt j.isLt
  have inside : 4*(i.val*p.arena.h.toNat+j.val)+byte.val<4*elements p:=by have hb:=byte.isLt;omega
  have divide : (4*(i.val*p.arena.h.toNat+j.val)+byte.val)/4=i.val*p.arena.h.toNat+j.val:=by have hb:=byte.isLt;omega
  have modulo : (4*(i.val*p.arena.h.toNat+j.val)+byte.val)%4=byte.val:=by have hb:=byte.isLt;omega
  have positive : 0<p.arena.h.toNat:=Nat.zero_lt_of_lt j.isLt
  have rowEq : (i.val*p.arena.h.toNat+j.val)/p.arena.h.toNat=i.val:=by
    rw [Nat.mul_comm i.val p.arena.h.toNat,Nat.mul_add_div positive,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have colEq : (i.val*p.arena.h.toNat+j.val)%p.arena.h.toNat=j.val:=by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  constructor <;> simp [initialFor,inside,divide,modulo,rowEq,colEq]
  all_goals rfl

def demoParams : Params :=
  ⟨⟨0,3,2,2,fun buffer=>BitVec.ofNat 64 (4096*(buffer.val+1))⟩,⟨0,12⟩,⟨1,1,1⟩,⟨4,4,1⟩⟩

theorem demo_pre_satisfiable
    (first second : Fin demoParams.arena.n.toNat → Fin demoParams.arena.h.toNat → ℝ) :
    Pre demoParams (initialFor demoParams first second (fun _=>.bits 0)) first second := by
  constructor
  · constructor
    · intro buffer _;fin_cases buffer <;> decide
    · intro buffer;fin_cases buffer <;> decide
    · intro first last different
      fin_cases first <;> fin_cases last <;>
        first | exact False.elim (different rfl) | decide
  · rfl
  · simp [demoParams,geometry,LaunchGeometry.structuralValidity]
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · exact initialFor_parameters _ _ _ _
  · intro i j byte;exact (initialFor_inputs _ _ _ _ i j byte).1
  · intro i j byte;exact (initialFor_inputs _ _ _ _ i j byte).2

#print axioms initialFor_parameters
#print axioms initialFor_inputs
#print axioms demo_pre_satisfiable
end MoECombine
