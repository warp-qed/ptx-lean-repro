import Kernels.MoEExperts.CorrectnessProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def matrixImage (rows cols : Nat) (values : Fin rows → Fin cols → ℝ)
    (offset : Nat) (fallback : SymbolicByte) : SymbolicByte :=
  if inside : offset<4*(rows*cols) then
    have positive : 0<cols:=by
      have product : 0<rows*cols:=by omega
      exact Nat.pos_of_mul_pos_left product
    have element : offset/4<rows*cols:=by omega
    realBytes .f32 (values ⟨(offset/4)/cols,(Nat.div_lt_iff_lt_mul positive).mpr element⟩
      ⟨(offset/4)%cols,Nat.mod_lt _ positive⟩) ⟨offset%4,by change offset%4<4;omega⟩
  else fallback

theorem matrix_image_cell (rows cols : Nat) (values : Fin rows → Fin cols → ℝ)
    (r : Fin rows) (c : Fin cols) (byte : Fin 4) (fallback : SymbolicByte) :
    matrixImage rows cols values (4*(r.val*cols+c.val)+byte.val) fallback=realBytes .f32 (values r c) byte:=by
  have cell:=matrix_cell_lt r.isLt c.isLt
  have hb:=byte.isLt
  have inside : 4*(r.val*cols+c.val)+byte.val<4*(rows*cols):=by omega
  have divide : (4*(r.val*cols+c.val)+byte.val)/4=r.val*cols+c.val:=by omega
  have modulo : (4*(r.val*cols+c.val)+byte.val)%4=byte.val:=by omega
  have positive : 0<cols:=Nat.zero_lt_of_lt c.isLt
  have rowEq : (r.val*cols+c.val)/cols=r.val:=by
    rw [Nat.mul_comm r.val cols,Nat.mul_add_div positive,Nat.div_eq_of_lt c.isLt,Nat.add_zero]
  have colEq : (r.val*cols+c.val)%cols=c.val:=by simp [Nat.add_mod,Nat.mod_eq_of_lt c.isLt]
  simp [matrixImage,inside,divide,modulo,rowEq,colEq]
  rfl

noncomputable def initialFor (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) : InitialMemory:=fun byte=>
  if byte.allocation=3 then
    if inside : byte.offset<60 then parameterByte p ⟨byte.offset,inside⟩ else other byte
  else if byte.allocation=2 then
    if inside : byte.offset/4<p.arena.n.toNat then
      integerBytes 4 (BitVec.ofNat 32 (routes ⟨byte.offset/4,inside⟩).val) ⟨byte.offset%4,by omega⟩
    else other byte
  else if byte.allocation=4 then
    matrixImage p.arena.n.toNat p.arena.d.toNat inputs byte.offset (other byte)
  else if byte.allocation=5 then
    matrixImage p.arena.d.toNat p.arena.h.toNat (weights 0) byte.offset (other byte)
  else if byte.allocation=6 then
    matrixImage p.arena.d.toNat p.arena.h.toNat (weights 1) byte.offset (other byte)
  else other byte

theorem initialFor_parameters (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) (byte : Fin 60) :
    initialFor p routes inputs weights other ⟨3,byte.val⟩=parameterByte p byte:=by
  simp [initialFor,byte.isLt]

theorem initialFor_routes (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) (i : Fin p.arena.n.toNat) (byte : Fin 4) :
    initialFor p routes inputs weights other ⟨2,4*i.val+byte.val⟩=
      integerBytes 4 (BitVec.ofNat 32 (routes i).val) byte:=by
  have divide : (4*i.val+byte.val)/4=i.val:=by have hb:=byte.isLt;omega
  have modulo : (4*i.val+byte.val)%4=byte.val:=by have hb:=byte.isLt;omega
  simp [initialFor,divide,modulo,i.isLt]

theorem initialFor_inputs (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) (i : Fin p.arena.n.toNat) (k : Fin p.arena.d.toNat) (byte : Fin 4) :
    initialFor p routes inputs weights other ⟨4,4*(i.val*p.arena.d.toNat+k.val)+byte.val⟩=
      realBytes .f32 (inputs i k) byte:=by
  simp only [initialFor]
  simp only [reduceIte,Nat.reduceEqDiff]
  exact matrix_image_cell _ _ inputs i k byte _

theorem initialFor_weights (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (other : InitialMemory) (expert : Fin 2) (k : Fin p.arena.d.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    initialFor p routes inputs weights other ⟨5+expert.val,4*(k.val*p.arena.h.toNat+j.val)+byte.val⟩=
      realBytes .f32 (weights expert k j) byte:=by
  fin_cases expert <;> simp only [initialFor,reduceIte,Nat.reduceEqDiff,Nat.reduceAdd]
  all_goals exact matrix_image_cell p.arena.d.toNat p.arena.h.toNat _ k j byte _

def demoParams : Params :=
  ⟨⟨0,3,2,2,fun buffer=>BitVec.ofNat 64 (4096*(buffer.val+1))⟩,⟨0,13⟩,⟨1,1,2⟩,⟨4,4,1⟩⟩

theorem demo_pre_satisfiable
    (routes : Fin demoParams.arena.n.toNat → Fin 2)
    (inputs : Fin demoParams.arena.n.toNat → Fin demoParams.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin demoParams.arena.d.toNat → Fin demoParams.arena.h.toNat → ℝ) :
    Pre demoParams (initialFor demoParams routes inputs weights (fun _=>.bits 0)) routes inputs weights:=by
  constructor
  · constructor
    · intro buffer _;fin_cases buffer <;> decide
    · intro buffer;fin_cases buffer <;> decide
    · intro first last different
      fin_cases first <;> fin_cases last <;> first | exact False.elim (different rfl) | decide
  · rfl
  · simp [demoParams,geometry,LaunchGeometry.structuralValidity]
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · exact initialFor_parameters _ _ _ _ _
  · exact initialFor_routes _ _ _ _ _
  · exact initialFor_inputs _ _ _ _ _
  · exact initialFor_weights _ _ _ _ _

#print axioms matrix_image_cell
#print axioms initialFor_parameters
#print axioms initialFor_routes
#print axioms initialFor_inputs
#print axioms initialFor_weights
#print axioms demo_pre_satisfiable
end MoEExperts
