import Kernels.AmpereTiledMatmul.WitnessEntryProof
import Kernels.AmpereTiledMatmul.PartialProductProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The unchanged original launch specification, plus one actual active thread.
No consistency, completeness, noMixed or expected-oracle hypothesis. -/
structure ActiveInput (p : Params) where
  initial : InitialMemory
  a : Matrix p.m.toNat p.k.toNat
  b : Matrix p.k.toNat p.n.toNat
  pre : Pre p initial a b
  thread : ThreadCoord (geometry p)
  active : tileInactive p thread p.m p.n=false

/-- A constructive choice for one 26-query iteration of the ACTUAL interpreter.
Its memory and collective obligations are proved separately; this definition
does not assert that the chosen execution is consistent. -/
noncomputable def cycleAnswer (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (query : Fin 26) : OracleValue :=
  let lane:=((geometry p).threadId c.thread).lane
  if query.val=0 then .bytes 16 (fun i=>c.initial ⟨0,aCopyByteOffset p c.thread slice.val i⟩)
  else if query.val=1 then .bytes 8 (fun i=>c.initial ⟨1,bCopyByteOffset p c.thread slice.val i⟩)
  else if query.val=2 then .permutation 8 (EventOrder.identity 8)
  else if packedA : 3≤query.val ∧ query.val<7 then
    let matrix : Fin 4:=⟨query.val-3,by omega⟩
    .scalar (.packedReal .f16 2 (fun half=>
      let element : Fin 8:=⟨2*matrix.val+half.val,by omega⟩
      let point:=mma16816A lane element
      aInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt point.row point.column))
  else if addressA : 7≤query.val ∧ query.val<15 then
    let component : Fin 8:=⟨query.val-7,by omega⟩
    let selection:=ldMatrixSelection .four false lane
      ⟨component.val/2,by change component.val/2<4;omega⟩ ⟨component.val%2,by omega⟩
    .scalar (.bits 64 ((sharedARow p (warpPeer p c.thread selection.addressLane)).setWidth 64))
  else if query.val=15 then .permutation 4 (EventOrder.identity 4)
  else if packedB : 16≤query.val ∧ query.val<18 then
    let matrix : Fin 2:=⟨query.val-16,by omega⟩
    .scalar (.packedReal .f16 2 (fun half=>
      let element : Fin 4:=⟨2*matrix.val+half.val,by omega⟩
      let point:=mma16816B lane element
      bInputTile p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt point.row point.column))
  else if addressB : 18≤query.val ∧ query.val<22 then
    let component : Fin 4:=⟨query.val-18,by omega⟩
    let selection:=ldMatrixSelection .two false lane
      ⟨component.val/2,by change component.val/2<2;omega⟩ ⟨component.val%2,by omega⟩
    .scalar (.bits 64 ((sharedBRow p (warpPeer p c.thread selection.addressLane)).setWidth 64))
  else
    let element : Fin 4:=⟨query.val-22,by omega⟩
    .scalar (.real .f32 (partialProduct p c.initial c.a c.b c.pre c.thread c.active
      (slice.val+1) element))

/-- Query numbering is local to this particular witness, never a model axiom. -/
noncomputable def chosenOracle (p : Params) (c : ActiveInput p) (tail : Oracle) : Oracle :=
  fun query=>
    if within : query/26<p.k.toNat/16 then
      cycleAnswer p c ⟨query/26,within⟩ ⟨query%26,Nat.mod_lt _ (by decide)⟩
    else tail query

theorem chosen_cycle (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (query : Fin 26) :
    chosenOracle p c tail (26*slice.val+query.val)=cycleAnswer p c slice query := by
  have queryBound:=query.isLt
  have quotient : (26*slice.val+query.val)/26=slice.val:=by omega
  have remainder : (26*slice.val+query.val)%26=query.val:=by omega
  simp only [chosenOracle,quotient,remainder,slice.isLt,↓reduceDIte]

#print axioms chosen_cycle
end AmpereTiledMatmul.Witness
