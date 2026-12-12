import Common.PTX.Base.Layouts.WgmmaMatrices

namespace PTX.Model.WgmmaFragmentSpecification

/-- Piecewise scalar coordinate expression for the represented dense
m64nNk16 half/BF16 input and f32 accumulator forms. Lane is warpgroup-relative.
This compares coordinates, not floating precision or hardware execution. -/
def cPosition (n : WgmmaN) (lane : Fin 128) (element : Fin n.accumulators) :
    MatrixPosition 64 n.columns :=
  { row := ⟨16*(lane.val/32)+(lane.val%32)/4+(if element.val%4<2 then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩
    column := ⟨8*(element.val/4)+2*(lane.val%4)+element.val%2,by
      have :=element.isLt
      simp only [WgmmaN.accumulators] at this
      unfold WgmmaN.columns
      omega⟩ }

/-- Eight low-to-high scalar inputs in the four packed A registers.
Shared A uses the same logical matrix coordinates; physical addresses are
bound by the separate descriptor/source-read protocol. -/
def aPosition (lane : Fin 128) (element : Fin 8) : MatrixPosition 64 16 :=
  { row := ⟨16*(lane.val/32)+(lane.val%32)/4+(if element.val<2 ∨ 4≤element.val ∧ element.val<6 then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩
    column := ⟨2*(lane.val%4)+element.val%2+(if element.val<4 then 0 else 8),by
      have :=element.isLt
      split <;> omega⟩ }

theorem c_correspondence (n : WgmmaN) (lane : Fin 128) (element : Fin n.accumulators) :
    wgmma64C n lane element=cPosition n lane element := by
  apply congrArg₂ MatrixPosition.mk
  · apply Fin.ext
    dsimp [wgmma64C,wgmmaFragmentRow,cPosition]
    split <;> omega
  · apply Fin.ext
    dsimp [wgmma64C,wgmmaFragmentColumn,cPosition]
    omega

/-- Finite comparison of the fixed A shape, using only the Lean kernel. -/
theorem a_correspondence : ∀ (lane : Fin 128) (element : Fin 8),
    wgmma64A lane element=aPosition lane element := by decide

/-- B is in shared memory. Its existing logical read partition is retained;
this does not label the partition as a hardware register layout. -/
theorem expected_is_coordinate_product {n : WgmmaN}
    (members : Fin 128 → WgmmaIssueRecord n)
    (a : Fin 64 → Fin 16 → ℝ) (b : Fin 16 → Fin n.columns → ℝ)
    (c : Fin 64 → Fin n.columns → ℝ)
    (ha : ∀ lane element,(members lane).a element=
      a (aPosition lane element).row (aPosition lane element).column)
    (hb : ∀ lane piece,(members lane).b piece=
      b (wgmma64B n lane piece).row (wgmma64B n lane piece).column)
    (hc : ∀ lane element,(members lane).accumulator element=
      c (cPosition n lane element).row (cPosition n lane element).column)
    (lane : Fin 128) (element : Fin n.accumulators) :
    wgmma64Expected members lane element=
      realFinSum 16 (fun k =>
        (if (members lane).negateA then -a (cPosition n lane element).row k else a (cPosition n lane element).row k)*
        (if (members lane).negateB then -b k (cPosition n lane element).column else b k (cPosition n lane element).column))+
      (if (members lane).accumulate then
        c (cPosition n lane element).row (cPosition n lane element).column else 0) := by
  have left : ∀ lane element,(members lane).a element=
      a (wgmma64A lane element).row (wgmma64A lane element).column := by
    simpa only [a_correspondence] using ha
  have accumulator : ∀ lane element,(members lane).accumulator element=
      c (wgmma64C n lane element).row (wgmma64C n lane element).column := by
    simpa only [c_correspondence] using hc
  simpa only [c_correspondence,wgmmaSign] using
    wgmma64Expected_is_product members a b c left hb accumulator lane element

#print axioms c_correspondence
#print axioms a_correspondence
#print axioms expected_is_coordinate_product
end PTX.Model.WgmmaFragmentSpecification
