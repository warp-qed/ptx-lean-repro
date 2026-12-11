import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.MmaFragmentSpecification

/-- Literal piecewise row/column formulas from PTX9.4 §9.7.16.5.8.
Only the supported dense f16/bf16 m16n8k16 input and f32 accumulator layout
is described. Element indices enumerate low-to-high packed scalar values. -/
def aPosition (lane : Fin 32) (element : Fin 8) : MatrixPosition 16 16 :=
  { row:=⟨lane.val/4+(if element.val<2 ∨ (4≤element.val ∧ element.val<6) then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩
    column:=⟨2*(lane.val%4)+element.val%2+(if element.val<4 then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩ }

def bPosition (lane : Fin 32) (element : Fin 4) : MatrixPosition 16 8 :=
  { row:=⟨2*(lane.val%4)+element.val%2+(if element.val<2 then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩
    column:=⟨lane.val/4,by have :=lane.isLt;omega⟩ }

def cPosition (lane : Fin 32) (element : Fin 4) : MatrixPosition 16 8 :=
  { row:=⟨lane.val/4+(if element.val<2 then 0 else 8),by
      have :=lane.isLt
      split <;> omega⟩
    column:=⟨2*(lane.val%4)+element.val%2,by have :=lane.isLt;omega⟩ }

/-- Complete finite shape comparisons checked by the Lean kernel,with no
native evaluator or external solver. Existing cover/inverse proofs are reused. -/
theorem a_correspondence : ∀ (lane : Fin 32) (element : Fin 8),
    mma16816A lane element=aPosition lane element := by decide

theorem b_correspondence : ∀ (lane : Fin 32) (element : Fin 4),
    mma16816B lane element=bPosition lane element := by decide

theorem c_correspondence : ∀ (lane : Fin 32) (element : Fin 4),
    mma16816C lane element=cPosition lane element := by decide

/-- The actual expected-value definition gathers the matrices at the ISA's
piecewise fragment coordinates. Fragment premises describe actual inputs;
they are not new Kernel Pre clauses or assumptions about the result Oracle. -/
theorem expected_is_isa_product (members : Fin 32 → Mma16816Record)
    (a : Fin 16 → Fin 16 → ℝ) (b c : Fin 16 → Fin 8 → ℝ)
    (ha : ∀ lane element,(members lane).a element=
      a (aPosition lane element).row (aPosition lane element).column)
    (hb : ∀ lane element,(members lane).b element=
      b (bPosition lane element).row (bPosition lane element).column)
    (hc : ∀ lane element,(members lane).accumulator element=
      c (cPosition lane element).row (cPosition lane element).column)
    (lane : Fin 32) (element : Fin 4) :
    mma16816Expected members lane element=
      realFinSum 16 (fun k=>a (cPosition lane element).row k*b k (cPosition lane element).column)+
        c (cPosition lane element).row (cPosition lane element).column := by
  have left : ∀ lane element,(members lane).a element=
      a (mma16816A lane element).row (mma16816A lane element).column := by
    simpa only [a_correspondence] using ha
  have right : ∀ lane element,(members lane).b element=
      b (mma16816B lane element).row (mma16816B lane element).column := by
    simpa only [b_correspondence] using hb
  have accumulator : ∀ lane element,(members lane).accumulator element=
      c (mma16816C lane element).row (mma16816C lane element).column := by
    simpa only [c_correspondence] using hc
  simpa only [c_correspondence] using mma16816Expected_is_product members a b c left right accumulator lane element

/-- The original protocol retains the real matched warp before providing its
synchronous result. No memorySW or stronger floating precision is added. -/
theorem protocol_isa_result (g : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : Mma16816Matching) (rules : g.Mma16816Protocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (group : Mma16816Group)
    (found : g.mma16816? id=some (point,record))
    (valid : g.validMma16816Group matching id point record group)
    (a : Fin 16 → Fin 16 → ℝ) (b c : Fin 16 → Fin 8 → ℝ)
    (ha : ∀ lane element,(group.record lane).a element=
      a (aPosition lane element).row (aPosition lane element).column)
    (hb : ∀ lane element,(group.record lane).b element=
      b (bPosition lane element).row (bPosition lane element).column)
    (hc : ∀ lane element,(group.record lane).accumulator element=
      c (cPosition lane element).row (cPosition lane element).column)
    (element : Fin 4) :
    record.result element=realFinSum 16 (fun k=>a (cPosition point.thread.lane element).row k*
      b k (cPosition point.thread.lane element).column)+
        c (cPosition point.thread.lane element).row (cPosition point.thread.lane element).column :=
  (rules.result id point record group found valid element).trans
    (expected_is_isa_product group.record a b c ha hb hc point.thread.lane element)

#print axioms a_correspondence
#print axioms b_correspondence
#print axioms c_correspondence
#print axioms expected_is_isa_product
#print axioms protocol_isa_result
end PTX.Model.MmaFragmentSpecification
