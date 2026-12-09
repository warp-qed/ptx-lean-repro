import Common.PTX.Base.Layouts.MmaFragments

namespace PTX.Model
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- N is an ISA shape choice 8,16,...,256; this is not a kernel launch bound. -/
abbrev WgmmaN := Fin 32
def WgmmaN.columns (n : WgmmaN) : Nat := 8 * (n.val + 1)
def WgmmaN.accumulators (n : WgmmaN) : Nat := 4 * (n.val + 1)

def wgmmaFragmentRow (thread element : Nat) : Nat :=
  16 * (thread / 32) + (thread % 32) / 4 + 8 * ((element / 2) % 2)

def wgmmaFragmentColumn (thread element : Nat) : Nat :=
  2 * (thread % 4) + element % 2 + 8 * (element / 4)

def wgmmaOwnerThread (row column : Nat) : Nat :=
  32 * (row / 16) + 4 * (row % 8) + (column % 8) / 2

def wgmmaOwnerElement (row column : Nat) : Nat :=
  4 * (column / 8) + 2 * ((row / 8) % 2) + column % 2

/-- Exhaustive Lean-kernel reduction over ISA maxima, not native_decide.
The shape-independent inverse is reused for every allowed N. -/
theorem wgmma_fragment_owner_inverse :
    ∀ thread element : Fin 128,
      wgmmaOwnerThread (wgmmaFragmentRow thread.val element.val)
          (wgmmaFragmentColumn thread.val element.val) = thread.val ∧
      wgmmaOwnerElement (wgmmaFragmentRow thread.val element.val)
          (wgmmaFragmentColumn thread.val element.val) = element.val := by decide

theorem wgmma_fragment_position_inverse :
    ∀ (row : Fin 64) (column : Fin 256),
      wgmmaFragmentRow (wgmmaOwnerThread row.val column.val)
          (wgmmaOwnerElement row.val column.val) = row.val ∧
      wgmmaFragmentColumn (wgmmaOwnerThread row.val column.val)
          (wgmmaOwnerElement row.val column.val) = column.val := by decide

/-- Scalar accumulator elements low-to-high, PTX 9.4 Figure 152.
For f32 there are N/2 registers; f16 packs these scalars in N/4 words. -/
def wgmma64C (n : WgmmaN) (thread : Fin 128)
    (element : Fin n.accumulators) : MatrixPosition 64 n.columns :=
  { row := ⟨wgmmaFragmentRow thread.val element.val, by
      unfold wgmmaFragmentRow
      omega⟩
    column := ⟨wgmmaFragmentColumn thread.val element.val, by
      have h := element.isLt
      simp only [WgmmaN.accumulators] at h
      unfold wgmmaFragmentColumn WgmmaN.columns
      omega⟩ }

def wgmma64COwner (n : WgmmaN) (row : Fin 64) (column : Fin n.columns) :
    Fin 128 × Fin n.accumulators :=
  (⟨wgmmaOwnerThread row.val column.val, by unfold wgmmaOwnerThread; omega⟩,
   ⟨wgmmaOwnerElement row.val column.val, by
     have h := column.isLt
     simp only [WgmmaN.columns] at h
     unfold wgmmaOwnerElement WgmmaN.accumulators
     omega⟩)

theorem wgmma64C_covers (n : WgmmaN) (row : Fin 64) (column : Fin n.columns) :
    wgmma64C n (wgmma64COwner n row column).1 (wgmma64COwner n row column).2 =
      ⟨row, column⟩ := by
  have hbound : column.val < 256 := by
    have hc := column.isLt
    have hn := n.isLt
    simp only [WgmmaN.columns] at hc
    omega
  have h := wgmma_fragment_position_inverse row ⟨column.val, hbound⟩
  apply congrArg₂ MatrixPosition.mk
  · exact Fin.ext h.1
  · exact Fin.ext h.2

theorem wgmma64C_owner_unique (n : WgmmaN) (thread : Fin 128)
    (element : Fin n.accumulators) :
    wgmma64COwner n (wgmma64C n thread element).row (wgmma64C n thread element).column =
      (thread, element) := by
  have hbound : element.val < 128 := by
    have he := element.isLt
    have hn := n.isLt
    simp only [WgmmaN.accumulators] at he
    omega
  have h := wgmma_fragment_owner_inverse thread ⟨element.val, hbound⟩
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- A's eight f16/bf16 elements have the same scalar coordinate layout as the
N=16 accumulator (Figure 151 vs Figure 152). No numerical type equivalence is
asserted: only the coordinate permutation is shared. -/
def wgmma64A (thread : Fin 128) (element : Fin 8) : MatrixPosition 64 16 :=
  wgmma64C ⟨1, by decide⟩ thread element

def wgmma64AOwner (row : Fin 64) (column : Fin 16) : Fin 128 × Fin 8 :=
  wgmma64COwner ⟨1, by decide⟩ row column

theorem wgmma64A_covers (row : Fin 64) (column : Fin 16) :
    wgmma64A (wgmma64AOwner row column).1 (wgmma64AOwner row column).2 =
      ⟨row, column⟩ :=
  wgmma64C_covers ⟨1, by decide⟩ row column

theorem wgmma64A_owner_unique (thread : Fin 128) (element : Fin 8) :
    wgmma64AOwner (wgmma64A thread element).row (wgmma64A thread element).column =
      (thread, element) :=
  wgmma64C_owner_unique ⟨1, by decide⟩ thread element

end PTX.Model
