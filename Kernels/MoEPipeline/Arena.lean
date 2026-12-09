import Common.Proof
namespace MoEPipeline
open PTX.Model

/-- Pipeline-local allocation table, shared by three actual launches. Index 3
in PhysicalByte allocation space remains reserved for each launch's private ABI.
These definitions alone are not a proof of any PTX entry or pipeline closure. -/
abbrev Buffer := Fin 9
def score0 : Buffer := 0
def score1 : Buffer := 1
def route : Buffer := 2
def tokens : Buffer := 3
def weight0 : Buffer := 4
def weight1 : Buffer := 5
def expert0 : Buffer := 6
def expert1 : Buffer := 7
def output : Buffer := 8

def allocation (buffer : Buffer) : Nat :=
  if buffer.val<3 then buffer.val else buffer.val+1
theorem allocation_injective : Function.Injective allocation := by
  intro first last same
  apply Fin.ext
  unfold allocation at same
  split at same <;> split at same <;> omega
theorem allocation_not_parameter (buffer : Buffer) : allocation buffer≠3 := by
  unfold allocation
  split <;> omega

structure Arena where
  device : Nat
  n : BitVec 32
  d : BitVec 32
  h : BitVec 32
  pointer : Buffer → BitVec 64

def Arena.byteLength (arena : Arena) (buffer : Buffer) : Nat :=
  match buffer.val with
  | 0 | 1 | 2=>4*arena.n.toNat
  | 3=>4*arena.n.toNat*arena.d.toNat
  | 4 | 5=>4*arena.d.toNat*arena.h.toNat
  | _=>4*arena.n.toNat*arena.h.toNat

structure Arena.Valid (arena : Arena) : Prop where
  aligned : ∀ buffer,0<arena.byteLength buffer → (arena.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(arena.pointer buffer).toNat+arena.byteLength buffer≤2^64
  disjoint : ∀ first last,first≠last →
    arena.byteLength first=0 ∨ arena.byteLength last=0 ∨
    (arena.pointer first).toNat+arena.byteLength first≤(arena.pointer last).toNat ∨
    (arena.pointer last).toNat+arena.byteLength last≤(arena.pointer first).toNat

def Arena.lookupBuffer (arena : Arena) (offset : Nat) (buffer : Buffer) : Option PhysicalByte :=
  if (arena.pointer buffer).toNat≤offset ∧ offset<(arena.pointer buffer).toNat+arena.byteLength buffer
  then some ⟨allocation buffer,offset-(arena.pointer buffer).toNat⟩ else none

def Arena.locate (arena : Arena) (offset : Nat) : Option PhysicalByte :=
  (List.finRange 9).findSome? (arena.lookupBuffer offset)

def Arena.globalLayout (arena : Arena) : Layout := fun address=>
  match address.space with
  | .global device=>if device=arena.device then arena.locate address.offset.toNat else none
  | _=>none

private theorem find_unique {α β : Type} [DecidableEq α] (items : List α)
    (f : α → Option β) (selected : α) (value : β)
    (member : selected∈items) (hit : f selected=some value)
    (other : ∀ item∈items,item≠selected → f item=none) :
    items.findSome? f=some value := by
  induction items with
  | nil=>simp at member
  | cons head tail ih=>
    by_cases same : head=selected
    · subst head
      simp [List.findSome?_cons,hit]
    · have none:=other head (by simp) same
      have inside : selected∈tail := by simpa [same,Ne.symm same] using member
      simp only [List.findSome?_cons,none]
      exact ih inside (fun item mem ne=>other item (by simp [mem]) ne)

theorem Arena.other_buffer_outside (arena : Arena) (valid : arena.Valid)
    (first last : Buffer) (different : first≠last)
    (delta : Nat) (bound : delta<arena.byteLength last) :
    ¬((arena.pointer first).toNat≤(arena.pointer last).toNat+delta ∧
      (arena.pointer last).toNat+delta<(arena.pointer first).toNat+arena.byteLength first) := by
  rcases valid.disjoint first last different with emptyFirst | emptyLast | before | after <;> omega

theorem Arena.locate_buffer_byte (arena : Arena) (valid : arena.Valid)
    (buffer : Buffer) (delta : Nat) (bound : delta<arena.byteLength buffer) :
    arena.locate ((arena.pointer buffer).toNat+delta)=some ⟨allocation buffer,delta⟩ := by
  apply find_unique (List.finRange 9) (arena.lookupBuffer _) buffer _
  · simp
  · simp [Arena.lookupBuffer]
    omega
  · intro other _ different
    have outside:=arena.other_buffer_outside valid other buffer different delta bound
    simp [Arena.lookupBuffer,outside]

theorem Arena.layout_buffer_byte (arena : Arena) (valid : arena.Valid)
    (buffer : Buffer) (delta : Nat) (bound : delta<arena.byteLength buffer) :
    arena.globalLayout ⟨.global arena.device,BitVec.ofNat 64 ((arena.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have noWrap:=valid.noWrap buffer
  have below : (arena.pointer buffer).toNat+delta<2^64 := by omega
  have mod : ((arena.pointer buffer).toNat+delta)%18446744073709551616=(arena.pointer buffer).toNat+delta := Nat.mod_eq_of_lt below
  simpa [Arena.globalLayout,BitVec.toNat_ofNat,mod] using
    arena.locate_buffer_byte valid buffer delta bound

theorem Arena.locate_sound (arena : Arena) (offset : Nat) (byte : PhysicalByte)
    (resolved : arena.locate offset=some byte) :
    ∃ buffer : Buffer,(arena.pointer buffer).toNat≤offset ∧
      offset<(arena.pointer buffer).toNat+arena.byteLength buffer ∧
      byte=⟨allocation buffer,offset-(arena.pointer buffer).toNat⟩ := by
  obtain ⟨before,buffer,after,eq,hit,none⟩:=List.findSome?_eq_some_iff.mp resolved
  unfold Arena.lookupBuffer at hit
  split at hit
  · rename_i inside
    exact ⟨buffer,inside.1,inside.2,(Option.some.inj hit).symm⟩
  · cases hit

theorem Arena.global_not_parameter (arena : Arena) (device : Nat) (offset : BitVec 64)
    (byte : PhysicalByte) (resolved : arena.globalLayout ⟨.global device,offset⟩=some byte) :
    byte.allocation≠3 := by
  simp only [Arena.globalLayout] at resolved
  split at resolved
  · obtain ⟨buffer,_,_,eq⟩:=arena.locate_sound offset.toNat byte resolved
    rw [eq]
    exact allocation_not_parameter buffer
  · cases resolved

noncomputable def dot (D H : Nat) (input : Fin D → ℝ)
    (weight : Fin D → Fin H → ℝ) (column : Fin H) : ℝ :=
  ∑ k : Fin D,input k*weight k column
noncomputable def expertValue (D H : Nat) (selected expert : Fin 2)
    (input : Fin D → ℝ) (weights : Fin 2 → Fin D → Fin H → ℝ) (column : Fin H) : ℝ :=
  if expert=selected then dot D H input (weights expert) column else 0
noncomputable def combineValue (D H : Nat) (selected : Fin 2)
    (input : Fin D → ℝ) (weights : Fin 2 → Fin D → Fin H → ℝ) (column : Fin H) : ℝ :=
  expertValue D H selected 0 input weights column+expertValue D H selected 1 input weights column

theorem combine_selected_linear (D H : Nat) (selected : Fin 2)
    (input : Fin D → ℝ) (weights : Fin 2 → Fin D → Fin H → ℝ) (column : Fin H) :
    combineValue D H selected input weights column=dot D H input (weights selected) column := by
  fin_cases selected <;> simp [combineValue,expertValue]

#print axioms allocation_injective
#print axioms allocation_not_parameter
#print axioms Arena.other_buffer_outside
#print axioms Arena.locate_buffer_byte
#print axioms Arena.layout_buffer_byte
#print axioms Arena.locate_sound
#print axioms Arena.global_not_parameter
#print axioms combine_selected_linear
end MoEPipeline
