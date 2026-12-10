import Frontend.NativeMemoryRules
import Common.Proof.Values.ContiguousArrayRules
import Common.Proof.Execution.Trace.UniformEventLookupRules

namespace PTX.Model.Source
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Actual consecutive native binary words. The format specifies only the
host input encoding; it does not change the paper's arithmetic abstraction. -/
def nativeFloatArrayBytes (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) : List (BitVec 8) :=
  (List.finRange count).flatMap fun i=>List.ofFn (bitBytes format.bytes (words i))

theorem nativeFloatArrayBytes_length (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) :
    (nativeFloatArrayBytes format count words).length=format.bytes*count :=
  finRange_flatMap_uniform_length count format.bytes _ (fun _=>List.length_ofFn)

theorem nativeFloatArrayBytes_slice (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) (i : Fin count) :
    nativeParameterSlice (nativeFloatArrayBytes format count words)
      (format.bytes*i.val) format.bytes=.ok (List.ofFn (bitBytes format.bytes (words i))) := by
  have extent : format.bytes*i.val+format.bytes≤
      (nativeFloatArrayBytes format count words).length := by
    rw [nativeFloatArrayBytes_length]
    have inside : i.val+1≤count := by omega
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left format.bytes inside
  rw [nativeParameterSlice,ite_eq_left extent]
  exact congrArg Except.ok (finRange_flatMap_uniform_slice count format.bytes
    (fun i=>List.ofFn (bitBytes format.bytes (words i))) (fun _=>List.length_ofFn) i)

/-- Every array element is normalized from its own actual native bytes.
Values are tied to decodeFinite, rather than supplied as Oracle answers. -/
theorem nativeFloatArrayElement_normalized (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) (values : Fin count → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite format (words i)=some (values i))
    (i : Fin count) :
    nativeFloatParameterWrites (nativeFloatArrayBytes format count words) format
      (format.bytes*i.val)=.ok ((List.finRange format.bytes).map fun j=>
        (format.bytes*i.val+j.val,realBytes format (values i : ℝ) j)) := by
  apply nativeFloatParameterWrites_of_slice (format:=format) (bytes:=bitBytes format.bytes (words i))
    (value:=values i) (slice:=nativeFloatArrayBytes_slice format count words i)
  simpa only [EntryParameters.assembleLittleEndian_bitBytes] using decoded i

private theorem mapM_of_pointwise {α β : Type} (items : List α)
    (action : α → Except String β) (values : α → β)
    (checked : ∀ item∈items,action item=.ok (values item)) :
    items.mapM action=.ok (items.map values) := by
  induction items with
  | nil=>rfl
  | cons first rest ih=>
    have head:=checked first (by simp)
    have tail:=ih (fun item member=>checked item (by simp [member]))
    simp only [List.mapM_cons,List.map_cons,head,tail,bind,Except.bind,pure,Except.pure]

def nativeFloatArrayPatches (format : FloatFormat) (count : Nat) (values : Fin count → ℚ) :
    List (List (Nat × SymbolicByte)) :=
  (List.finRange count).map fun i=>(List.finRange format.bytes).map fun j=>
    (format.bytes*i.val+j.val,realBytes format (values i : ℝ) j)

theorem nativeFloatArrayPatches_keys (format : FloatFormat) (count : Nat)
    (values : Fin count → ℚ) :
    ((nativeFloatArrayPatches format count values).flatten.map Prod.fst)=
      List.range (format.bytes*count) := by
  change (((List.finRange count).flatMap fun i=>
    (List.finRange format.bytes).map fun j=>
      (format.bytes*i.val+j.val,realBytes format (values i : ℝ) j)).map Prod.fst)=_
  simp only [List.map_flatMap,List.map_map]
  exact finRange_flatMap_offsets count format.bytes

/-- A nonempty field normalizes every actual word in the supplied region.
The empty-array case uses no field, as required by the existing input adapter. -/
theorem nativeFloatArrayField_normalized (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) (values : Fin count → ℚ)
    (positive : 0<count)
    (decoded : ∀ i,NativeFloatInput.decodeFinite format (words i)=some (values i)) :
    nativeGlobalFieldWrites (nativeFloatArrayBytes format count words)
      ⟨0,format,count⟩=.ok (nativeFloatArrayPatches format count values).flatten := by
  have steps:=mapM_of_pointwise (List.finRange count)
    (fun i=>nativeFloatParameterWrites (nativeFloatArrayBytes format count words) format
      (0+i.val*format.bytes))
    (fun i=>(List.finRange format.bytes).map fun j=>
      (format.bytes*i.val+j.val,realBytes format (values i : ℝ) j))
    (by
      intro i _
      simpa only [Nat.zero_add,Nat.mul_comm] using
        nativeFloatArrayElement_normalized format count words values decoded i)
  have rangeSteps : (List.range count).mapM
      (fun element=>nativeFloatParameterWrites (nativeFloatArrayBytes format count words)
        format (0+element*format.bytes))=
      .ok (nativeFloatArrayPatches format count values) := by
    rw [←finRange_values count,List.mapM_map]
    exact steps
  have extent : 0+count*format.bytes≤(nativeFloatArrayBytes format count words).length := by
    simpa only [nativeFloatArrayBytes_length,Nat.zero_add,Nat.mul_comm] using
      (Nat.le_refl (format.bytes*count))
  simp only [nativeGlobalFieldWrites,positive,extent,and_self,ite_true,
    rangeSteps,bind,Except.bind,pure,Except.pure]

def nativeFloatArrayBuffer (address : BitVec 64) (format : FloatFormat) (count : Nat)
    (words : Fin count → BitVec (8*format.bytes)) : NativeGlobalBuffer :=
  ⟨address,nativeFloatArrayBytes format count words,
    if count=0 then [] else [⟨0,format,count⟩]⟩

def nativeFloatArrayValues (format : FloatFormat) (count : Nat) (values : Fin count → ℚ) :
    List SymbolicByte :=
  (List.finRange count).flatMap fun i=>
    (List.finRange format.bytes).map (realBytes format (values i : ℝ))

theorem nativeFloatArrayValues_length (format : FloatFormat) (count : Nat)
    (values : Fin count → ℚ) :
    (nativeFloatArrayValues format count values).length=format.bytes*count :=
  finRange_flatMap_uniform_length count format.bytes _ (fun _=>by simp)

theorem nativeFloatArrayValues_at (format : FloatFormat) (count : Nat)
    (values : Fin count → ℚ) (i : Fin count) (j : Fin format.bytes) :
    (nativeFloatArrayValues format count values)[format.bytes*i.val+j.val]?=
      some (realBytes format (values i : ℝ) j) := by
  rw [nativeFloatArrayValues,flatMap_finRange_getElem?_of_uniform count format.bytes
    (fun i=>(List.finRange format.bytes).map (realBytes format (values i : ℝ)))
    (fun _=>by simp) i j.val j.isLt]
  simp

/-- The whole floating array is normalized from supplied bytes, including
the empty array. No expected output or memory-read Oracle is an input. -/
theorem nativeFloatArrayBuffer_normalized (address : BitVec 64) (format : FloatFormat)
    (count : Nat) (words : Fin count → BitVec (8*format.bytes)) (values : Fin count → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite format (words i)=some (values i)) :
    nativeGlobalBufferBytes (nativeFloatArrayBuffer address format count words)=
      .ok (nativeFloatArrayValues format count values) := by
  by_cases empty : count=0
  · subst count
    simp [nativeFloatArrayBuffer,nativeFloatArrayBytes,nativeFloatArrayValues,
      nativeGlobalBufferBytes,bind,Except.bind,pure,Except.pure]
  · have positive : 0<count := by omega
    have field:=nativeFloatArrayField_normalized format count words values positive decoded
    have checked : (nativeFloatArrayBuffer address format count words).fields.mapM
        (nativeGlobalFieldWrites (nativeFloatArrayBuffer address format count words).bytes)=
        .ok [(nativeFloatArrayPatches format count values).flatten] := by
      simp [nativeFloatArrayBuffer,empty,field,bind,Except.bind,pure,Except.pure]
    have distinct : ((nativeFloatArrayPatches format count values).flatten.map Prod.fst).Nodup := by
      rw [nativeFloatArrayPatches_keys]
      exact List.nodup_range
    have normalized:=nativeGlobalBufferBytes_of_groups
      (nativeFloatArrayBuffer address format count words)
      [(nativeFloatArrayPatches format count values).flatten] checked
      (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using distinct)
    let output := (nativeFloatArrayBytes format count words).mapIdx fun offset byte=>
      ((((nativeFloatArrayPatches format count values).flatten).find?
        (fun item=>item.1==offset)).map Prod.snd).getD (.bits byte)
    have length : output.length=format.bytes*count := by
      simp only [output,List.length_mapIdx,nativeFloatArrayBytes_length]
    have each (offset : Fin (format.bytes*count)) :
        output[offset.val]?=(nativeFloatArrayValues format count values)[offset.val]? := by
      let i : Fin count := ⟨offset.val/format.bytes,
        (Nat.div_lt_iff_lt_mul format.bytes_positive).mpr (by
          simpa only [Nat.mul_comm] using offset.isLt)⟩
      let j : Fin format.bytes := ⟨offset.val%format.bytes,Nat.mod_lt _ format.bytes_positive⟩
      have index : format.bytes*i.val+j.val=offset.val := by
        exact Nat.div_add_mod offset.val format.bytes
      have member : (offset.val,realBytes format (values i : ℝ) j)∈
          (nativeFloatArrayPatches format count values).flatten := by
        change (offset.val,realBytes format (values i : ℝ) j)∈
          (List.finRange count).flatMap (fun i=>(List.finRange format.bytes).map fun j=>
            (format.bytes*i.val+j.val,realBytes format (values i : ℝ) j))
        apply List.mem_flatMap.mpr
        refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,?_⟩⟩
        exact congrArg (fun key=>(key,realBytes format (values i : ℝ) j)) index
      have found:=find_native_input_write (nativeFloatArrayPatches format count values).flatten
        offset.val (realBytes format (values i : ℝ) j) distinct member
      rw [←index,nativeFloatArrayValues_at]
      have rawBound : offset.val<(nativeFloatArrayBytes format count words).length := by
        rw [nativeFloatArrayBytes_length]
        exact offset.isLt
      simp only [output,List.getElem?_mapIdx]
      rw [index,found]
      simp only [List.getElem?_eq_getElem rawBound,Option.map_some,Option.getD_some]
    have same : output=nativeFloatArrayValues format count values := by
      apply List.ext_getElem
      · rw [length,nativeFloatArrayValues_length]
      · intro offset first last
        have equal:=each ⟨offset,by simpa only [nativeFloatArrayValues_length] using last⟩
        rw [List.getElem?_eq_getElem first,List.getElem?_eq_getElem last] at equal
        exact Option.some.inj equal
    have converted : nativeGlobalBufferBytes (nativeFloatArrayBuffer address format count words)=
        .ok output := by
      simpa only [nativeFloatArrayBuffer,List.flatten_cons,List.flatten_nil,List.append_nil] using normalized
    exact converted.trans (congrArg Except.ok same)

#print axioms nativeFloatArrayBytes_slice
#print axioms nativeFloatArrayElement_normalized
end
end PTX.Model.Source
