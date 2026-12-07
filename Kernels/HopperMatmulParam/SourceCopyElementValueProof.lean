import Kernels.HopperMatmulParam.SourceCopyElementWitnessProof
import Kernels.HopperMatmulParam.TaggedSharedWriteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The original matrix entry assigned to one actual TMA element.
This is a proof-side specification, not a replacement read evaluator. -/
def copyMatrixValue (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (site : SourceCopySite) (bound : site.1 < p.slices.toNat)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1) : ℝ :=
  if role : site.2.1=0 then
    a ⟨element/16,by
      have limit : element < 1024 := by
        simp [role,roleTransferBytes] at inside
        omega
      omega⟩ (tileReductionIndex p site.1 bound ⟨element%16,Nat.mod_lt _ (by decide)⟩)
  else
    b (tileReductionIndex p site.1 bound ⟨element%16,Nat.mod_lt _ (by decide)⟩)
      ⟨element/16,by
        have one : site.2.1=1 := by
          apply Fin.ext
          have lt:=site.2.1.isLt
          have ne : site.2.1.val≠0 := fun zero=>role (Fin.ext zero)
          change site.2.1.val=1
          omega
        simp [one,roleTransferBytes] at inside
        omega⟩

theorem SourceCopyMatrixWrites.element_values
    {p : Params} {initial : InitialMemory}
    {a : Matrix 64 (inner p)} {b : Matrix (inner p) 8}
    {events : List (Event SymbolicByte)} {site : SourceCopySite}
    (writes : SourceCopyMatrixWrites p initial a b events site)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
      (size : access.footprint.size=2),
      payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
        .sharedCTA ((inputMap p site.2.1).sharedByte
          (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) element)
        payload payload.size=.ok access ∧
      (⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),
        .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,
          none,some access⟩⟩ : Event SymbolicByte)∈events ∧
      ∀ i : Fin access.footprint.size,
        access.payload i=realBytes .f16 (copyMatrixValue p a b site writes.bound element inside) (i.cast size) := by
  rcases site with ⟨tile,role,clock⟩
  fin_cases role
  · have bound : element < 1024 := by simp [roleTransferBytes] at inside;omega
    let row : Fin 64:=⟨element/16,by omega⟩
    let k : Fin 16:=⟨element%16,Nat.mod_lt _ (by decide)⟩
    have index : row.val*16+k.val=element := by dsimp only [row,k];omega
    obtain ⟨payload,access,size,two,made,member,values⟩:=writes.aWrites rfl row k
    refine ⟨payload,access,size,two,?_,?_,?_⟩
    · simpa [inputMap,index] using made
    · simpa only [index] using member
    · simpa [copyMatrixValue,row,k] using values
  · have bound : element < 128 := by simp [roleTransferBytes] at inside;omega
    let column : Fin 8:=⟨element/16,by omega⟩
    let k : Fin 16:=⟨element%16,Nat.mod_lt _ (by decide)⟩
    have index : column.val*16+k.val=element := by dsimp only [column,k];omega
    obtain ⟨payload,access,size,two,made,member,values⟩:=writes.bWrites rfl column k
    refine ⟨payload,access,size,two,?_,?_,?_⟩
    · simpa [inputMap,index] using made
    · simpa only [index] using member
    · simpa [copyMatrixValue,column,k] using values

#print axioms SourceCopyMatrixWrites.element_values
end HopperMatmulParam
