import Kernels.MoERouting.ActiveRunProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable def ActiveOutcome (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (n : BitVec 32) (leftPtr rightPtr outputPtr : BitVec 64) : Prop :=
    ∃ (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
      O 0=.scalar (.real .f32 left) ∧ O 1=.scalar (.real .f32 right) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (leftPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (rightPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (encodeInteger .w32 (routeWord left right)) 4=.ok write ∧
      20≤steps ∧ runState p profile thread O steps=
        exitResult p thread (outputResult p thread
          (outputPointer (decisionState p thread (runState p profile thread O 4) n
            leftPtr rightPtr left right read0 read1) outputPtr
              (BitVec.ofNat 64 ((indexWord p thread).toNat*4))) write)

noncomputable def InactiveOutcome (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) (n : BitVec 32) : Prop :=
  inactive p thread n=true ∧ 11≤steps ∧
    runState p profile thread O steps=
      exitResult p thread (afterGuard p thread (runState p profile thread O 4) n)

noncomputable def RawRunNormalForm (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) : Prop :=
  ∃ (leftPtr rightPtr outputPtr : BitVec 64) (n : BitVec 32),
    (parameterArguments p 0).value=.bits 64 leftPtr ∧ (parameterArguments p 1).value=.bits 64 rightPtr ∧
    (parameterArguments p 2).value=.bits 64 outputPtr ∧ (parameterArguments p 3).value=.bits 32 n ∧
    (InactiveOutcome p profile thread O steps n ∨
      (inactive p thread n=false ∧ ActiveOutcome p profile thread O steps n leftPtr rightPtr outputPtr))

/-- Classification of every completed actual interpreter run, before assuming
that parameter or score answers equal the mathematical input specification. -/
theorem complete_run_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    RawRunNormalForm p profile thread O steps := by
  obtain ⟨leftPtr,rightPtr,outputPtr,n,hl,hr,hout,hn,rleft,rright,routput,rn⟩:=
    complete_parameter_registers p profile thread O steps complete
  obtain ⟨guardN,guardOracle,guard⟩:=complete_guard_prefix p profile thread O steps complete
  have sameN : guardN=n := by
    have h : Scalar.bits 32 guardN=Scalar.bits 32 n :=
      guardOracle.symm.trans hn
    cases h
    rfl
  subst guardN
  refine ⟨leftPtr,rightPtr,outputPtr,n,hl,hr,hout,hn,?_⟩
  cases active : inactive p thread n with
  | true=>
    left
    exact ⟨active,complete_inactive_run_normal_form p profile thread O steps n complete guard active⟩
  | false=>
    right
    exact ⟨rfl,complete_active_run_normal_form p profile thread O steps n leftPtr rightPtr outputPtr
      complete rleft rright routput active guard⟩

#print axioms complete_run_normal_form
end MoERouting
