import Common.PTX.Semantics.WgmmaMachine
import Common.Proof.Execution.Memory.MemoryAccessRules
namespace PTX.Model.MachineState
private theorem read_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Successful shared operand reads carry the access made by the existing
address checker. This does not constrain their Oracle value or visibility. -/
theorem wgmmaSharedRead_actual_access
    (environment : MemoryEnvironment) (issuer : ThreadId) (oracle : Oracle) (query : Nat)
    (format : FloatFormat) (descriptor : WgmmaDescriptor) (transpose : Bool) (mn k : Nat)
    (access : MemoryAccess SymbolicByte) (value : ℝ)
    (success : wgmmaSharedRead environment issuer oracle query format descriptor transpose mn k=.ok (access,value)) :
    makeMemoryAccess environment issuer .sharedCTA
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k)
      ⟨format.bytes,format.bytes_positive,realBytes format value⟩ format.bytes=.ok access:=by
  unfold wgmmaSharedRead at success
  obtain ⟨got,answer,success⟩:=read_bind_success _ _ _ success
  obtain ⟨made,created,success⟩:=read_bind_success _ _ _ success
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at success
  rcases success with ⟨rfl,rfl⟩
  exact created
#print axioms wgmmaSharedRead_actual_access
end PTX.Model.MachineState
