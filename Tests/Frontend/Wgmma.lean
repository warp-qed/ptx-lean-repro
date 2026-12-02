import Frontend.Wgmma

namespace PTX.Tests.WgmmaFrontend
open PTX.Model PTX.Model.Source

def env : OperandEnvironment :=
  ⟨[⟨"%d".toList,4,32⟩,⟨"%a".toList,4,32⟩,⟨"%da".toList,0,64⟩,
    ⟨"%db".toList,0,64⟩,⟨"%p".toList,0,1⟩],[]⟩
def d : PTX.Syntax.Operand :=
  .vector [.register "%d0",.register "%d1",.register "%d2",.register "%d3"]
def a : PTX.Syntax.Operand :=
  .vector [.register "%a0",.register "%a1",.register "%a2",.register "%a3"]
def opcode : String := "wgmma.mma_async.sync.aligned.m64n8k16.f32.f16.f16"

def registerFormCorrect : Prop :=
  match decodeWgmmaOpcode env opcode
    [d,a,.register "%db",.register "%p",.literal "1",.literal "-1",.literal "1"] with
  | .ok (.wgmma spec)=>
    spec.n.val=0 ∧ spec.format=.f16 ∧ spec.b=9 ∧ spec.negateA=false ∧
    spec.negateB=true ∧ spec.transposeB=true ∧
    (List.finRange spec.n.accumulators).map spec.destination=[0,1,2,3] ∧
    (match spec.scaleD with | .register r=>r=10 | _=>False) ∧
    (match spec.a with | .registers regs=>(List.finRange 4).map regs=[4,5,6,7] | _=>False)
  | _=>False

def sharedFormCorrect : Prop :=
  match decodeWgmmaOpcode env opcode
    [d,.register "%da",.register "%db",.literal "0",.literal "-1",.literal "1",.literal "1",.literal "0"] with
  | .ok (.wgmma spec)=>
    spec.n.val=0 ∧ spec.format=.f16 ∧ spec.b=9 ∧ spec.negateA=true ∧
    spec.negateB=false ∧ spec.transposeB=false ∧
    (match spec.scaleD with | .immediate (.predicate value)=>value=false | _=>False) ∧
    (match spec.a with | .shared r transpose=>r=8 ∧ transpose=true | _=>False)
  | _=>False

theorem register_scale_and_transpose_preserved : registerFormCorrect := by
  change ((0:Nat)=0 ∧ FloatFormat.f16=.f16 ∧ (9:Nat)=9 ∧ false=false ∧
    true=true ∧ true=true ∧ ([0,1,2,3]:List Nat)=[0,1,2,3] ∧
    (10:Nat)=10 ∧ ([4,5,6,7]:List Nat)=[4,5,6,7])
  decide
theorem shared_scale_and_transpose_preserved : sharedFormCorrect := by
  change ((0:Nat)=0 ∧ FloatFormat.f16=.f16 ∧ (9:Nat)=9 ∧ true=true ∧
    false=false ∧ false=false ∧ false=false ∧ ((8:Nat)=8 ∧ true=true))
  decide

theorem wait_bound_checked :
    decodeWgmmaOpcode env "wgmma.wait_group.sync.aligned" [.literal "7"]=
      .ok (.asyncWait ⟨.wgmma,7,.full⟩) ∧
    (decodeWgmmaOpcode env "wgmma.wait_group.sync.aligned" [.literal "8"]).toOption.isNone=true := by
  constructor <;> rfl

theorem missing_shared_transpose_rejected :
    (decodeWgmmaOpcode env opcode
      [d,.register "%da",.register "%db",.literal "1",.literal "1",.literal "1",.literal "0"]).toOption.isNone=true := by
  rfl

#print axioms register_scale_and_transpose_preserved
#print axioms shared_scale_and_transpose_preserved
#print axioms wait_bound_checked
#print axioms missing_shared_transpose_rejected
end PTX.Tests.WgmmaFrontend
