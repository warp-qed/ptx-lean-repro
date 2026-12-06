import Kernels.HopperMatmulParam.MultiplyControlProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def refillCounter (counter : BitVec 32) : BitVec 32 := counter+2
def refillFlag (counter tripCount : BitVec 32) : Bool :=
  integerCompare .lt false (refillCounter counter) tripCount
def refillX (counter : BitVec 32) : BitVec 32 :=
  integerShift true false (refillCounter counter) 4

def refillAdd (counter : BitVec 32) (s : MachineState) : MachineState :=
  s.advance.write 9 (.bits 32 (refillCounter counter))
def refillCompare (counter tripCount : BitVec 32) (s : MachineState) : MachineState :=
  (refillAdd counter s).advance.write 2 (.predicate (refillFlag counter tripCount))
def refillRangeBranch (counter tripCount : BitVec 32) (s : MachineState) : MachineState :=
  if refillFlag counter tripCount then (refillCompare counter tripCount s).advance
  else {(refillCompare counter tripCount s).advance with pc:=51}
def refillProducerBranch (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState) : MachineState :=
  if producer then (refillRangeBranch counter tripCount s).advance
  else {(refillRangeBranch counter tripCount s).advance with pc:=51}
def refillCoordinate (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState) : MachineState :=
  (refillProducerBranch counter tripCount producer s).advance.write 10 (.bits 32 (refillX counter))

theorem refill_add_source : program[43]?=some ⟨none,
    .scalar (.integerBinary .add false .w32 9 (.register 6) (.immediate (.bits 32 2)))⟩ := rfl
theorem refill_compare_source : program[44]?=some ⟨none,
    .scalar (.compare .lt (.unsigned .w32) 2 none (.register 9) (.register 4) none)⟩ := rfl
theorem refill_range_branch_source : program[45]?=some ⟨some ⟨2,true⟩,.scalar (.branch 51)⟩ := rfl
theorem refill_producer_branch_source : program[46]?=some ⟨some ⟨0,true⟩,.scalar (.branch 51)⟩ := rfl
theorem refill_coordinate_source : program[47]?=some ⟨none,
    .scalar (.shift true false .w32 10 (.register 9) (.immediate (.bits 32 4)))⟩ := rfl

theorem actual_refill_add (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (s : MachineState)
    (hc : s.registers 6=some (.bits 32 counter)) :
    s.evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.integerBinary .add false .w32 9 (.register 6) (.immediate (.bits 32 2))))=
      .ok (refillAdd counter s) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    refillAdd,refillCounter,hc,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem actual_refill_compare (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32) (s : MachineState)
    (ht : s.registers 4=some (.bits 32 tripCount)) :
    (refillAdd counter s).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.compare .lt (.unsigned .w32) 2 none (.register 9) (.register 4) none))=
      .ok (refillCompare counter tripCount s) := by
  simp [MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,MachineState.bits,
    refillCompare,refillAdd,refillFlag,MachineState.write,MachineState.advance,PTX.put,
    ht,pure,Except.pure,bind,Except.bind,combinePredicates]
  all_goals rfl

theorem actual_refill_range_branch (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32) (s : MachineState)
    (running : s.status=.running) :
    (refillCompare counter tripCount s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨2,true⟩,.scalar (.branch 51)⟩=refillRangeBranch counter tripCount s := by
  cases flag : refillFlag counter tripCount <;>
    simp [refillRangeBranch,refillCompare,refillAdd,flag,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,running,pure,Except.pure]

theorem actual_refill_producer_branch (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32)
    (producer : Bool) (s : MachineState) (running : s.status=.running)
    (hp : s.registers 0=some (.predicate producer)) :
    (refillRangeBranch counter tripCount s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨0,true⟩,.scalar (.branch 51)⟩=refillProducerBranch counter tripCount producer s := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillProducerBranch,refillRangeBranch,refillCompare,refillAdd,flag,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,PTX.put,running,hp,pure,Except.pure]

theorem actual_refill_coordinate (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter tripCount : BitVec 32)
    (producer : Bool) (s : MachineState) :
    (refillProducerBranch counter tripCount producer s).evalOpcode (geometry p) thread profile
      (memory p initial) O (.scalar (.shift true false .w32 10 (.register 9) (.immediate (.bits 32 4))))=
      .ok (refillCoordinate counter tripCount producer s) := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,refillAdd,
      refillX,flag,MachineState.evalOpcode,MachineState.evalScalar,MachineState.operand,
      MachineState.bits,IntegerWidth.bits,MachineState.write,MachineState.advance,PTX.put,
      pure,Except.pure,bind,Except.bind]

  all_goals rfl

#print axioms refill_add_source
#print axioms refill_compare_source
#print axioms refill_range_branch_source
#print axioms refill_producer_branch_source
#print axioms refill_coordinate_source
#print axioms actual_refill_add
#print axioms actual_refill_compare
#print axioms actual_refill_range_branch
#print axioms actual_refill_producer_branch
#print axioms actual_refill_coordinate
end HopperMatmulParam
