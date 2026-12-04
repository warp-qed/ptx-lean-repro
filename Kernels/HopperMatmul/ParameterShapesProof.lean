import Kernels.HopperMatmul.OutputExitProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem parameter_destination_injective : Function.Injective slotDst := by
  intro first second equal
  fin_cases first <;> fin_cases second <;> simp_all [slotDst]

theorem complete_parameter_registers (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → ∀ slot : ParameterSlot,slot.val<count →
      ∃ value,(slotType slot).accepts value ∧
        (runState p profile thread O count).registers (slotDst slot)=some value := by
  intro count bound
  induction count with
  | zero=>intro slot before;omega
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have parameterFacts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=parameterFacts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    intro earlier before
    by_cases old : earlier.val<count
    · obtain ⟨oldValue,oldTyped,oldRegister⟩:=ih (by omega) earlier old
      have different : slotDst earlier≠slotDst slot := by
        intro equal
        have h:=congrArg Fin.val (parameter_destination_injective equal)
        change earlier.val=count at h
        omega
      refine ⟨oldValue,oldTyped,?_⟩
      change runState p profile thread O (count+1)=next at runNext
      rw [runNext,nextEq]
      simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
        PTX.put,different] using oldRegister
    · have equal : earlier=slot := by apply Fin.ext;change earlier.val=count;omega
      subst earlier
      refine ⟨value,typed,?_⟩
      change runState p profile thread O (count+1)=next at runNext
      rw [runNext,nextEq]
      simp [parameterResult,MachineState.write,PTX.put]

theorem unsigned_parameter_shape (width : IntegerWidth) (value : Scalar)
    (typed : (ScalarType.unsigned width).accepts value) :
    ∃ bits : BitVec width.bits,value=.bits width.bits bits := by
  cases value with
  | predicate b=>cases typed
  | real format value=>cases typed
  | packedReal format lanes values=>cases typed
  | bits count bits=>
    change count=width.bits at typed
    cases typed
    exact ⟨bits,rfl⟩

/-- Shapes of the actual parameter load answers only. This does not identify
these Oracle-returned words with the initial bytes required by Pre. -/
theorem complete_parameter_words (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∃ (mapA mapB output : BitVec 64) (tripCount : BitVec 32),
      (runState p profile thread O 4).registers 20=some (.bits 64 mapA) ∧
      (runState p profile thread O 4).registers 21=some (.bits 64 mapB) ∧
      (runState p profile thread O 4).registers 22=some (.bits 64 output) ∧
      (runState p profile thread O 4).registers 4=some (.bits 32 tripCount) := by
  have regs:=complete_parameter_registers p profile thread O steps complete 4 (by decide)
  obtain ⟨a,ta,ha⟩:=regs 0 (by decide)
  obtain ⟨b,tb,hb⟩:=regs 1 (by decide)
  obtain ⟨c,tc,hc⟩:=regs 2 (by decide)
  obtain ⟨t,tt,ht⟩:=regs 3 (by decide)
  obtain ⟨a,rfl⟩:=unsigned_parameter_shape .w64 a ta
  obtain ⟨b,rfl⟩:=unsigned_parameter_shape .w64 b tb
  obtain ⟨c,rfl⟩:=unsigned_parameter_shape .w64 c tc
  obtain ⟨t,rfl⟩:=unsigned_parameter_shape .w32 t tt
  exact ⟨a,b,c,t,ha,hb,hc,ht⟩

#print axioms parameter_destination_injective
#print axioms complete_parameter_registers
#print axioms unsigned_parameter_shape
#print axioms complete_parameter_words
end HopperMatmul
