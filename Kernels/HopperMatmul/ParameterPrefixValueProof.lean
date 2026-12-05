import Kernels.HopperMatmul.ParameterValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000

theorem parameter_registers_from_launch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (slot : ParameterSlot) :
    (runState p profile thread O 4).registers (slotDst slot)=some (expectedParameterValue p slot) := by
  have value : (parameterArguments p slot).value=expectedParameterValue p slot:=by
    fin_cases slot <;> rfl
  simpa only [value] using actual_parameter_register p profile thread O slot

theorem entry_parameters_from_launch (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (snapshot : EntrySnapshot p profile thread O) :
    snapshot.mapA=p.mapA ∧ snapshot.mapB=p.mapB ∧ snapshot.output=p.c ∧ snapshot.tripCount=p.slices := by
  have first:=parameter_registers_from_launch p profile thread O ⟨0,by decide⟩
  have second:=parameter_registers_from_launch p profile thread O ⟨1,by decide⟩
  have output:=parameter_registers_from_launch p profile thread O ⟨2,by decide⟩
  have trip:=parameter_registers_from_launch p profile thread O ⟨3,by decide⟩
  change (runState p profile thread O 4).registers 20=some (.bits 64 p.mapA) at first
  change (runState p profile thread O 4).registers 21=some (.bits 64 p.mapB) at second
  change (runState p profile thread O 4).registers 22=some (.bits 64 p.c) at output
  change (runState p profile thread O 4).registers 4=some (.bits 32 p.slices) at trip
  rw [snapshot.parameterWords.1] at first
  rw [snapshot.parameterWords.2.1] at second
  rw [snapshot.parameterWords.2.2.1] at output
  rw [snapshot.parameterWords.2.2.2] at trip
  exact ⟨by simpa using first,by simpa using second,by simpa using output,by simpa using trip⟩

#print axioms parameter_registers_from_launch
#print axioms entry_parameters_from_launch
end HopperMatmul
