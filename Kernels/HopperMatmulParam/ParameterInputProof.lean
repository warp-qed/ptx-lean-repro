import Kernels.HopperMatmulParam.PreProof
import Common.Proof.Execution.Memory.ParameterTensorMapRules
import Common.PTX.Base.FixedTensorMapInput
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem parameter_image_byte (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (byte : Fin 268) :
    (memory p initial).entryParameters
      ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 byte.val⟩=some (parameterByte p byte):=by
  have small : byte.val<2^64:=by have h:=byte.isLt;omega
  have within : byte.val<p.parameterWindow.size:=by have h:=byte.isLt;have hcap:=pre.parameterCapacity;omega
  have offset : (BitVec.ofNat 64 byte.val).toNat=byte.val:=Nat.mod_eq_of_lt small
  simpa [memory,EntryParameters.imageOfBytes,offset,within] using congrArg some (pre.parameters byte)

theorem parameter_mapA (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    EntryParameters.readTensorMap (memory p initial).entryParameters
      ⟨.kernelParam p.launch.device p.launch.grid,0⟩=
      some (aMap p,⟨128,by decide,SymbolicByte.tensorMapFragment (aMap p)⟩):=by
  apply EntryParameters.readTensorMap_of_image
  · change (0:Nat)+128≤2^64
    decide
  · intro i
    have image:=parameter_image_byte p initial a b pre ⟨i.val,by have h:=i.isLt;omega⟩
    simpa [parameterByte,i.isLt] using image

theorem parameter_mapB (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    EntryParameters.readTensorMap (memory p initial).entryParameters
      ⟨.kernelParam p.launch.device p.launch.grid,128⟩=
      some (bMap p,⟨128,by decide,SymbolicByte.tensorMapFragment (bMap p)⟩):=by
  apply EntryParameters.readTensorMap_of_image
  · change (128:Nat)+128≤2^64
    decide
  · intro i
    have lower : ¬128+i.val<128:=by omega
    have upper : 128+i.val<256:=by have h:=i.isLt;omega
    have image:=parameter_image_byte p initial a b pre ⟨128+i.val,by omega⟩
    have small : i.val<18446744073709551616:=by have h:=i.isLt;omega
    have remainder : i.val%18446744073709551616=i.val:=Nat.mod_eq_of_lt small
    simpa [parameterByte,lower,upper,BitVec.add_def,remainder] using image

/-- Every checked generic alias of MapA selects the actual host descriptor,
for every Oracle, without consuming an external query. -/
theorem descriptor_A_input (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (query : Nat)
    (converted : (memory p initial).addressing.ParameterGenericAddress ((geometry p).threadId thread)
      ⟨.kernelParam p.launch.device p.launch.grid,0⟩) :
    MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread) oracle query
      .generic converted.address=.ok (aMap p,query):=by
  exact MachineState.readTensorMapInput_fixed _ _ _ _ _ _ _ _ _ converted.resolves
    (parameter_mapA p initial a b pre)

theorem descriptor_B_input (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (query : Nat)
    (converted : (memory p initial).addressing.ParameterGenericAddress ((geometry p).threadId thread)
      ⟨.kernelParam p.launch.device p.launch.grid,128⟩) :
    MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread) oracle query
      .generic converted.address=.ok (bMap p,query):=by
  exact MachineState.readTensorMapInput_fixed _ _ _ _ _ _ _ _ _ converted.resolves
    (parameter_mapB p initial a b pre)

#print axioms parameter_mapA
#print axioms parameter_mapB
#print axioms descriptor_A_input
#print axioms descriptor_B_input
end HopperMatmulParam
