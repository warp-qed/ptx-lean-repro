import Kernels.AmpereTiledMatmul.GlobalStoreProductDataProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Any two actual writes of one C byte are the SAME source store event,
and the byte value is unique. No uniqueness or race-freedom Pre is added. -/
theorem C_byte_writers_unique (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : Nat) (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (output : byte.allocation=2)
    (firstWritten : (w.graph e).toByteGraph.writes first byte firstValue)
    (secondWritten : (w.graph e).toByteGraph.writes second byte secondValue) :
    first=second ∧ firstValue=secondValue := by
  obtain ⟨firstOperation,firstMemory,firstAccess,firstSelected,firstPhysical⟩:=firstWritten
  obtain ⟨secondOperation,secondMemory,secondAccess,secondSelected,secondPhysical⟩:=secondWritten
  have firstGlobal:=graph_write_to_C_is_global p profile initial e w first firstOperation firstAccess byte firstValue
    output firstMemory firstSelected firstPhysical
  have secondGlobal:=graph_write_to_C_is_global p profile initial e w second secondOperation secondAccess byte secondValue
    output secondMemory secondSelected secondPhysical
  obtain ⟨threadOne,eventOne,i,activeOne,hereOne,classOne⟩:=graph_global_store_classification p profile initial a b pre
    e consistent complete w constraints first firstOperation firstAccess firstMemory firstSelected firstGlobal
  obtain ⟨threadTwo,eventTwo,j,activeTwo,hereTwo,classTwo⟩:=graph_global_store_classification p profile initial a b pre
    e consistent complete w constraints second secondOperation secondAccess secondMemory secondSelected secondGlobal
  obtain ⟨byteOne,physicalOne,valueOne⟩:=classified_global_store_physical p profile initial a b pre e consistent complete w constraints
    threadOne activeOne i first eventOne firstAccess hereOne classOne byte firstValue firstPhysical
  obtain ⟨byteTwo,physicalTwo,valueTwo⟩:=classified_global_store_physical p profile initial a b pre e consistent complete w constraints
    threadTwo activeTwo j second eventTwo secondAccess hereTwo classTwo byte secondValue secondPhysical
  have offsets:=congrArg PhysicalByte.offset (physicalOne.symm.trans physicalTwo)
  have firstBound:=byteOne.isLt
  have secondBound:=byteTwo.isLt
  have sameElement : outputElementIndex p threadOne i=outputElementIndex p threadTwo j:=by
    dsimp only at offsets
    omega
  have sameByte : byteOne=byteTwo:=Fin.ext (by dsimp only at offsets;omega)
  obtain ⟨sameThread,sameRegister⟩:=output_element_owner_unique p initial a b pre threadOne threadTwo activeOne activeTwo i j sameElement
  subst threadTwo
  subst j
  let point : ProgramPoint:=⟨(geometry p).threadId threadOne,92+15*(p.k.toNat/16)+i.val,0,0⟩
  have firstPoint : (w.graph e).programPoint first=some point:=
    (w.graph e).program_point_of_event first eventOne point hereOne classOne.1
  have secondPoint : (w.graph e).programPoint second=some point:=
    (w.graph e).program_point_of_event second eventTwo point hereTwo classTwo.1
  refine ⟨constraints.programPoints first second point firstPoint secondPoint,?_⟩
  rw [valueOne,valueTwo,sameByte]

#print axioms C_byte_writers_unique
end AmpereTiledMatmul.Verification
