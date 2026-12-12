import Kernels.AmpereTiledMatmul.NativeGlobalStoreProductDataFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Any two actual writes of one C byte are the SAME source store event,
and the byte value is unique. No uniqueness or race-freedom Pre is added. -/
theorem C_byte_writers_unique (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : Nat) (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (output : byte.allocation=2)
    (firstWritten : (w.graph e).toByteGraph.writes first byte firstValue)
    (secondWritten : (w.graph e).toByteGraph.writes second byte secondValue) :
    first=second ∧ firstValue=secondValue := by
  obtain ⟨firstOperation,firstMemory,firstAccess,firstSelected,firstPhysical⟩:=firstWritten
  obtain ⟨secondOperation,secondMemory,secondAccess,secondSelected,secondPhysical⟩:=secondWritten
  change (w.graph e).memory? first=some firstOperation at firstMemory
  change (w.graph e).memory? second=some secondOperation at secondMemory
  have firstGlobal:=graph_write_to_C_is_global p profile initial a b pre larger extension e complete w constraints first firstOperation firstAccess byte firstValue
    output firstMemory firstSelected firstPhysical
  have secondGlobal:=graph_write_to_C_is_global p profile initial a b pre larger extension e complete w constraints second secondOperation secondAccess byte secondValue
    output secondMemory secondSelected secondPhysical
  obtain ⟨threadOne,eventOne,i,activeOne,hereOne,classOne⟩:=graph_global_store_classification p profile initial a b pre larger extension e complete w constraints first firstOperation firstAccess firstMemory firstSelected firstGlobal
  obtain ⟨threadTwo,eventTwo,j,activeTwo,hereTwo,classTwo⟩:=graph_global_store_classification p profile initial a b pre larger extension e complete w constraints second secondOperation secondAccess secondMemory secondSelected secondGlobal
  have oldFirst : firstAccess.atPhysical (memory p).layout byte firstValue := by
    have member := observed_program_event_in_execution e eventOne _ (List.mem_of_getElem? hereOne) classOne.1
    have mem : eventOne.memory?=some firstOperation := by
      simpa only [ExecutionGraph.memory?,hereOne,Option.bind_some] using firstMemory
    exact (program_access_physical_iff p profile initial a b pre larger extension e complete w constraints eventOne firstOperation firstAccess member mem
      (Or.inr firstSelected) byte firstValue).mpr firstPhysical
  have oldSecond : secondAccess.atPhysical (memory p).layout byte secondValue := by
    have member := observed_program_event_in_execution e eventTwo _ (List.mem_of_getElem? hereTwo) classTwo.1
    have mem : eventTwo.memory?=some secondOperation := by
      simpa only [ExecutionGraph.memory?,hereTwo,Option.bind_some] using secondMemory
    exact (program_access_physical_iff p profile initial a b pre larger extension e complete w constraints eventTwo secondOperation secondAccess member mem
      (Or.inr secondSelected) byte secondValue).mpr secondPhysical
  obtain ⟨byteOne,physicalOne,valueOne⟩:=classified_global_store_physical p profile initial a b pre larger extension e complete w constraints
    threadOne activeOne i first eventOne firstAccess hereOne classOne byte firstValue oldFirst
  obtain ⟨byteTwo,physicalTwo,valueTwo⟩:=classified_global_store_physical p profile initial a b pre larger extension e complete w constraints
    threadTwo activeTwo j second eventTwo secondAccess hereTwo classTwo byte secondValue oldSecond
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
end AmpereTiledMatmul.NativeFrame
