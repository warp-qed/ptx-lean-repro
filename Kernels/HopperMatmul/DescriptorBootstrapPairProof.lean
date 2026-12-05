import Kernels.HopperMatmul.DescriptorBootstrapReadExecutionProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Two actual inputs/effects in one graph,with their original asynchronous
identities. Presence is independent of Consistent and does not imply a race. -/
structure AccessPair (g : ExecutionGraph SymbolicByte) where
  writeId : Nat
  readId : Nat
  writeInstruction : Nat
  readInstruction : Nat
  written : MemoryAccess SymbolicByte
  read : MemoryAccess SymbolicByte
  writeHere : g.event? writeId=some
    ⟨.asynchronous ((geometry params).threadId (coord params 0)) writeInstruction 0 1026,
      .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,
        ⟨.weak,none,.async⟩,none,some written⟩⟩
  readHere : g.event? readId=some (MachineState.wgmmaReadEvent
    ((geometry params).threadId (coord params 8)) readInstruction 8 read)
  writeSpace : written.footprint.space=.shared ((geometry params).threadId (coord params 0)).cta
  readSpace : read.footprint.space=.shared ((geometry params).threadId (coord params 8)).cta
  writeBase : written.footprint.base=4096
  readBase : read.footprint.base=4098
  writeSize : written.footprint.size=4
  readSize : read.footprint.size=2

def AccessPair.writeOperation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) : MemoryOperation SymbolicByte:=
  ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,⟨.weak,none,.async⟩,none,some pair.written⟩
def AccessPair.readOperation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) : MemoryOperation SymbolicByte:=
  ⟨.gpuThread ((geometry params).threadId (coord params 8)),.load,⟨.weak,none,.async⟩,some pair.read,none⟩

theorem AccessPair.write_operation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    g.memory? pair.writeId=some pair.writeOperation:=by
  simp only [ExecutionGraph.memory?,pair.writeHere,Option.bind,Event.memory?,AccessPair.writeOperation]
theorem AccessPair.read_operation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    g.memory? pair.readId=some pair.readOperation:=by
  simp only [ExecutionGraph.memory?,pair.readHere,Option.bind,MachineState.wgmmaReadEvent,Event.memory?,AccessPair.readOperation]

theorem AccessPair.overlap {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    pair.written.footprint.overlap pair.read.footprint:=by
  refine ⟨⟨.shared ((geometry params).threadId (coord params 0)).cta,4098⟩,?_,?_⟩
  · simp only [Footprint.contains,pair.writeSpace,pair.writeBase,pair.writeSize]
    decide
  · simp only [Footprint.contains,pair.readSpace,pair.readBase,pair.readSize]
    decide

theorem AccessPair.not_uniform {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ¬g.toByteGraph.uniformSize pair.writeId pair.readId:=by
  intro uniform
  have complete:=uniform pair.writeOperation pair.readOperation pair.written pair.read
    pair.write_operation pair.read_operation (Or.inr rfl) (Or.inl rfl)
  have sizes:=complete.2.2
  rw [pair.writeSize,pair.readSize] at sizes
  omega

theorem AccessPair.not_strong {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ¬g.toByteGraph.strong g.po pair.writeId pair.readId:=by
  rintro ⟨a,b,ha,hb,strong⟩
  have aEq : a=pair.writeOperation:=Option.some.inj (ha.symm.trans pair.write_operation)
  have bEq : b=pair.readOperation:=Option.some.inj (hb.symm.trans pair.read_operation)
  subst a
  subst b
  have complete:=strong.2.2 pair.written pair.read (Or.inr rfl) (Or.inl rfl)
  have sizes:=complete.2.2
  rw [pair.writeSize,pair.readSize] at sizes
  omega

/-- Locate the actual pair in any observer graph over the constructed
execution. The selected rf/co/matching witness is NOT asserted valid. -/
theorem investigation_actual_pair
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness) :
    Nonempty (AccessPair (w.graph e)):=by
  obtain ⟨written,wi,ws,wb,wz,wm⟩:=investigation_execution_write profile initial a b pre answers tail
  obtain ⟨read,ri,rs,rb,rz,rm⟩:=investigation_execution_read profile initial a b pre answers two tail
  have retained : ∀ event,event∈(execution profile initial answers tail).events → event∈e.events:=by
    intro event member
    rw [←same] at member
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
  obtain ⟨wid,wh⟩:=List.mem_iff_getElem?.mp (retained _ wm)
  obtain ⟨rid,rh⟩:=List.mem_iff_getElem?.mp (retained _ rm)
  exact ⟨⟨wid,rid,wi,ri,written,read,wh,rh,ws,rs,wb,rb,wz,rz⟩⟩

#print axioms AccessPair.write_operation
#print axioms AccessPair.read_operation
#print axioms AccessPair.overlap
#print axioms AccessPair.not_uniform
#print axioms AccessPair.not_strong
#print axioms investigation_actual_pair
end HopperMatmul.DescriptorBootstrap
