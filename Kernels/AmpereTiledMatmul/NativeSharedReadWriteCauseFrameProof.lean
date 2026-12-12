import Kernels.AmpereTiledMatmul.NativeSharedPhysicalFrameProof
import Kernels.AmpereTiledMatmul.SharedReadWriteCauseProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual copy/ldmatrix source identities plus publication/reuse ordering
and checked physical/proxy endpoints give byte cause on the SAME enlarged graph. -/
theorem classified_matrix_read_memory (p : Params) (g : ExecutionGraph SymbolicByte)
    (thread : ThreadCoord (geometry p)) (instruction id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : g.event? id=some event)
    (classified : SharedReadAt p thread instruction event access) :
    g.memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem classified_shared_write_read_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (writer reader : ThreadCoord (geometry p))
    (writerActive : tileInactive p writer p.m p.n=false)
    (readerActive : tileInactive p reader p.m p.n=false)
    (sameCTA : ((geometry p).threadId writer).cta=((geometry p).threadId reader).cta)
    (writeSlice readSlice : Nat) (writeBefore : writeSlice<p.k.toNat/16) (readBefore : readSlice<p.k.toNat/16)
    (writeB readB : Bool) (write read : Nat) (writeEvent readEvent : Event SymbolicByte)
    (writeAccess readAccess : MemoryAccess SymbolicByte) (byte : PhysicalByte)
    (writeValue readValue : SymbolicByte)
    (written : (w.graph e).event? write=some writeEvent) (reading : (w.graph e).event? read=some readEvent)
    (writeClass : SharedCopyWriteAt p writer writeB
      (75+15*writeSlice+(if writeB then 4 else 3)) writeEvent writeAccess)
    (readClass : SharedReadAt p reader
      (75+15*readSlice+(if readB then 9 else 8)) readEvent readAccess)
    (readSpace : readAccess.footprint.space=.shared ((geometry p).threadId writer).cta)
    (writePhysical : writeAccess.atPhysical larger.layout byte writeValue)
    (readPhysical : readAccess.atPhysical larger.layout byte readValue) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  have ordered:=classified_shared_write_read_base_order p profile initial a b pre larger extension e complete w constraints
    writer reader writerActive readerActive sameCTA writeSlice readSlice writeBefore readBefore writeB readB
    write read writeEvent readEvent writeAccess readAccess written reading writeClass readClass
  have writeMemory:=classified_copy_memory p (w.graph e) writer writeB _ write writeEvent writeAccess written writeClass
  have readMemory:=classified_matrix_read_memory p (w.graph e) reader _ read readEvent readAccess reading readClass
  exact shared_byte_cause_of_ordered_accesses p profile initial a b pre larger extension e complete w constraints write read _ _ writeAccess readAccess
    ((geometry p).threadId writer).cta byte writeValue readValue writeMemory readMemory
    (Or.inr rfl) (Or.inl rfl) writeClass.2.2.1 readSpace writePhysical readPhysical rfl rfl ordered

theorem graph_shared_write_read_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write read : Nat) (writeOperation readOperation : MemoryOperation SymbolicByte)
    (writeAccess readAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (writeValue readValue : SymbolicByte)
    (writeHere : (w.graph e).memory? write=some writeOperation)
    (readHere : (w.graph e).memory? read=some readOperation)
    (written : writeOperation.write=some writeAccess) (reading : readOperation.read=some readAccess)
    (writeSpace : writeAccess.footprint.space=.shared cta)
    (readSpace : readAccess.footprint.space=.shared cta)
    (writePhysical : writeAccess.atPhysical larger.layout byte writeValue)
    (readPhysical : readAccess.atPhysical larger.layout byte readValue) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  obtain ⟨writer,writeEvent,writeSlice,writeCTA,writerActive,writeBound,writtenEvent,writeClass⟩:=
    graph_shared_write_source p profile initial a b pre larger extension e complete w constraints
      write writeOperation writeAccess cta writeHere written writeSpace
  obtain ⟨reader,readEvent,readSlice,readCTA,readerActive,readBound,readEventHere,readClass⟩:=
    graph_shared_read_source p profile initial a b pre larger extension e complete w constraints
      read readOperation readAccess cta readHere reading readSpace
  have sameCTA:=writeCTA.trans readCTA.symm
  have readAtWriter : readAccess.footprint.space=.shared ((geometry p).threadId writer).cta:=by rw [writeCTA];exact readSpace
  rcases writeClass with writeClass | writeClass <;> rcases readClass with readClass | readClass
  all_goals first
    | exact classified_shared_write_read_cause p profile initial a b pre larger extension e complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound false false
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre larger extension e complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound false true
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre larger extension e complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound true false
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre larger extension e complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound true true
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical

#print axioms classified_shared_write_read_cause
#print axioms graph_shared_write_read_cause
end AmpereTiledMatmul.NativeFrame
