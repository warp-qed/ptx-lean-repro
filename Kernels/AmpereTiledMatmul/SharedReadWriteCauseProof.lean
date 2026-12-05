import Kernels.AmpereTiledMatmul.SharedCopyUniformityProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The Observer domain contains global sites only. Thus a graph read whose
actual footprint is shared must be a program read; no Observer is omitted. -/
theorem graph_shared_read_is_program (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (cta : CTAId) (actual : (w.graph e).memory? id=some operation)
    (reading : operation.read=some access) (shared : access.footprint.space=.shared cta) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (slice : Nat),
      ((geometry p).threadId thread).cta=cta ∧ tileInactive p thread p.m p.n=false ∧
      slice<p.k.toNat/16 ∧ (w.graph e).event? id=some event ∧
      (SharedReadAt p thread (75+15*slice+8) event access ∨
       SharedReadAt p thread (75+15*slice+9) event access) := by
  rcases graph_shared_read_classification p profile initial a b pre e consistent complete w constraints
    id operation access cta actual reading shared with program | ⟨site,member,observer,_⟩
  · exact program
  · rw [observer] at reading
    cases reading
    change site.address.space=.shared cta at shared
    obtain ⟨device,space⟩:=e.domain.global site member
    rw [space] at shared
    cases shared

theorem classified_matrix_read_memory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (instruction id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (here : (w.graph e).event? id=some event)
    (classified : SharedReadAt p thread instruction event access) :
    (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩ := by
  simp [ExecutionGraph.memory?,here,Event.memory?,classified.2.1]

theorem classified_shared_write_read_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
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
    (writePhysical : writeAccess.atPhysical (memory p).layout byte writeValue)
    (readPhysical : readAccess.atPhysical (memory p).layout byte readValue) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  have ordered:=classified_shared_write_read_base_order p profile initial a b pre e consistent complete w constraints
    writer reader writerActive readerActive sameCTA writeSlice readSlice writeBefore readBefore writeB readB
    write read writeEvent readEvent writeAccess readAccess written reading writeClass readClass
  have writeMemory:=classified_copy_memory p profile initial e w writer writeB _ write writeEvent writeAccess written writeClass
  have readMemory:=classified_matrix_read_memory p profile initial e w reader _ read readEvent readAccess reading readClass
  exact shared_byte_cause_of_ordered_accesses p profile initial e w write read _ _ writeAccess readAccess
    ((geometry p).threadId writer).cta byte writeValue readValue writeMemory readMemory
    (Or.inr rfl) (Or.inl rfl) writeClass.2.2.1 readSpace writePhysical readPhysical rfl rfl ordered

theorem graph_shared_write_read_cause (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (write read : Nat) (writeOperation readOperation : MemoryOperation SymbolicByte)
    (writeAccess readAccess : MemoryAccess SymbolicByte) (cta : CTAId)
    (byte : PhysicalByte) (writeValue readValue : SymbolicByte)
    (writeHere : (w.graph e).memory? write=some writeOperation)
    (readHere : (w.graph e).memory? read=some readOperation)
    (written : writeOperation.write=some writeAccess) (reading : readOperation.read=some readAccess)
    (writeSpace : writeAccess.footprint.space=.shared cta)
    (readSpace : readAccess.footprint.space=.shared cta)
    (writePhysical : writeAccess.atPhysical (memory p).layout byte writeValue)
    (readPhysical : readAccess.atPhysical (memory p).layout byte readValue) :
    w.cause e byte write read ∨ w.cause e byte read write := by
  obtain ⟨writer,writeEvent,writeSlice,writeCTA,writerActive,writeBound,writtenEvent,writeClass⟩:=
    graph_shared_write_classification p profile initial a b pre e consistent complete w constraints
      write writeOperation writeAccess cta writeHere written writeSpace
  obtain ⟨reader,readEvent,readSlice,readCTA,readerActive,readBound,readEventHere,readClass⟩:=
    graph_shared_read_is_program p profile initial a b pre e consistent complete w constraints
      read readOperation readAccess cta readHere reading readSpace
  have sameCTA:=writeCTA.trans readCTA.symm
  have readAtWriter : readAccess.footprint.space=.shared ((geometry p).threadId writer).cta:=by rw [writeCTA];exact readSpace
  rcases writeClass with writeClass | writeClass <;> rcases readClass with readClass | readClass
  all_goals first
    | exact classified_shared_write_read_cause p profile initial a b pre e consistent complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound false false
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre e consistent complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound false true
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre e consistent complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound true false
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical
    | exact classified_shared_write_read_cause p profile initial a b pre e consistent complete w constraints
        writer reader writerActive readerActive sameCTA writeSlice readSlice writeBound readBound true true
        write read writeEvent readEvent writeAccess readAccess byte writeValue readValue writtenEvent readEventHere
        writeClass readClass readAtWriter writePhysical readPhysical

#print axioms graph_shared_read_is_program
#print axioms classified_shared_write_read_cause
#print axioms graph_shared_write_read_cause
end AmpereTiledMatmul.Verification
