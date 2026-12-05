import Kernels.AmpereTiledMatmul.SliceCopyCompletionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_wait_program_point (g : ExecutionGraph SymbolicByte)
    (id : Nat) (point : ProgramPoint) (record : AsyncWait)
    (here : g.asyncWait? id=some (point,record)) :
    g.programPoint id=some point := by
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.asyncWait?,he] at here
  | some event=>
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all [ExecutionGraph.asyncWait?,ExecutionGraph.programPoint,
        Event.programPoint,EventOrigin.programPoint]

/-- Actual copy completion plus the actual same-slice CTA publication orders
the data effect before a peer's later program event in the unified base. -/
theorem consistent_slice_copy_publication_base (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (slice : Nat) (before : slice<p.k.toNat/16) (effect wait read : Nat) (readPoint : ProgramPoint)
    (completed : (w.graph e).copyGroupCompletionOrder effect wait)
    (waited : (w.graph e).asyncWait? wait=some
      (⟨(geometry p).threadId first,75+15*slice+6,0,0⟩,⟨.copy,0,.full⟩))
    (reading : (w.graph e).programPoint read=some readPoint)
    (owner : readPoint.thread=(geometry p).threadId second)
    (later : 75+15*slice+7<readPoint.instruction) :
    w.base e effect read := by
  obtain ⟨arrive,_,_,_,arrived,_,_,_⟩:=
    consistent_actual_slice_barrier_pairs p profile initial a b pre e consistent complete w constraints first firstActive slice before
  obtain ⟨_,ret,_,_,_,returned,_,_⟩:=
    consistent_actual_slice_barrier_pairs p profile initial a b pre e consistent complete w constraints second secondActive slice before
  have synchronized : (w.graph e).barrierSW w.barriers arrive ret:=
    consistent_slice_barrier_synchronizes p profile initial a b pre e consistent complete w constraints
      first second firstActive secondActive sameCTA slice before (0 : Fin 2) arrive ret arrived returned
  obtain ⟨arrivalEvent,arrivalHere,arrivalOrigin,_⟩:=(w.graph e).arrival_info arrive
    ⟨(geometry p).threadId first,75+15*slice+7,0,0⟩ ⟨0,none,true⟩ arrived
  obtain ⟨returnEvent,returnHere,returnOrigin,_⟩:=(w.graph e).return_info ret
    ⟨(geometry p).threadId second,75+15*slice+7,1,1⟩ ⟨0,none,true⟩ returned
  have arrivalPoint : (w.graph e).programPoint arrive=some ⟨(geometry p).threadId first,75+15*slice+7,0,0⟩:=by
    simp [ExecutionGraph.programPoint,arrivalHere,Event.programPoint,arrivalOrigin,EventOrigin.programPoint]
  have returnPoint : (w.graph e).programPoint ret=some ⟨(geometry p).threadId second,75+15*slice+7,1,1⟩:=by
    simp [ExecutionGraph.programPoint,returnHere,Event.programPoint,returnOrigin,EventOrigin.programPoint]
  have waitPoint:=actual_wait_program_point (w.graph e) wait _ _ waited
  have waitArrival : (w.graph e).po wait arrive:=
    ⟨_,_,waitPoint,arrivalPoint,rfl,Or.inl (by change 75+15*slice+6<75+15*slice+7;omega)⟩
  have returnRead : (w.graph e).po ret read:=
    ⟨_,_,returnPoint,reading,owner.symm,Or.inl later⟩
  exact Rel.tc_trans (copy_completion_in_unified_base (w.graph e) w.barriers w.mbarriers effect wait completed)
    (Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers waitArrival)
      (Rel.tc_trans (barrier_synchronization_in_unified_base (w.graph e) w.barriers w.mbarriers arrive ret synchronized)
        ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers returnRead)))

/-- Turn the established publication path into the existing byte/proxy cause.
Address overlap and generic-proxy endpoints remain explicit obligations. -/
theorem published_shared_byte_cause (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (effect read : Nat) (byte : PhysicalByte) (address : ByteAddress)
    (base : w.base e effect read)
    (effectByte : (w.graph e).accessesAddress effect address byte)
    (readByte : (w.graph e).accessesAddress read address byte)
    (effectProxy : (w.graph e).memoryProxy effect .generic)
    (readProxy : (w.graph e).memoryProxy read .generic) :
    w.cause e byte effect read := by
  have original:=(w.graph e).generic_cause_for_base (w.base e) byte effect read address
    effectByte readByte effectProxy readProxy base
  rcases original with hp | ⟨middle,observation,hp⟩
  · exact Or.inl (Or.inl hp)
  · exact Or.inr ⟨middle,observation,Or.inl hp⟩

#print axioms actual_wait_program_point
#print axioms consistent_slice_copy_publication_base
#print axioms published_shared_byte_cause
end AmpereTiledMatmul.Verification
