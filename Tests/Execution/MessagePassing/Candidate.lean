import Tests.Execution.MessagePassing.OutcomeProof
import Common.Proof.Witness.ForwardSingleWriterCandidateRules

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem coord_surjective (t : ThreadCoord geometry) :
    ∃ i : Fin 2, t=coord i := by
  change ThreadCoord (⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩ : LaunchGeometry) at t
  rcases t with ⟨⟨bx,by_,bz⟩,⟨tx,ty,tz⟩⟩
  have hx : bx=0 := Fin.eq_zero bx
  have hy : by_=0 := Fin.eq_zero by_
  have hz : bz=0 := Fin.eq_zero bz
  have hty : ty=0 := Fin.eq_zero ty
  have htz : tz=0 := Fin.eq_zero tz
  subst bx;subst by_;subst bz;subst ty;subst tz
  exact ⟨tx,rfl⟩

/-- One legal execution candidate. Its Oracle is used only for this
existence construction; the universal theorem quantifies over all Oracles. -/
def positiveOracle : Oracle := fun query =>
  .scalar (.bits 32 (if query=0 then 1 else 42))

def execution : ExecutionCandidate kernel :=
  ⟨fun _ => positiveOracle,fun t => if t.localThread.x.val=0 then 8 else 6⟩

theorem execution_complete : execution.Complete := by
  intro t
  obtain ⟨i,rfl⟩ := coord_surjective t
  fin_cases i
  · change (MachineState.run program geometry (coord 0) profile memory positiveOracle 8).status=.exited
    rw [writer_eight]
    rfl
  · change (MachineState.run program geometry (coord 1) profile memory positiveOracle 6).status=.exited
    rw [reader_six positiveOracle 1 42 rfl rfl]
    rfl

theorem positive_source : execution.events=writerEvents ++ readerEvents 1 42 := by
  have coords : geometry.threadCoords=[coord 0,coord 1] := rfl
  have writer : execution.threadEvents (coord 0)=writerEvents :=
    complete_writer_events execution execution_complete
  have reader : execution.threadEvents (coord 1)=readerEvents 1 42 := by
    change (MachineState.run program geometry (coord 1) profile memory positiveOracle 6).events=_
    rw [reader_six positiveOracle 1 42 rfl rfl]
    rfl
  change geometry.threadCoords.flatMap execution.threadEvents=_
  rw [coords]
  simp only [List.flatMap_cons,List.flatMap_nil,writer,reader]
  rfl

def site (i : Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 i.val⟩,⟨0,i.val⟩⟩

theorem site_resolves (i : Fin 8) :
    memory.layout (site i).address=some (site i).physical := by
  have bound:=i.isLt
  have rem : i.val%18446744073709551616=i.val:=Nat.mod_eq_of_lt (by omega)
  simp [memory,site,BitVec.toNat_ofNat,rem,bound]

def domain : GlobalObservationDomain kernel.memory.layout :=
  { sites := (List.finRange 8).map site
    global := by
      intro s hs
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
      exact ⟨0,rfl⟩
    resolved := by
      intro s hs
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hs
      exact site_resolves i
    unique := by
      rw [List.map_map]
      apply (List.nodup_finRange 8).map
      intro i j eq
      apply Fin.ext
      exact congrArg PhysicalByte.offset eq
    covers := by
      intro device offset byte h
      cases device with
      | succ d => simp [kernel,memory] at h
      | zero =>
        have bound : offset.toNat<8 := by
          by_contra hn
          simp [kernel,memory,hn] at h
        have eq : byte=⟨0,offset.toNat⟩ := by simpa [kernel,memory,bound] using h.symm
        subst byte
        rw [List.map_map]
        exact List.mem_map.mpr ⟨⟨offset.toNat,bound⟩,by simp,rfl⟩ }

def output (byte : PhysicalByte) : SymbolicByte :=
  integerBytes 4 (if byte.offset<4 then (42 : BitVec 32) else 1) ⟨byte.offset%4,by omega⟩

def observed : ObservedExecution kernel := ⟨execution,domain,output⟩

noncomputable abbrev positiveGraph := ForwardSingleWriterCandidate.baseGraph observed

def positiveEvents : List (Event SymbolicByte) := graphPrefix 1 42 ++
  (List.finRange 8).map (fun i => observerEvent geometry.launch (site i) (output (site i).physical))

theorem positive_events : positiveGraph.events=positiveEvents := by
  have source := observed_events observed 1 42 positive_source
  change observed.events=_
  rw [source]
  simp only [positiveEvents,observationTail,observed,domain,List.map_map]
  rfl

theorem positive_event_bound (id : Nat) (event : Event SymbolicByte)
    (found : positiveGraph.event? id=some event) : id<18 := by
  have bound := (List.getElem?_eq_some_iff.mp found).1
  change id<positiveGraph.events.length at bound
  rw [positive_events] at bound
  exact bound

theorem positive_plain : positiveGraph.PlainEvents := by
  intro id event found
  have member := List.mem_of_getElem? found
  rw [positive_events] at member
  simp only [positiveEvents,graphPrefix,writerEvents,readerEvents,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at member
  rcases member with (((rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl)) | rfl) | ⟨i,_,rfl⟩ <;> trivial

theorem positive_ownership : positiveGraph.eventOwnership := by
  intro id event found
  have member := List.mem_of_getElem? found
  rw [positive_events] at member
  simp only [positiveEvents,graphPrefix,writerEvents,readerEvents,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at member
  rcases member with (((rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl)) | rfl) | ⟨i,_,rfl⟩
  all_goals simp [Event.ownershipOK,Event.memory?,dataWrite,flagWrite,flagRead,dataRead,
    observerEvent,EventOrigin.participant]

theorem positive_points : positiveGraph.uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  rw [positive_events]
  change ([⟨thread 0,0,0,0⟩,⟨thread 0,5,0,0⟩,⟨thread 0,7,0,0⟩,⟨thread 0,8,0,0⟩,
    ⟨thread 1,0,0,0⟩,⟨thread 1,4,0,0⟩,⟨thread 1,5,0,0⟩,⟨thread 1,6,0,0⟩] : List ProgramPoint).Nodup
  decide

#print axioms execution_complete
#print axioms positive_source
#print axioms positive_points
end PTX.Model.Tests.MessagePassing
