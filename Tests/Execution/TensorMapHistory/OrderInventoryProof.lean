import Tests.Execution.TensorMapHistory.ProjectionProof
import Tests.Execution.TensorMapHistory.IdentityProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- Exact source-derived ordinal facts, not extra order between the two
same-instruction issue slots. Program order still uses ProgramPoint.before. -/
def producerPosition (id : Nat) (p : ProgramPoint) : Prop :=
  (p.instruction≤3 ∧ p.phase=0 ∧ id=1+p.instruction) ∨
    (p.instruction=3 ∧ p.phase=1 ∧ id=5) ∨
    (4≤p.instruction ∧ p.phase=0 ∧ id=2+p.instruction)

theorem producer_program_location (id : Nat) (p : ProgramPoint)
    (selected : projectionAt Event.programPoint producerCore id=some p) :
    p.thread=thread 0 ∧ producerPosition id p := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | restIndex)))))))) <;>
    simp_all [projectionAt,Event.programPoint,EventOrigin.programPoint,producerCore,producerEvents,
      producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,
      MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
      producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
      MachineState.emitMemory,MachineState.write]
  all_goals subst p;simp [producerPosition,thread]

theorem consumer_program_location (first second : BitVec 64) (id : Nat) (p : ProgramPoint)
    (selected : projectionAt Event.programPoint (consumerCore first second) id=some p) :
    p.phase=0 ∧ p.thread=thread 1 ∧
      ((p.instruction≤6 ∧ (p.slot=0 ∨ p.instruction=6 ∧ p.slot=1) ∧ id=1+p.instruction+p.slot) ∨
        (p.instruction=7 ∧ id=15) ∨ (9≤p.instruction ∧ id=p.instruction+7)) := by
  rcases id with  _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | (restIndex))))))))))))))))))))) <;>
    simp_all [projectionAt,Event.programPoint,EventOrigin.programPoint,consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]
  all_goals subst p;simp [thread]

theorem actual_program_location (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (p : ProgramPoint)
    (selected : (w.graph (.stream (history profile first second) memoryPlan)).programPoint id=some p) :
    (p.thread=thread 0 ∧ producerPosition id p) ∨
      (p.phase=0 ∧ p.thread=thread 1 ∧
        ((p.instruction≤6 ∧ (p.slot=0 ∨ p.instruction=6 ∧ p.slot=1) ∧ id=170+p.instruction+p.slot) ∨
          (p.instruction=7 ∧ id=184) ∨ (9≤p.instruction ∧ id=176+p.instruction))) := by
  change projectionAt Event.programPoint
    (w.graph (.stream (history profile first second) memoryPlan)).events id=some p at selected
  rw [actual_history_projection Event.programPoint (by intros;rfl)] at selected
  split at selected
  · exact Or.inl (producer_program_location id p selected)
  · split at selected
    · cases selected
    · split at selected
      · obtain ⟨phase,owner,positions⟩:=consumer_program_location first second _ p selected
        refine Or.inr ⟨phase,owner,?_⟩
        rcases positions with ⟨pc,slot,index⟩ | ⟨pc,index⟩ | ⟨pc,index⟩
        · exact Or.inl ⟨pc,slot,by omega⟩
        · exact Or.inr (Or.inl ⟨pc,by omega⟩)
        · exact Or.inr (Or.inr ⟨pc,by omega⟩)
      · cases selected

theorem actual_po_forward (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat)
    (ordered : (w.graph (.stream (history profile first second) memoryPlan)).po x y) : x<y := by
  obtain ⟨p,q,left,right,same,earlier⟩:=ordered
  have positionP:=actual_program_location w profile first second x p left
  have positionQ:=actual_program_location w profile first second y q right
  have distinct : thread 0≠thread 1:=by decide
  rcases positionP with ⟨ownerP,positionsP⟩ | ⟨phaseP,ownerP,positionsP⟩ <;>
    rcases positionQ with ⟨ownerQ,positionsQ⟩ | ⟨phaseQ,ownerQ,positionsQ⟩
  · rcases positionsP with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      rcases positionsQ with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · exact False.elim (distinct (ownerP.symm.trans (same.trans ownerQ)))
  · exact False.elim (distinct (ownerQ.symm.trans (same.symm.trans ownerP)))
  · rcases positionsP with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases positionsQ with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

#print axioms actual_program_location
#print axioms actual_po_forward
end PTX.Model.Tests.TensorMapHistory
