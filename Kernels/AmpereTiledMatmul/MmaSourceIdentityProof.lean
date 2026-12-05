import Kernels.AmpereTiledMatmul.ActualSliceMmaEventProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem mma_program_point (g : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : Mma16816Record) (found : g.mma16816? id=some (point,record)) :
    g.programPoint id=some point := by
  cases eventHere : g.event? id with
  | none=>simp [ExecutionGraph.mma16816?,eventHere] at found
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp_all [ExecutionGraph.mma16816?,ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint]

theorem mma_same_point_records (g : ExecutionGraph SymbolicByte) (unique : g.uniqueProgramPoints)
    (first second : Nat) (point : ProgramPoint) (firstRecord secondRecord : Mma16816Record)
    (firstHere : g.mma16816? first=some (point,firstRecord))
    (secondHere : g.mma16816? second=some (point,secondRecord)) :
    first=second ∧ firstRecord=secondRecord := by
  have same:=unique first second point (mma_program_point g first point firstRecord firstHere)
    (mma_program_point g second point secondRecord secondHere)
  have records : (point,firstRecord)=(point,secondRecord):=
    Option.some.inj (firstHere.symm.trans (by rw [same];exact secondHere))
  exact ⟨same,congrArg Prod.snd records⟩

/-- Proof-only lookup of an actual MMA generation at a source point.
The default is outside the proven event domain; every use provides an event. -/
noncomputable def mmaPointGeneration (g : ExecutionGraph SymbolicByte)
    (matching : Mma16816Matching) (point : ProgramPoint) : Nat := by
  classical
  exact if present : ∃ id record,g.mma16816? id=some (point,record) then
    matching.generation (Classical.choose present) else 0

theorem mma_generation_of_actual (g : ExecutionGraph SymbolicByte) (matching : Mma16816Matching)
    (unique : g.uniqueProgramPoints) (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : g.mma16816? id=some (point,record)) :
    mmaPointGeneration g matching point=matching.generation id := by
  classical
  have present : ∃ actual otherRecord,g.mma16816? actual=some (point,otherRecord):=⟨id,record,found⟩
  obtain ⟨otherRecord,chosen⟩:=Classical.choose_spec present
  have same:=(mma_same_point_records g unique _ id point otherRecord record chosen found).1
  simp only [mmaPointGeneration,dif_pos present,same]

/-- An arbitrary actual record at this source slice is identified with the
real successful MMA data at that same point, so the proved operands apply. -/
theorem graph_source_mma_operands (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat) (record : Mma16816Record)
    (found : (w.graph e).mma16816? id=some (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,record)) :
    MmaInputFragments p initial a b pre thread active slice before record := by
  obtain ⟨input,output,d,actualId,runInput,_,valid,_,actual⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre e consistent complete w constraints thread active slice before
  have recordEq:=(mma_same_point_records (w.graph e) constraints.programPoints id actualId _ _ _ found actual).2
  rw [recordEq]
  exact consistent_actual_slice_mma_record_operands p profile initial a b pre e consistent complete w constraints
    thread active slice before input output d runInput valid

#print axioms mma_generation_of_actual
#print axioms graph_source_mma_operands
end AmpereTiledMatmul.Verification
