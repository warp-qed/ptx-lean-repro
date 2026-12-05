import Kernels.AmpereTiledMatmul.WitnessMmaProtocolProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Source notation for the actual two load records: record construction
depends on the input state's pc only; the theorem below locates these exact
records in the interpreter graph. false=A.x4, true=B.x2. -/
noncomputable def sourceLdRecord (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool) : LdMatrixRecord:=
  if side then (bData p c slice).record {MachineState.initial (geometry p) c.thread with pc:=83}
  else (aData p c slice).record {MachineState.initial (geometry p) c.thread with pc:=82}

def sourceLdPoint (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (side : Bool) : ProgramPoint:=
  ⟨(geometry p).threadId c.thread,(if side then 84 else 83)+15*slice.val,0,0⟩

theorem actual_ld_control (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (index : Nat) (s next : MachineState) (spec : LdMatrixInstruction)
    (data : MachineState.LdMatrixData spec)
    (before : index≤(observed p profile c.initial c.a c.b c.pre).execution.steps c.thread)
    (reached : runState p profile c.thread
      ((observed p profile c.initial c.a c.b c.pre).execution.oracle c.thread) index=next)
    (valid : data.Valid s next (geometry p) c.thread (memory p)
      ((observed p profile c.initial c.a c.b c.pre).execution.oracle c.thread)) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix? id=some
        (⟨(geometry p).threadId c.thread,s.instruction,0,0⟩,data.record s) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have member : data.controlEvent s (geometry p) c.thread∈next.events:=by
    rw [valid.nextState]
    exact data.control_mem s (geometry p) c.thread
  obtain ⟨id,actual⟩:=observed_event_of_prefix e
    (kernel_admitted p profile c.initial c.a c.b c.pre) c.thread index before next reached _ member
  refine ⟨id,?_⟩
  intro rf co sc
  have here:=actual rf co sc
  change (e.toGraph rf co sc).ldMatrix? id=some
    (⟨(geometry p).threadId c.thread,s.instruction,0,0⟩,data.record s)
  simp only [ExecutionGraph.ldMatrix?,here,MachineState.LdMatrixData.controlEvent]

/-- Both actual control records in every original-Pre active slice, in the
same complete observed graph; no Consistent or ldMatrix protocol premise. -/
theorem actual_slice_ld_events (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) :
    ∃ idA idB,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix? idA=some
        (sourceLdPoint p c slice false,sourceLdRecord p c slice false) ∧
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).ldMatrix? idB=some
        (sourceLdPoint p c slice true,sourceLdRecord p c slice true) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let accumulator:=partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  have oracleEq : e.execution.oracle c.thread=chosenOracle p c defaultTail:=by
    simp only [e,observed,execution,c.active,↓reduceDIte,contextEq]
  have steps : e.execution.steps c.thread=96+15*(p.k.toNat/16):=by
    change (if tileInactive p c.thread p.m p.n then 21 else 96+15*(p.k.toNat/16))=_
    rw [c.active]
    rfl
  obtain ⟨state,runBoundary,boundary⟩:=actual_k_history p profile c defaultTail slice.val (Nat.le_of_lt slice.isLt)
  obtain ⟨published,runPublished,publishedPC,publishedStatus,publishedQuery,publishedClock,publishedRegs,_⟩:=
    actual_slice_publication p profile c defaultTail slice (75+15*slice.val) state accumulator
      runBoundary boundary.pc boundary.status boundary.query boundary.registers
  let afterA:=(aData p c slice).next published (geometry p) c.thread
  let afterB:=loadedMatrices p c slice published
  have frameA:=load_a_control p c.thread (aData p c slice) published
  have afterAPC : afterA.pc=83:=by
    have first:=frameA.1
    change afterA.pc=published.pc+1 at first
    omega
  have afterAQuery : afterA.query=15+26*slice.val:=by
    have last:=frameA.2.2.2
    change afterA.query=published.query+13 at last
    omega
  have afterARegs:=LoopRegisters.after_ldMatrix p c.thread (inputs p) _ _
    (counterAt 0 slice.val) accumulator published publishedRegs
      loadAInstruction (aData p c slice) load_a_destinations
  have validA:=(a_data_valid p c defaultTail slice published publishedQuery publishedRegs.aRow)
  have validB:=(b_data_valid p c defaultTail slice afterA afterAQuery afterARegs.bRow)
  have runA : runState p profile c.thread (chosenOracle p c defaultTail) (83+15*slice.val)=afterA:=by
    have next:=MachineState.run_step_of_eval program (geometry p) c.thread profile (memory p)
      (chosenOracle p c defaultTail) (75+15*slice.val+7) published afterA (.ldMatrix loadAInstruction)
      runPublished publishedStatus (by rw [publishedPC];exact load_a_source_fetch)
      (eval_a_matrix p c defaultTail slice published publishedQuery publishedRegs.aRow)
    have time : 75+15*slice.val+7+1=83+15*slice.val:=by omega
    simpa only [time] using next
  obtain ⟨runLoaded,_,_,_,_,_⟩:=
    actual_matrix_prefix p profile c defaultTail slice (75+15*slice.val+7) published
      (counterAt 0 slice.val) accumulator runPublished publishedPC publishedStatus publishedQuery publishedRegs
  have runB : runState p profile c.thread (chosenOracle p c defaultTail) (84+15*slice.val)=afterB:=by
    have time : 75+15*slice.val+7+2=84+15*slice.val:=by omega
    simpa only [time] using runLoaded
  have clockA : published.instruction=83+15*slice.val:=by
    rw [publishedClock,boundary.clock]
    omega
  have clockB : afterA.instruction=84+15*slice.val:=by
    have advance:=frameA.2.1
    change afterA.instruction=published.instruction+1 at advance
    omega
  have runAActual : runState p profile c.thread (e.execution.oracle c.thread) (83+15*slice.val)=afterA:=by
    rw [oracleEq];exact runA
  have runBActual : runState p profile c.thread (e.execution.oracle c.thread) (84+15*slice.val)=afterB:=by
    rw [oracleEq];exact runB
  have validAActual : (aData p c slice).Valid published afterA (geometry p) c.thread (memory p)
      (e.execution.oracle c.thread):=by rw [oracleEq];exact validA
  have validBActual : (bData p c slice).Valid afterA afterB (geometry p) c.thread (memory p)
      (e.execution.oracle c.thread):=by rw [oracleEq];exact validB
  have boundA : 83+15*slice.val≤e.execution.steps c.thread:=by rw [steps];have h:=slice.isLt;omega
  have boundB : 84+15*slice.val≤e.execution.steps c.thread:=by rw [steps];have h:=slice.isLt;omega
  obtain ⟨idA,foundA⟩:=actual_ld_control p profile c (83+15*slice.val) published afterA
    loadAInstruction (aData p c slice) boundA runAActual validAActual
  obtain ⟨idB,foundB⟩:=actual_ld_control p profile c (84+15*slice.val) afterA afterB
    loadBInstruction (bData p c slice) boundB runBActual validBActual
  have recordA : (aData p c slice).record published=sourceLdRecord p c slice false:=by
    simp only [sourceLdRecord,Bool.false_eq_true,ite_false,MachineState.LdMatrixData.record,publishedPC]
  have recordB : (bData p c slice).record afterA=sourceLdRecord p c slice true:=by
    simp only [sourceLdRecord,ite_true,MachineState.LdMatrixData.record,afterAPC]
  refine ⟨idA,idB,?_⟩
  intro rf co sc
  constructor
  · simpa only [clockA,recordA,sourceLdPoint,Bool.false_eq_true,ite_false] using foundA rf co sc
  · simpa only [clockB,recordB,sourceLdPoint,ite_true] using foundB rf co sc

#print axioms actual_ld_control
#print axioms actual_slice_ld_events
end AmpereTiledMatmul.Witness
