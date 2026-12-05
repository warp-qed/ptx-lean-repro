
import Kernels.FlashAttention.WitnessIterationProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer

theorem run_outer_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∀ count,count≤p.n.toNat →
      ∃ next : MachineState,
        runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p count)=next ∧
        next.pc=35 ∧ next.status=.running ∧ next.query=count*readsPerKey p ∧
        LoopRegisters p alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ count next ∧
        (count=0 ∨ Online.OnlineInvariant next (scoresFor p q k alpha ⟨row p thread,hr⟩)
          (valuesFor p v ⟨col p thread,hc⟩) count) := by
  intro count bound
  induction count with
  | zero=>
    obtain ⟨entry,entryRun,entryPC,entryRunning,entryQuery,registers⟩:=
      witness_initial_entry p profile initial q k v alpha pre thread hr hc
    exact ⟨entry,entryRun,entryPC,entryRunning,by simpa using entryQuery,registers,Or.inl rfl⟩
  | succ count ih=>
    obtain ⟨previous,runPrevious,previousPC,previousRunning,previousQuery,registers,invariant⟩:=ih (by omega)
    have active : count<p.n.toNat:=by omega
    obtain ⟨next,runNext,nextPC,nextRunning,nextQuery,nextRegisters,nextInvariant⟩:=
      run_iteration p profile initial q k v alpha pre thread hr hc ⟨count,active⟩
        (loopTime p count) previous runPrevious previousPC previousRunning previousQuery registers invariant
    exact ⟨next,runNext,nextPC,nextRunning,nextQuery,nextRegisters,Or.inr nextInvariant⟩

theorem run_active (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∃ division : MachineState,
      division.pc=71 ∧ division.status=.running ∧
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p p.n.toNat+2)=division ∧
      let value:=attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p p.n.toNat+5)=
        exitResult p thread (outputResult p thread (division.advance.write 26 (.real .f32 value))
          (bufferAccess p .o (outputCell p thread hr hc) value (pre.noWrap .o))) := by
  have hrow:=row_active_of_lt p thread pre.rowNoWrap hr
  have hcol:=col_active_of_lt p thread pre.colNoWrap hc
  have nonzero:=active_keys_nonzero p initial q k v alpha pre thread hrow hcol
  have hne : p.n≠0:=by simpa [keyZero,integerCompare] using nonzero
  have positive : 0<p.n.toNat := by
    by_contra hn
    have hz : p.n=0:=by apply BitVec.eq_of_toNat_eq;change p.n.toNat=0;omega
    exact hne hz
  obtain ⟨last,runLast,lastPC,lastRunning,lastQuery,registers,invariant⟩:=
    run_outer_prefix p profile initial q k v alpha pre thread hr hc p.n.toNat (by omega)
  obtain ⟨maximum,hm,hl,ho⟩:=invariant.resolve_left (Nat.ne_of_gt positive)
  let division:=loopGuarded last p.n p.n.toNat
  have runDivision:=loop_guard_of_prefix (initial:=initial) p profile thread (oracle p q k v alpha thread) last p.n p.n.toNat
    (loopTime p p.n.toNat) lastPC lastRunning registers.counter registers.keys runLast
  have divisionPC : division.pc=71 := by simp [division,loopGuarded,Dot.loop_guard_at_limit]
  have divisionRunning : division.status=.running := by
    simpa only [division,loopGuarded,Dot.loop_guard_at_limit,reduceIte,loopCompared,
      MachineState.write,MachineState.advance] using lastRunning
  have divisionDenominator : division.registers 25=some (.real .f32
      (FlashAttention.normalizer (scoresFor p q k alpha ⟨row p thread,hr⟩) p.n.toNat maximum)) :=
    (guard_register_frame last p.n p.n.toNat 25 (by decide)).trans hl
  have divisionNumerator : division.registers 26=some (.real .f32
      (FlashAttention.numerator (scoresFor p q k alpha ⟨row p thread,hr⟩)
        (valuesFor p v ⟨col p thread,hc⟩) p.n.toNat maximum)) :=
    (guard_register_frame last p.n p.n.toNat 26 (by decide)).trans ho
  have divisionOutput : division.registers 21=some (.bits 64
      (elementAddress p .o (row p thread*p.d.toNat+col p thread))) :=
    (guard_register_frame last p.n p.n.toNat 21 (by decide)).trans registers.output
  have runFinal:=finish_of_division p profile initial q k v alpha pre thread (oracle p q k v alpha thread)
    (loopTime p p.n.toNat+2) division ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ maximum
    runDivision divisionPC divisionRunning divisionNumerator divisionDenominator divisionOutput
  refine ⟨division,divisionPC,divisionRunning,runDivision,?_⟩
  have index : loopTime p p.n.toNat+2+3=loopTime p p.n.toNat+5:=by omega
  rw [index] at runFinal
  exact runFinal

theorem active_exited (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (loopTime p p.n.toNat+5)).status=.exited := by
  obtain ⟨division,_,_,_,runFinal⟩:=run_active p profile initial q k v alpha pre thread hr hc
  rw [runFinal]
  rfl

#print axioms run_outer_prefix
#print axioms run_active
#print axioms active_exited

theorem row_out_exited (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) (outside : rowInactive p thread p.m=true) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 19).status=.exited := by
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have hm : start.registers 1=some (.bits 32 p.m):=parameter_prefix_register p thread answers 4
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1 hm coordinatesRun
  have coordinateFrame:=coordinate_prefix_frame p thread start 8 (by omega)
  have rowPC : (afterRowGuard p thread start p.m).pc=73 := by simp [afterRowGuard,outside]
  have rowRunning : (afterRowGuard p thread start p.m).status=.running := by
    simpa only [afterRowGuard,outside,reduceIte,afterRowCompare,MachineState.write,MachineState.advance] using
      coordinateFrame.2.1.trans parameterFrame.2.1
  have finished : runState (initial:=initial) p profile thread O 19=exitResult p thread (afterRowGuard p thread start p.m) :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 18
      _ _ (.scalar .exit) rowRun rowRunning (by rw [rowPC];rfl) rfl
  rw [finished]
  rfl

theorem col_out_exited (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p)) (rowActive : rowInactive p thread p.m=false)
    (outside : colInactive p thread p.d=true) :
    (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) 21).status=.exited := by
  let O:=oracle p q k v alpha thread
  let answers:=parameterArguments p alpha
  let start:=parameterPrefix p thread answers 8
  have runStart : runState (initial:=initial) p profile thread O 8=start:=witness_parameter_prefix p profile initial q k v alpha pre thread 8 (by omega)
  have parameterFrame:=parameter_prefix_frame p thread answers 8 (by omega)
  have hm : start.registers 1=some (.bits 32 p.m):=parameter_prefix_register p thread answers 4
  have hd : start.registers 3=some (.bits 32 p.d):=parameter_prefix_register p thread answers 6
  have coordinatesRun:=run_coordinates (initial:=initial) p profile thread O start runStart parameterFrame.1 parameterFrame.2.1 8 (by omega)
  have rowRun:=row_guard_of_coordinate_prefix (initial:=initial) p profile thread O start p.m parameterFrame.1 parameterFrame.2.1 hm coordinatesRun
  have colRun:=col_guard_of_row_prefix (initial:=initial) p profile thread O start p.m p.d parameterFrame.1 parameterFrame.2.1 hd rowActive rowRun
  have coordinateFrame:=coordinate_prefix_frame p thread start 8 (by omega)
  have colPC : (afterColGuard p thread start p.m p.d).pc=73 := by simp [afterColGuard,outside]
  have colRunning : (afterColGuard p thread start p.m p.d).status=.running := by
    simpa only [afterColGuard,outside,reduceIte,afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,
      afterRowCompare,MachineState.write,MachineState.advance] using coordinateFrame.2.1.trans parameterFrame.2.1
  have finished : runState (initial:=initial) p profile thread O 21=exitResult p thread (afterColGuard p thread start p.m p.d) :=
    MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 20
      _ _ (.scalar .exit) colRun colRunning (by rw [colPC];rfl) rfl
  rw [finished]
  rfl

def steps (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  if rowInactive p thread p.m then 19
  else if colInactive p thread p.d then 21
  else Outer.loopTime p p.n.toNat+5

noncomputable def execution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) :
    ExecutionCandidate (kernel p profile initial) :=
  ⟨fun thread=>oracle p q k v alpha thread,steps p⟩

/-- Every input satisfying the original Pre has a finite completed actual
execution. Consistency of this same candidate remains a separate obligation. -/
theorem execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    (execution p profile initial q k v alpha).Complete := by
  intro thread
  change (runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (steps p thread)).status=.exited
  cases hrow : rowInactive p thread p.m with
  | true=>
    simp only [steps,hrow,reduceIte]
    exact row_out_exited p profile initial q k v alpha pre thread hrow
  | false=>
    cases hcol : colInactive p thread p.d with
    | true=>
      simp only [steps,hrow,hcol,Bool.false_eq_true,reduceIte]
      exact col_out_exited p profile initial q k v alpha pre thread hrow hcol
    | false=>
      simp only [steps,hrow,hcol,Bool.false_eq_true,reduceIte]
      exact active_exited p profile initial q k v alpha pre thread
        (active_row_lt p thread pre.rowNoWrap hrow) (active_col_lt p thread pre.colNoWrap hcol)

#print axioms row_out_exited
#print axioms col_out_exited
#print axioms execution_complete

end FlashAttention.Witness
