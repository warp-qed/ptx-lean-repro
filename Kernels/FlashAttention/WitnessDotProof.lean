
import Kernels.FlashAttention.WitnessPrefixProof
namespace FlashAttention.Witness
open PTX.Model

noncomputable def dotData (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (key : Fin p.n.toNat) (d : Fin p.d.toNat) :
    Dot.IterationData :=
  ⟨q row d,k key d,
    bufferAccess p .q ⟨row.val*p.d.toNat+d.val,matrix_cell_lt row.isLt d.isLt⟩ (q row d) (pre.noWrap .q),
    bufferAccess p .k ⟨key.val*p.d.toNat+d.val,matrix_cell_lt key.isLt d.isLt⟩ (k key d) (pre.noWrap .k)⟩

noncomputable def dotHistory (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (key : Fin p.n.toNat) :
    Nat → List Dot.IterationData
  | 0=>[]
  | count+1=>
    if h : count<p.d.toNat then dotData p initial q k v alpha pre row key ⟨count,h⟩::
      dotHistory p initial q k v alpha pre row key count
    else dotHistory p initial q k v alpha pre row key count

theorem dot_history_length (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (key : Fin p.n.toNat)
    (count : Nat) (bound : count≤p.d.toNat) :
    (dotHistory p initial q k v alpha pre row key count).length=count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have less : count<p.d.toNat:=by omega
    simp only [dotHistory,less,reduceDIte,List.length_cons,ih (by omega)]

theorem dot_history_accumulator (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (key : Fin p.n.toNat)
    (count : Nat) (bound : count≤p.d.toNat) :
    Dot.historyAccumulator (dotHistory p initial q k v alpha pre row key count)=Dot.partialDot p q k row key count := by
  induction count with
  | zero=>simp [dotHistory,Dot.historyAccumulator,Dot.partial_dot_zero]
  | succ count ih=>
    have less : count<p.d.toNat:=by omega
    simp only [dotHistory,less,reduceDIte,Dot.historyAccumulator,dotData,ih (by omega)]
    exact (Dot.partial_dot_step p q k row key count less).symm

theorem dot_history_valid (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (entry : MachineState)
    (entryQuery : entry.query=key.val*readsPerKey p)
    (count : Nat) (bound : count≤p.d.toNat) :
    Dot.HistoryValid (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))
      (dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key count) := by
  induction count with
  | zero=>trivial
  | succ count ih=>
    have less : count<p.d.toNat:=by omega
    have previousValid:=ih (by omega)
    let earlier:=dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key count
    have length : earlier.length=count:=dot_history_length p initial q k v alpha pre _ key count (by omega)
    have metadata:=Dot.history_metadata (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))
      earlier previousValid
    have query : (Dot.historyState p thread entry p.d
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) earlier).query=
      key.val*readsPerKey p+2*count := by rw [metadata.1,entryQuery,length]
    dsimp only [earlier] at query length
    simp only [dotHistory,less,reduceDIte,Dot.HistoryValid]
    refine ⟨previousValid,?_,?_,?_,?_,?_⟩
    · simpa only [length] using less
    · simpa only [dotData,query] using oracle_q p q k v alpha thread hr hc key ⟨count,less⟩
    · simpa only [dotData,query] using oracle_k p q k v alpha thread hr hc key ⟨count,less⟩
    · simpa only [Dot.pointer_after_cell,length,dotData] using
        buffer_access_valid p initial q k v alpha pre thread .q
          ⟨row p thread*p.d.toNat+count,matrix_cell_lt hr less⟩ (q ⟨row p thread,hr⟩ ⟨count,less⟩)
    · simpa only [Dot.pointer_after_cell,length,dotData] using
        buffer_access_valid p initial q k v alpha pre thread .k
          ⟨key.val*p.d.toNat+count,matrix_cell_lt key.isLt less⟩ (k key ⟨count,less⟩)

theorem run_dot (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (key : Fin p.n.toNat) (entryStep : Nat) (entry : MachineState)
    (runEntry : runState (initial:=initial) p profile thread (oracle p q k v alpha thread) entryStep=entry)
    (entryQuery : entry.query=key.val*readsPerKey p)
    (base : Dot.LoopInvariant entry p.d 0 0
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat))) :
    ∃ score : MachineState,
      runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (entryStep+9*p.d.toNat+2)=score ∧
      score.pc=50 ∧ score.status=.running ∧ score.query=key.val*readsPerKey p+2*p.d.toNat ∧
      score.registers 27=some (.real .f32 (dot p q k ⟨row p thread,hr⟩ key)) ∧
      ∀ r : Register,Outer.DotPreserved r → score.registers r=entry.registers r := by
  let history:=dotHistory p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat
  have length : history.length=p.d.toNat:=dot_history_length p initial q k v alpha pre _ key _ (by omega)
  have valid:=dot_history_valid p initial q k v alpha pre thread hr hc key entry entryQuery p.d.toNat (by omega)
  have inv:=Dot.history_invariant (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d _ _ base history valid
  have historyRun:=Dot.run_history_of_valid (initial:=initial) p profile thread (oracle p q k v alpha thread) entryStep entry p.d _ _
    base runEntry history valid
  rw [length] at historyRun
  have counter : (Dot.historyState p thread entry p.d
      (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history).registers 10=
      some (.bits 32 (BitVec.ofNat 32 p.d.toNat)) := by simpa only [length] using inv.counter
  have guardRun:=Dot.loop_guard_of_prefix (initial:=initial) p profile thread (oracle p q k v alpha thread) _ p.d p.d.toNat
    (entryStep+9*p.d.toNat) inv.pc inv.running counter inv.inner historyRun
  let score:=Dot.loopGuarded (Dot.historyState p thread entry p.d
    (elementAddress p .q (row p thread*p.d.toNat)) (elementAddress p .k (key.val*p.d.toNat)) history) p.d p.d.toNat
  have acc:=dot_history_accumulator p initial q k v alpha pre ⟨row p thread,hr⟩ key p.d.toNat (by omega)
  rw [Dot.partial_dot_final] at acc
  change Dot.historyAccumulator history=dot p q k ⟨row p thread,hr⟩ key at acc
  have clockFrame:=Dot.history_metadata (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d _ _ history valid
  refine ⟨score,guardRun,?_,?_,?_,?_,?_⟩
  · simp [score,Dot.loopGuarded,Dot.loop_guard_at_limit]
  · simpa only [score,Dot.loopGuarded,Dot.loop_guard_at_limit,reduceIte,Dot.loopCompared,
      MachineState.write,MachineState.advance] using inv.running
  · simp only [score,Dot.loopGuarded,Dot.loop_guard_at_limit,reduceIte,Dot.loopCompared,
      MachineState.write,MachineState.advance]
    rw [clockFrame.1,entryQuery,length]
  · exact (Outer.dot_guard_register_frame _ p.d p.d.toNat 27 (by decide)).trans
      (by simpa only [acc] using inv.accumulator)
  · intro r preserved
    obtain ⟨h0,h10,h19,h20,h27,h28,h29⟩:=preserved
    exact (Outer.dot_guard_register_frame _ p.d p.d.toNat r h0).trans
      (Dot.history_register_frame (initial:=initial) p thread (oracle p q k v alpha thread) entry p.d _ _ history valid
        r h0 h28 h29 h27 h19 h20 h10)

#print axioms dot_history_length
#print axioms dot_history_accumulator
#print axioms dot_history_valid
#print axioms run_dot
end FlashAttention.Witness
