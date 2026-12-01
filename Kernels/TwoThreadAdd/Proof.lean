import Kernels.TwoThreadAdd.Kernel

namespace TwoThreadAdd
open PTX

def expectedTrace (p : Params) (t : Tid) (o : Oracle) : List Event :=
  [.read (address p .a t) (o 0),
   .read (address p .b t) (o 1),
   .write (address p .c t) (o 0 + o 1)]

theorem full_events (p : Params) (t : Tid) (o : Oracle) :
    (run program p t o 13).events = expectedTrace p t o := by
  rcases t with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl <;> rfl

theorem full_exited (p : Params) (t : Tid) (o : Oracle) :
    (run program p t o 13).exited = true := by rfl

theorem exited_steps (p : Params) (t : Tid) (o : Oracle)
    (n : Fin (program.length + 1))
    (h : (run program p t o n.val).exited = true) : n.val = 13 := by
  rcases n with ⟨n, hn⟩
  change n < 14 at hn
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases casesN with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  all_goals subst n
  all_goals simp [run, program, step] at h ⊢

theorem complete_events (p : Params) (e : Execution program)
    (h : Complete program p e) (t : Tid) :
    (history program p e t).events = expectedTrace p t (e.oracle t) := by
  have hs := exited_steps p t (e.oracle t) (e.steps t) (h t)
  simp only [history, hs, full_events]

theorem all_events (p : Params) (e : Execution program)
    (h : Complete program p e) :
    allEvents program p e =
      expectedTrace p 0 (e.oracle 0) ++ expectedTrace p 1 (e.oracle 1) := by
  simp only [allEvents, complete_events p e h]

theorem write_cases (p : Params) (e : Execution program)
    (h : Complete program p e) (addr : Nat) (v : Word)
    (hw : Event.write addr v ∈ allEvents program p e) :
    (addr = address p .c 0 ∧ v = e.oracle 0 0 + e.oracle 0 1) ∨
    (addr = address p .c 1 ∧ v = e.oracle 1 0 + e.oracle 1 1) := by
  simpa [all_events p e h, expectedTrace] using hw

theorem no_input_write (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program) (he : Complete program p e)
    (buf : Buffer) (hb : buf ≠ .c) (t : Tid) (v : Word) :
    Event.write (address p buf t) v ∉ allEvents program p e := by
  intro hw
  rcases write_cases p e he _ _ hw with hw | hw
  · exact hb (hp.separated buf t .c 0 hw.1).1
  · exact hb (hp.separated buf t .c 1 hw.1).1

theorem read_a_member (p : Params) (e : Execution program)
    (he : Complete program p e) (t : Tid) :
    Event.read (address p .a t) (e.oracle t 0) ∈ allEvents program p e := by
  rcases t with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl <;> simp [all_events p e he, expectedTrace]

theorem read_b_member (p : Params) (e : Execution program)
    (he : Complete program p e) (t : Tid) :
    Event.read (address p .b t) (e.oracle t 1) ∈ allEvents program p e := by
  rcases t with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl <;> simp [all_events p e he, expectedTrace]

theorem oracle_a (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program)
    (hc : Consistent program p initial e) (he : Complete program p e) (t : Tid) :
    e.oracle t 0 = a t := by
  rcases hc.1 _ _ (read_a_member p e he t) with hr | hw
  · exact hr.trans (hp.inputA t)
  · exact False.elim (no_input_write p initial a b hp e he .a (by decide) t _ hw)

theorem oracle_b (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program)
    (hc : Consistent program p initial e) (he : Complete program p e) (t : Tid) :
    e.oracle t 1 = b t := by
  rcases hc.1 _ _ (read_b_member p e he t) with hr | hw
  · exact hr.trans (hp.inputB t)
  · exact False.elim (no_input_write p initial a b hp e he .b (by decide) t _ hw)

theorem output_member (p : Params) (e : Execution program)
    (he : Complete program p e) (t : Tid) :
    Event.write (address p .c t) (e.oracle t 0 + e.oracle t 1) ∈ allEvents program p e := by
  rcases t with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl <;> simp [all_events p e he, expectedTrace]

theorem output_unique (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program) (he : Complete program p e)
    (t : Tid) (v : Word)
    (hw : Event.write (address p .c t) v ∈ allEvents program p e) :
    v = e.oracle t 0 + e.oracle t 1 := by
  rcases write_cases p e he _ _ hw with hw | hw
  · have ht := (hp.separated .c t .c 0 hw.1).2
    simpa [ht] using hw.2
  · have ht := (hp.separated .c t .c 1 hw.1).2
    simpa [ht] using hw.2

/-- Universal theorem: all inputs, all oracle answers, all complete consistent candidates. -/
theorem kernel_correct (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program)
    (hc : Consistent program p initial e) (he : Complete program p e) :
    Post p a b (observe e) := by
  intro t
  have ho := hc.2.1 _ _ (output_member p e he t)
    (fun v hv => output_unique p initial a b hp e he t v hv)
  change e.observed (address p .c t) = a t + b t
  rw [ho, oracle_a p initial a b hp e hc he t, oracle_b p initial a b hp e hc he t]

def witness (p : Params) (initial : Mem) (a b : Tid → Word) : Execution program where
  oracle := fun t k => if k = 0 then a t else b t
  steps := fun _ => ⟨13, by decide⟩
  observed := fun addr =>
    if addr = address p .c 0 then a 0 + b 0
    else if addr = address p .c 1 then a 1 + b 1
    else initial addr

theorem witness_complete (p : Params) (initial : Mem) (a b : Tid → Word) :
    Complete program p (witness p initial a b) := by
  intro t
  exact full_exited p t _

theorem witness_consistent (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) :
    Consistent program p initial (witness p initial a b) := by
  have he := witness_complete p initial a b
  have hne : address p .c 1 ≠ address p .c 0 := by
    intro h
    have ht := (hp.separated .c 1 .c 0 h).2
    exact (by decide : (1 : Tid) ≠ 0) ht
  constructor
  · intro addr v hr
    rw [all_events p (witness p initial a b) he] at hr
    simp [expectedTrace, witness] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hp.inputA 0).symm
    · exact Or.inl (hp.inputB 0).symm
    · exact Or.inl (hp.inputA 1).symm
    · exact Or.inl (hp.inputB 1).symm
  · constructor
    · intro addr v hw _
      rcases write_cases p _ he _ _ hw with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · simpa [witness] using hv.symm
      · simpa [witness, hne] using hv.symm
    · intro addr hn
      have h0 : addr ≠ address p .c 0 := by
        intro h
        exact hn (a 0 + b 0) (by simpa [h, witness] using output_member p _ he 0)
      have h1 : addr ≠ address p .c 1 := by
        intro h
        exact hn (a 1 + b 1) (by simpa [h, witness] using output_member p _ he 1)
      simp [witness, h0, h1]

theorem completed_execution_exists (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) :
    ∃ e : Execution program, Consistent program p initial e ∧ Complete program p e := by
  exact ⟨witness p initial a b, witness_consistent p initial a b hp,
    witness_complete p initial a b⟩

#print axioms kernel_correct
#print axioms completed_execution_exists


/-- A concrete layout demonstrates that Pre is satisfiable for arbitrary inputs. -/
def demoParams : Params := ⟨4096, 8192, 12288⟩

def demoInitial (a b : Tid → Word) : Mem := fun addr =>
  if addr = 4096 then a 0 else if addr = 4100 then a 1
  else if addr = 8192 then b 0 else if addr = 8196 then b 1
  else 0

theorem demo_pre (a b : Tid → Word) : Pre demoParams (demoInitial a b) a b := by
  constructor
  · decide
  · intro buf t
    rcases t with ⟨n, hn⟩
    have ht : n = 0 ∨ n = 1 := by omega
    rcases ht with rfl | rfl <;> cases buf <;> simp [address, Params.base, demoParams]
  · intro buf t buf' t' heq
    rcases t with ⟨n, hn⟩
    rcases t' with ⟨m, hm⟩
    have ht : n = 0 ∨ n = 1 := by omega
    have ht' : m = 0 ∨ m = 1 := by omega
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      cases buf <;> cases buf' <;>
      simp_all [address, Params.base, demoParams]
  · intro t
    rcases t with ⟨n, hn⟩
    have ht : n = 0 ∨ n = 1 := by omega
    rcases ht with rfl | rfl <;> simp [demoInitial, address, Params.base, demoParams]
  · intro t
    rcases t with ⟨n, hn⟩
    have ht : n = 0 ∨ n = 1 := by omega
    rcases ht with rfl | rfl <;> simp [demoInitial, address, Params.base, demoParams]

theorem kernel_frame (p : Params) (initial : Mem) (e : Execution program)
    (hc : Consistent program p initial e) (he : Complete program p e)
    (addr : Nat) (hout : ∀ t, addr ≠ address p .c t) :
    observe e addr = initial addr := by
  apply hc.2.2 addr
  intro v hv
  rcases write_cases p e he addr v hv with hw | hw
  · exact hout 0 hw.1
  · exact hout 1 hw.1

/-- An incorrect load oracle cannot pass consistency for a valid layout. -/
theorem wrong_input_rejected (p : Params) (initial : Mem) (a b : Tid → Word)
    (hp : Pre p initial a b) (e : Execution program)
    (he : Complete program p e) (t : Tid) (hwrong : e.oracle t 0 ≠ a t) :
    ¬ Consistent program p initial e := by
  intro hc
  exact hwrong (oracle_a p initial a b hp e hc he t)

theorem demo_execution_exists (a b : Tid → Word) :
    ∃ e : Execution program,
      Consistent program demoParams (demoInitial a b) e ∧
      Complete program demoParams e ∧ Post demoParams a b (observe e) := by
  obtain ⟨e, hc, he⟩ := completed_execution_exists _ _ a b (demo_pre a b)
  exact ⟨e, hc, he, kernel_correct _ _ a b (demo_pre a b) e hc he⟩

#print axioms demo_execution_exists
#print axioms kernel_frame

end TwoThreadAdd
