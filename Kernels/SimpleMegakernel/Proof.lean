import Kernels.SimpleMegakernel.Kernel

namespace SimpleMegakernel
open PTX

def expectedTrace (p : Params) (o : Oracle) : List Event :=
  [.rmw p.counter (o 0) (o 0 + 1)] ++
  if o 0 = 0 then [.store p.x 1]
  else if o 0 = 1 then [.store p.y 2] else []

def afterAtomic (p : Params) (o : Oracle) : State :=
  { pc := 4
    words := put (fun _ => 0) 0 (o 0)
    ptrs := put (put (put (fun _ => 0) 0 p.counter) 1 p.x) 2 p.y
    query := 1
    events := [.rmw p.counter (o 0) (o 0 + 1)] }

@[simp 2000] theorem run_four (p : Params) (o : Oracle) :
    run p o 4 = afterAtomic p o := by rfl

theorem run_after_exit (p : Params) (o : Oracle) (n k : Nat)
    (h : (run p o n).exited = true) : run p o (n+k) = run p o n := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run, ih, tick, h]

theorem zero_path (p : Params) (o : Oracle) (h0 : o 0 = 0) :
    (run p o 10).exited = true ∧ (run p o 10).events = expectedTrace p o := by
  simp [run, tick, step, program, put, expectedTrace, Params.base, h0]

theorem one_path (p : Params) (o : Oracle) (h1 : o 0 = 1) :
    (run p o 11).exited = true ∧ (run p o 11).events = expectedTrace p o := by
  simp [run, tick, step, program, put, expectedTrace, Params.base, h1]

theorem other_path (p : Params) (o : Oracle)
    (h0 : o 0 ≠ BitVec.ofNat 32 0) (h1 : o 0 ≠ BitVec.ofNat 32 1) :
    (run p o 10).exited = true ∧ (run p o 10).events = expectedTrace p o := by
  simp [run, tick, step, program, put, expectedTrace, Params.base,
    h0, h1]

theorem full_run (p : Params) (o : Oracle) :
    (run p o 15).exited = true ∧ (run p o 15).events = expectedTrace p o := by
  by_cases h0 : o 0 = 0
  · have h := zero_path p o h0
    have hs := run_after_exit p o 10 5 h.1
    change run p o 15 = run p o 10 at hs
    rw [hs]
    exact h
  · by_cases h1 : o 0 = 1
    · have h := one_path p o h1
      have hs := run_after_exit p o 11 4 h.1
      change run p o 15 = run p o 11 at hs
      rw [hs]
      exact h
    · have h := other_path p o h0 h1
      have hs := run_after_exit p o 10 5 h.1
      change run p o 15 = run p o 10 at hs
      rw [hs]
      exact h

theorem full_events (p : Params) (o : Oracle) :
    (run p o 15).events = expectedTrace p o := (full_run p o).2

theorem full_exited (p : Params) (o : Oracle) :
    (run p o 15).exited = true := (full_run p o).1

theorem run_normalized (p : Params) (o : Oracle) (n : Nat) :
    run p o n = run p o (min n 15) := by
  by_cases h : n ≤ 15
  · rw [Nat.min_eq_left h]
  · have hn : n = 15 + (n-15) := by omega
    rw [Nat.min_eq_right (by omega : 15 ≤ n), hn]
    exact run_after_exit p o 15 (n-15) (full_exited p o)

theorem complete_events (p : Params) (e : Execution) (he : Complete p e) (t : Tid) :
    (history p e t).events = expectedTrace p (e.oracle t) := by
  have hn : (e.steps t).val + (15 - (e.steps t).val) = 15 := by
    have hb := (e.steps t).isLt
    omega
  have hs := run_after_exit p (e.oracle t) (e.steps t).val
    (15 - (e.steps t).val) (he t)
  rw [hn] at hs
  change (run p (e.oracle t) (e.steps t).val).events = _
  rw [← hs, full_events]


def other (t : Tid) : Tid := ⟨1-t.val, by omega⟩

theorem other_ne (t : Tid) : other t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  simp [other] at hv
  omega

theorem atomic_member (p : Params) (e : Execution) (he : Complete p e) (t : Tid) :
    Event.rmw p.counter (ticket e t) (ticket e t + 1) ∈ (history p e t).events := by
  rw [complete_events p e he]
  simp [expectedTrace, ticket]

theorem atomic_values (p : Params) (e : Execution) (he : Complete p e)
    (t : Tid) (r w : Word)
    (hm : Event.rmw p.counter r w ∈ (history p e t).events) :
    r = ticket e t ∧ w = ticket e t + 1 := by
  rw [complete_events p e he] at hm
  simp only [expectedTrace, List.mem_append, List.mem_singleton] at hm
  rcases hm with h | h
  · have hh := Event.rmw.inj h
    exact ⟨hh.2.1, hh.2.2⟩
  · split at h
    · simp at h
    · split at h <;> simp at h

theorem source_first (first : Tid) (rf : Tid → Option Tid)
    (h : Earlier first (rf first) first) : rf first = none := by
  cases hr : rf first with
  | none => rfl
  | some src => simp [Earlier, hr, Before] at h

theorem source_other (first t : Tid) (rf : Tid → Option Tid) (ht : t ≠ first)
    (h : Earlier first (rf t) t ∧ NoSkipped first (rf t) t) :
    rf t = some first := by
  cases hr : rf t with
  | none =>
    have bad := h.2 first ⟨rfl, ht⟩
    simp [hr] at bad
  | some src =>
    have hs : src = first ∧ t ≠ first := by simpa [Earlier, hr, Before] using h.1
    rw [hs.1]

theorem ticket_first (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (he : Complete p e) (first : Tid) (rf : Tid → Option Tid)
    (ho : AtomicOrderOK p e first rf) (hv : AtomicValueAgreement p initial e rf) :
    ticket e first = 0 := by
  have hm := atomic_member p e he first
  have hr := source_first first rf (ho _ _ _ hm).1
  have hval := hv _ _ _ hm
  rw [hr] at hval
  exact hval.trans hp.counter_zero

theorem ticket_other (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (he : Complete p e) (first : Tid) (rf : Tid → Option Tid)
    (ho : AtomicOrderOK p e first rf) (hv : AtomicValueAgreement p initial e rf)
    (t : Tid) (ht : t ≠ first) : ticket e t = 1 := by
  have hm := atomic_member p e he t
  have hr := source_other first t rf ht (ho _ _ _ hm)
  have hval := hv _ _ _ hm
  rw [hr] at hval
  obtain ⟨old, hw⟩ := hval
  have hwv := (atomic_values p e he first old (ticket e t) hw).2
  rw [ticket_first p initial hp e he first rf ho hv] at hwv
  simpa using hwv

def Tickets (e : Execution) : Prop :=
  (ticket e 0 = 0 ∧ ticket e 1 = 1) ∨
  (ticket e 0 = 1 ∧ ticket e 1 = 0)

theorem tickets_of_rules (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (he : Complete p e) (first : Tid) (rf : Tid → Option Tid)
    (ho : AtomicOrderOK p e first rf) (hv : AtomicValueAgreement p initial e rf) :
    Tickets e := by
  rcases first with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl
  · exact Or.inl ⟨ticket_first p initial hp e he 0 rf ho hv,
      ticket_other p initial hp e he 0 rf ho hv 1 (by decide)⟩
  · exact Or.inr ⟨ticket_other p initial hp e he 1 rf ho hv 0 (by decide),
      ticket_first p initial hp e he 1 rf ho hv⟩

theorem consistent_tickets (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (hc : Consistent p initial e) (he : Complete p e) : Tickets e := by
  obtain ⟨first, rf, ho, hv, _, _⟩ := hc
  exact tickets_of_rules p initial hp e he first rf ho hv

theorem all_events (p : Params) (e : Execution) (he : Complete p e) :
    allEvents p e = expectedTrace p (e.oracle 0) ++ expectedTrace p (e.oracle 1) := by
  simp only [allEvents, complete_events p e he]

theorem thread_event_member (p : Params) (e : Execution) (t : Tid) (ev : Event)
    (hm : ev ∈ (history p e t).events) : ev ∈ allEvents p e := by
  rcases t with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl
  · exact List.mem_append.mpr (Or.inl hm)
  · exact List.mem_append.mpr (Or.inr hm)

theorem write_cases (p : Params) (e : Execution) (he : Complete p e)
    (ht : Tickets e) (addr : Nat) (v : Word) (hw : WriteAt (allEvents p e) addr v) :
    (addr = p.counter ∧ (v = 1 ∨ v = 2)) ∨
    (addr = p.x ∧ v = 1) ∨ (addr = p.y ∧ v = 2) := by
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  all_goals
    change e.oracle 0 0 = _ at h0
    change e.oracle 1 0 = _ at h1
    rcases hw with hs | ⟨old, ha⟩
    · rw [all_events p e he] at hs
      simp [expectedTrace, h0, h1] at hs
      rcases hs with hs | hs
      all_goals first | exact Or.inr (Or.inl hs) | exact Or.inr (Or.inr hs)
    · rw [all_events p e he] at ha
      simp [expectedTrace, h0, h1] at ha
      rcases ha with ha | ha
      all_goals
        apply Or.inl
        refine ⟨ha.1, ?_⟩
        first | exact Or.inl ha.2.2 | exact Or.inr ha.2.2

theorem cell_ne (p : Params) (initial : Mem) (hp : Pre p initial)
    {c d : Cell} (hcd : c ≠ d) : p.base c ≠ p.base d := by
  intro h
  exact hcd (hp.separated c d h)

theorem x_write_member (p : Params) (e : Execution) (he : Complete p e) (ht : Tickets e) :
    WriteAt (allEvents p e) p.x 1 := by
  apply Or.inl
  rcases ht with ⟨h0, _⟩ | ⟨_, h0⟩
  · apply thread_event_member p e 0
    rw [complete_events p e he]
    change e.oracle 0 0 = 0 at h0
    simp [expectedTrace, h0]
  · apply thread_event_member p e 1
    rw [complete_events p e he]
    change e.oracle 1 0 = 0 at h0
    simp [expectedTrace, h0]

theorem y_write_member (p : Params) (e : Execution) (he : Complete p e) (ht : Tickets e) :
    WriteAt (allEvents p e) p.y 2 := by
  apply Or.inl
  rcases ht with ⟨_, h1⟩ | ⟨h1, _⟩
  · apply thread_event_member p e 1
    rw [complete_events p e he]
    change e.oracle 1 0 = 1 at h1
    simp [expectedTrace, h1]
  · apply thread_event_member p e 0
    rw [complete_events p e he]
    change e.oracle 0 0 = 1 at h1
    simp [expectedTrace, h1]

theorem x_value_unique (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (he : Complete p e) (ht : Tickets e) (v : Word)
    (hw : WriteAt (allEvents p e) p.x v) : v = 1 := by
  rcases write_cases p e he ht p.x v hw with hw | hw | hw
  · exact False.elim (cell_ne p initial hp (by decide : Cell.x ≠ .counter) hw.1)
  · exact hw.2
  · exact False.elim (cell_ne p initial hp (by decide : Cell.x ≠ .y) hw.1)

theorem y_value_unique (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (he : Complete p e) (ht : Tickets e) (v : Word)
    (hw : WriteAt (allEvents p e) p.y v) : v = 2 := by
  rcases write_cases p e he ht p.y v hw with hw | hw | hw
  · exact False.elim (cell_ne p initial hp (by decide : Cell.y ≠ .counter) hw.1)
  · exact False.elim (cell_ne p initial hp (by decide : Cell.y ≠ .x) hw.1)
  · exact hw.2

theorem kernel_correct (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (hc : Consistent p initial e) (he : Complete p e) :
    Post p (observe e) := by
  obtain ⟨first, rf, ho, hv, hcounter, hobs⟩ := hc
  have ht := tickets_of_rules p initial hp e he first rf ho hv
  refine ⟨hobs.1 _ _ (x_write_member p e he ht)
      (fun v hw => x_value_unique p initial hp e he ht v hw),
    hobs.1 _ _ (y_write_member p e he ht)
      (fun v hw => y_value_unique p initial hp e he ht v hw), ?_⟩
  have hm := atomic_member p e he (other first)
  have hl : ∀ src old new, Event.rmw p.counter old new ∈ (history p e src).events →
      ¬ Before first (other first) src := by
    intro src old new _
    exact fun hb => other_ne first hb.1
  have hcval := hcounter _ _ _ hm hl
  change e.observed p.counter = 2
  rw [hcval, ticket_other p initial hp e he first rf ho hv (other first) (other_ne first)]
  rfl

def witness (p : Params) (initial : Mem) (first : Tid) : Execution where
  oracle := fun t _ => if t = first then 0 else 1
  steps := fun _ => ⟨15, by decide⟩
  observed := fun addr =>
    if addr = p.counter then 2
    else if addr = p.x then 1
    else if addr = p.y then 2 else initial addr

theorem witness_complete (p : Params) (initial : Mem) (first : Tid) :
    Complete p (witness p initial first) := by
  intro t
  exact full_exited p _

theorem witness_tickets (p : Params) (initial : Mem) (first : Tid) :
    Tickets (witness p initial first) := by
  rcases first with ⟨n, hn⟩
  have ht : n = 0 ∨ n = 1 := by omega
  rcases ht with rfl | rfl <;> simp [Tickets, ticket, witness]

theorem witness_consistent (p : Params) (initial : Mem) (hp : Pre p initial) (first : Tid) :
    Consistent p initial (witness p initial first) := by
  let e := witness p initial first
  have he : Complete p e := witness_complete p initial first
  have ht : Tickets e := witness_tickets p initial first
  have hxc : p.x ≠ p.counter := cell_ne p initial hp (by decide : Cell.x ≠ .counter)
  have hyc : p.y ≠ p.counter := cell_ne p initial hp (by decide : Cell.y ≠ .counter)
  have hyx : p.y ≠ p.x := cell_ne p initial hp (by decide : Cell.y ≠ .x)
  have ha1 : WriteAt (allEvents p e) p.counter 1 := by
    apply Or.inr
    refine ⟨0, ?_⟩
    have hm := thread_event_member p e first _ (atomic_member p e he first)
    simpa [e, ticket, witness] using hm
  have ha2 : WriteAt (allEvents p e) p.counter 2 := by
    apply Or.inr
    refine ⟨1, ?_⟩
    have hm := thread_event_member p e (other first) _ (atomic_member p e he (other first))
    simpa [e, ticket, witness, other_ne] using hm
  refine ⟨first, (fun t => if t = first then none else some first), ?_, ?_, ?_, ?_⟩
  · intro t r w _
    by_cases hh : t = first <;> simp [Earlier, NoSkipped, Before, hh]
  · intro t r w hm
    have hr := (atomic_values p e he t r w hm).1
    by_cases hh : t = first
    · simp only [ite_eq_left hh]
      simpa [e, ticket, witness, hh, hp.counter_zero] using hr
    · simp only [ite_eq_right hh]
      have hrv : r = 1 := by simpa [e, ticket, witness, hh] using hr
      rw [hrv]
      refine ⟨0, ?_⟩
      simpa [e, ticket, witness] using atomic_member p e he first
  · intro t r w hm hlast
    have hnf : t ≠ first := by
      intro hh
      have bad := hlast (other first) _ _ (atomic_member p e he (other first))
      exact bad ⟨hh, other_ne first⟩
    have hw := (atomic_values p e he t r w hm).2
    have hw2 : w = 2 := by simpa [e, ticket, witness, hnf] using hw
    simp [witness, hw2]
  · constructor
    · intro addr v hw hu
      rcases write_cases p e he ht addr v hw with hw | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hv1 := hu 1 (by simpa [hw.1] using ha1)
        have hv2 := hu 2 (by simpa [hw.1] using ha2)
        exact False.elim ((by decide : (1 : Word) ≠ 2) (hv1.trans hv2.symm))
      · simp [witness, hxc]
      · simp [witness, hyc, hyx]
    · intro addr hn
      have hc : addr ≠ p.counter := by
        intro h
        exact hn 1 (by simpa [h] using ha1)
      have hx : addr ≠ p.x := by
        intro h
        exact hn 1 (by simpa [h] using x_write_member p e he ht)
      have hy : addr ≠ p.y := by
        intro h
        exact hn 2 (by simpa [h] using y_write_member p e he ht)
      simp [witness, hc, hx, hy]

theorem completed_execution_exists (p : Params) (initial : Mem) (hp : Pre p initial) :
    ∃ e, Consistent p initial e ∧ Complete p e := by
  exact ⟨witness p initial 0, witness_consistent p initial hp 0, witness_complete p initial 0⟩

theorem both_orders_possible (p : Params) (initial : Mem) (hp : Pre p initial) (first : Tid) :
    ∃ e, Consistent p initial e ∧ Complete p e ∧ ticket e first = 0 ∧
      ticket e (other first) = 1 := by
  refine ⟨witness p initial first, witness_consistent p initial hp first,
    witness_complete p initial first, ?_, ?_⟩
  · simp [ticket, witness]
  · simp [ticket, witness, other_ne]

def demoParams : Params := ⟨4096, 8192, 12288⟩
def demoInitial : Mem := fun _ => 0

theorem demo_pre : Pre demoParams demoInitial := by
  constructor
  · intro cell; cases cell <;> decide
  · intro cell; cases cell <;> decide
  · intro c d h; cases c <;> cases d <;> simp_all [Params.base, demoParams]
  · rfl

theorem demo_execution_exists :
    ∃ e, Consistent demoParams demoInitial e ∧ Complete demoParams e ∧
      Post demoParams (observe e) := by
  obtain ⟨e, hc, he⟩ := completed_execution_exists demoParams demoInitial demo_pre
  exact ⟨e, hc, he, kernel_correct demoParams demoInitial demo_pre e hc he⟩

theorem kernel_frame (p : Params) (initial : Mem) (e : Execution)
    (hc : Consistent p initial e) (he : Complete p e)
    (addr : Nat) (hcounter : addr ≠ p.counter) (hx : addr ≠ p.x) (hy : addr ≠ p.y)
    (hp : Pre p initial) : observe e addr = initial addr := by
  obtain ⟨first, rf, ho, hv, _, hobs⟩ := hc
  apply hobs.2
  intro v hw
  have ht := tickets_of_rules p initial hp e he first rf ho hv
  rcases write_cases p e he ht addr v hw with hw | hw | hw
  · exact hcounter hw.1
  · exact hx hw.1
  · exact hy hw.1

theorem duplicate_tickets_rejected (p : Params) (initial : Mem) (hp : Pre p initial)
    (e : Execution) (hc : Consistent p initial e) (he : Complete p e) :
    ticket e 0 ≠ ticket e 1 := by
  have ht := consistent_tickets p initial hp e hc he
  rcases ht with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> rw [h0,h1] <;> decide


-- Keep concrete audit witnesses abstract until execution-trace lemmas are applied.
attribute [local irreducible] run

/-- Exact observable result set, rather than just a one-way postcondition. -/
theorem result_set_exact (p : Params) (initial : Mem) (hp : Pre p initial)
    (x y c : Word) :
    (∃ e, Consistent p initial e ∧ Complete p e ∧
      observe e p.x = x ∧ observe e p.y = y ∧ observe e p.counter = c) ↔
    x = 1 ∧ y = 2 ∧ c = 2 := by
  constructor
  · rintro ⟨e, hc, he, hx, hy, hcounter⟩
    have hpost := kernel_correct p initial hp e hc he
    exact ⟨hx.symm.trans hpost.1, hy.symm.trans hpost.2.1,
      hcounter.symm.trans hpost.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨e, hc, he⟩ := completed_execution_exists p initial hp
    exact ⟨e, hc, he, kernel_correct p initial hp e hc he⟩

theorem ticket_result_set_exact (p : Params) (initial : Mem) (hp : Pre p initial)
    (a b : Word) :
    (∃ e, Consistent p initial e ∧ Complete p e ∧ ticket e 0 = a ∧ ticket e 1 = b) ↔
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  constructor
  · rintro ⟨e, hc, he, ha, hb⟩
    rcases consistent_tickets p initial hp e hc he with h | h
    · exact Or.inl ⟨ha.symm.trans h.1, hb.symm.trans h.2⟩
    · exact Or.inr ⟨ha.symm.trans h.1, hb.symm.trans h.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨witness p initial 0, witness_consistent p initial hp 0,
        witness_complete p initial 0, by simp [ticket, witness], by simp [ticket, witness]⟩
    · exact ⟨witness p initial 1, witness_consistent p initial hp 1,
        witness_complete p initial 1, by simp [ticket, witness], by simp [ticket, witness]⟩

/-- Deliberately weakened: remove NoSkipped, retain every other constraint. -/
def WithoutRMWAtomicity (p : Params) (initial : Mem) (e : Execution) : Prop :=
  ∃ first : Tid, ∃ rf : Tid → Option Tid,
    (∀ t r w, Event.rmw p.counter r w ∈ (history p e t).events →
      Earlier first (rf t) t) ∧
    AtomicValueAgreement p initial e rf ∧ CounterObservation p e first ∧
    OutputObservation initial e.observed (allEvents p e)

def lostUpdate : Execution where
  oracle := fun _ _ => 0
  steps := fun _ => ⟨15, by decide⟩
  observed := fun addr =>
    if addr = demoParams.counter then 1
    else if addr = demoParams.x then 1 else demoInitial addr

theorem lost_update_complete : Complete demoParams lostUpdate := by
  intro t
  exact full_exited demoParams _

theorem lost_update_trace (t : Tid) :
    (history demoParams lostUpdate t).events =
      [.rmw 4096 0 1, .store 8192 1] := by
  rw [complete_events demoParams lostUpdate lost_update_complete]
  rfl

theorem lost_update_writes (addr : Nat) (v : Word) :
    WriteAt (allEvents demoParams lostUpdate) addr v ↔
      (addr = 8192 ∧ v = 1) ∨ (addr = 4096 ∧ v = 1) := by
  simp [WriteAt, allEvents, lost_update_trace]

theorem lost_update_weakened : WithoutRMWAtomicity demoParams demoInitial lostUpdate := by
  refine ⟨0, (fun _ => none), ?_, ?_, ?_, ?_⟩
  · intro t r w _
    trivial
  · intro t r w hm
    have hr := (atomic_values demoParams lostUpdate lost_update_complete t r w hm).1
    change r = 0
    simpa [ticket, lostUpdate] using hr
  · intro t r w hm _
    have hw := (atomic_values demoParams lostUpdate lost_update_complete t r w hm).2
    change (1 : Word) = w
    symm
    simpa [ticket, lostUpdate] using hw
  · constructor
    · intro addr v hw _
      rcases (lost_update_writes addr v).mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro addr hn
      have hcounter : addr ≠ 4096 := by
        intro h
        exact hn 1 ((lost_update_writes addr 1).mpr (Or.inr ⟨h, rfl⟩))
      have hx : addr ≠ 8192 := by
        intro h
        exact hn 1 ((lost_update_writes addr 1).mpr (Or.inl ⟨h, rfl⟩))
      simp [lostUpdate, demoParams, hcounter, hx]

theorem removing_atomicity_admits_wrong_result :
    ∃ e, Pre demoParams demoInitial ∧ Complete demoParams e ∧
      WithoutRMWAtomicity demoParams demoInitial e ∧
      ticket e 0 = 0 ∧ ticket e 1 = 0 ∧ ¬ Post demoParams (observe e) := by
  refine ⟨lostUpdate, demo_pre, lost_update_complete, lost_update_weakened, rfl, rfl, ?_⟩
  intro hpost
  have hy := hpost.2.1
  change (0 : Word) = 2 at hy
  exact (by decide : (0 : Word) ≠ 2) hy

/-- Deliberately weakened: keep atomicity, remove only counter observation. -/
def WithoutCounterObservation (p : Params) (initial : Mem) (e : Execution) : Prop :=
  ∃ first : Tid, ∃ rf : Tid → Option Tid,
    AtomicOrderOK p e first rf ∧ AtomicValueAgreement p initial e rf ∧
    OutputObservation initial e.observed (allEvents p e)

def staleCounter : Execution :=
  { witness demoParams demoInitial 0 with
    observed := fun addr =>
      if addr = demoParams.counter then 1
      else (witness demoParams demoInitial 0).observed addr }

theorem stale_counter_history (t : Tid) :
    history demoParams staleCounter t =
      history demoParams (witness demoParams demoInitial 0) t := by rfl

theorem stale_counter_events :
    allEvents demoParams staleCounter =
      allEvents demoParams (witness demoParams demoInitial 0) := by
  simp only [allEvents, stale_counter_history]

theorem stale_counter_complete : Complete demoParams staleCounter := by
  intro t
  rw [stale_counter_history]
  exact witness_complete demoParams demoInitial 0 t

theorem stale_counter_weakened :
    WithoutCounterObservation demoParams demoInitial staleCounter := by
  let w := witness demoParams demoInitial 0
  have he : Complete demoParams w := witness_complete demoParams demoInitial 0
  have ha1 : WriteAt (allEvents demoParams w) demoParams.counter 1 := by
    apply Or.inr
    refine ⟨0, ?_⟩
    change Event.rmw demoParams.counter 0 1 ∈ allEvents demoParams w
    have hm := thread_event_member demoParams w 0 _ (atomic_member demoParams w he 0)
    simpa [w, ticket, witness] using hm
  have ha2 : WriteAt (allEvents demoParams w) demoParams.counter 2 := by
    apply Or.inr
    refine ⟨1, ?_⟩
    change Event.rmw demoParams.counter 1 2 ∈ allEvents demoParams w
    have hm := thread_event_member demoParams w 1 _ (atomic_member demoParams w he 1)
    simpa [w, ticket, witness] using hm
  obtain ⟨first, rf, ho, hv, _, hobs⟩ :=
    witness_consistent demoParams demoInitial demo_pre 0
  have ho' : AtomicOrderOK demoParams staleCounter first rf := by
    simpa only [AtomicOrderOK, stale_counter_history] using ho
  have hv' : AtomicValueAgreement demoParams demoInitial staleCounter rf := by
    simpa only [AtomicValueAgreement, stale_counter_history] using hv
  refine ⟨first, rf, ho', hv', ?_⟩
  rw [stale_counter_events]
  constructor
  · intro addr v hw hu
    by_cases hc : addr = demoParams.counter
    · have hv1 := hu 1 (by simpa [hc] using ha1)
      have hv2 := hu 2 (by simpa [hc] using ha2)
      exact False.elim ((by decide : (1 : Word) ≠ 2) (hv1.trans hv2.symm))
    · have h := hobs.1 addr v hw hu
      simpa [staleCounter, hc] using h
  · intro addr hn
    have hc : addr ≠ demoParams.counter := by
      intro h
      exact hn 1 (by simpa [h] using ha1)
    have h := hobs.2 addr hn
    simpa [staleCounter, hc] using h

theorem removing_counter_observation_admits_stale_result :
    ∃ e, Pre demoParams demoInitial ∧ Complete demoParams e ∧
      WithoutCounterObservation demoParams demoInitial e ∧
      ticket e 0 = 0 ∧ ticket e 1 = 1 ∧
      observe e demoParams.counter = 1 ∧ ¬ Post demoParams (observe e) := by
  refine ⟨staleCounter, demo_pre, stale_counter_complete, stale_counter_weakened,
    by simp [ticket, staleCounter, witness],
    by simp [ticket, staleCounter, witness], rfl, ?_⟩
  intro hpost
  have hc := hpost.2.2
  change (1 : Word) = 2 at hc
  exact (by decide : (1 : Word) ≠ 2) hc

#print axioms result_set_exact
#print axioms ticket_result_set_exact
#print axioms removing_atomicity_admits_wrong_result
#print axioms removing_counter_observation_admits_stale_result

#print axioms kernel_correct
#print axioms completed_execution_exists
#print axioms both_orders_possible
#print axioms demo_execution_exists
#print axioms run_normalized
#print axioms kernel_frame
#print axioms duplicate_tickets_rejected

end SimpleMegakernel
