import LocalAdmission

/- Traces are newest event first. Only successful admissions, finishes
   (without their values) and individual, unlabelled acknowledgements are
   visible. The supervisor's record step has no visible clock tick. -/
namespace AdmissionHistory
open RecoveryMargin

inductive Event where
  | admit | finish (value : Bool) | record | ack

inductive Seen where
  | admit | finish | ack

def view : List Event → List Seen
  | [] => []
  | .admit :: t => .admit :: view t
  | .finish _ :: t => .finish :: view t
  | .record :: t => view t
  | .ack :: t => .ack :: view t

abbrev Rule := List Seen → Nat → Nat → Prop

inductive Run (c : Nat) (gate : Rule) : List Event → Nat → List Bool → Nat → Prop where
  | start : Run c gate [] 0 [] 0
  | admit {t p u a} : Run c gate t p u a → p < c → gate (view t) p (a + u.length) →
      Run c gate (.admit :: t) (p+1) u a
  | finish {t p u a} (b : Bool) : Run c gate t (p+1) u a →
      Run c gate (.finish b :: t) p (b::u) a
  | record {t p u a b} : Run c gate t p (b::u) a → Run c gate (.record :: t) p u (a+1)
  | ack {t p u a} : Run c gate t p u (a+1) → Run c gate (.ack :: t) p u a

variable {c k p a d : Nat} {u : List Bool} {gate : Rule} {g : Problem} {t : List Event}

def counts : List Seen → Nat × Nat
  | [] => (0, 0)
  | .admit :: h => ((counts h).1 + 1, (counts h).2)
  | .finish :: h => ((counts h).1.pred, (counts h).2 + 1)
  | .ack :: h => ((counts h).1, (counts h).2.pred)

theorem readCounts (r : Run c gate t p u a) : counts (view t) = (p, a + u.length) := by
  induction r with
  | start => rfl
  | admit _ _ _ ih => rw [view, counts, ih]
  | finish _ _ ih => rw [view, counts, ih] <;> rfl
  | record _ ih => rw [view, ih, Nat.succ_add] <;> rfl
  | ack _ ih => rw [view, counts, ih, Nat.succ_add] <;> rfl

/-- The visible word can be held fixed while every unresolved delivery
    is postponed and every missing outcome is freely chosen. -/
theorem replay (r : Run c gate t p u a) (v : List Bool) (len : v.length = a + u.length) :
    ∃ s, view s = view t ∧ Run c gate s p v 0 := by
  induction r generalizing v with
  | start =>
    cases v with
    | nil => exact ⟨[], rfl, .start⟩
    | cons => exact Nat.noConfusion len
  | admit _ free ok ih =>
    obtain ⟨s, e, prev⟩ := ih v len
    refine ⟨.admit :: s, congrArg (List.cons Seen.admit) e, .admit prev free ?_⟩
    rw [e, Nat.zero_add, len]
    exact ok
  | finish _ _ ih =>
    cases v with
    | nil => exact Nat.noConfusion len
    | cons y ys =>
      obtain ⟨s, e, prev⟩ := ih ys (Nat.succ.inj len)
      exact ⟨.finish y :: s, congrArg (List.cons Seen.finish) e, .finish y prev⟩
  | record _ ih =>
    rw [Nat.succ_add] at len
    exact ih v len
  | @ack _ _ xs j _ ih =>
    have h : (true :: v).length = j+1 + xs.length := by
      rw [Nat.succ_add]
      exact congrArg Nat.succ len
    obtain ⟨s, e, prev⟩ := ih _ h
    exact ⟨.ack :: .record :: s, congrArg (List.cons Seen.ack) e, .ack (.record prev)⟩

/-- In fact every split of the unacknowledged count is compatible. -/
theorem split (r : Run c gate t p u a) (v : List Bool) (b : Nat)
    (count : b + v.length = a + u.length) :
    ∃ s, view s = view t ∧ Run c gate s p v b := by
  induction b generalizing v with
  | zero =>
    rw [Nat.zero_add] at count
    exact replay r v count
  | succ j ih =>
    rw [Nat.succ_add] at count
    have h : j + (true :: v).length = a + u.length := count
    obtain ⟨s, e, prev⟩ := ih _ h
    exact ⟨.record :: s, e, .record prev⟩

def SafeNext (c q : Nat) (gate : Rule) (g : Problem) (history : List Seen) (p w : Nat) : Prop :=
  p < c ∧ ∀ s v b, Run c gate s p v b → view s = history → b + v.length = w →
    Can q (batch (v.length + p + 1) g)

def localRule (f : LocalAdmission.Rule) : Rule := fun _ => f

theorem forget {f : LocalAdmission.Rule} (r : Run c (localRule f) t p u a) :
    LocalAdmission.Run c f p u a := by
  induction r with
  | start => exact .start
  | admit _ free ok ih => exact .admit ih free ok
  | finish b _ ih => exact .finish b ih
  | record _ ih => exact .record ih
  | ack _ ih => exact .ack ih

private theorem erase (r : Run c gate t p u a) :
    LocalAdmission.Run c (fun _ _ => True) p u a := by
  induction r with
  | start => exact .start
  | admit _ free _ ih => exact .admit ih free trivial
  | finish b _ ih => exact .finish b ih
  | record _ ih => exact .record ih
  | ack _ ih => exact .ack ih

/-- The entire history gives exactly the same robust decision as the two counts. -/
theorem exactRule (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (r : Run c gate t p u a) :
    SafeNext c (d+k) gate g (view t) p (a + u.length) ↔
      p < c ∧ LocalAdmission.room k p (a + u.length) := by
  have eq := LocalAdmission.exactRule (k := k) inh opt (erase r)
  constructor
  · rintro ⟨free, safe⟩
    refine eq.mp ⟨free, ?_⟩
    intro v b _ count
    obtain ⟨s, e, alt⟩ := split r v b count
    exact safe s v b alt e count
  · intro h
    exact ⟨h.1, fun v xs b run _ count => (eq.mpr h).2 xs b (erase run) count⟩

def Safe (c q : Nat) (gate : Rule) (g : Problem) : Prop :=
  ∀ t p u a, Run c gate t p u a → Can q (batch (u.length + p) g)

/-- Compare complete finite traces, preserving hidden events and values too. -/
theorem traceCriterion (inh : ∃ x, g.possible x) (opt : Minimum g d) :
    Safe c (d+k) gate g ↔
      ∀ t p u a, Run c gate t p u a → Run c (localRule (LocalAdmission.room k)) t p u a := by
  constructor
  · intro safe t p u a r
    induction r with
    | start => exact .start
    | admit prev free ok ih =>
      apply Run.admit ih free
      refine ((exactRule (k := k) inh opt prev).mp ⟨free, ?_⟩).2
      intro v xs b alt hist count
      rw [← hist, ← count] at ok
      exact safe _ _ _ _ (.admit alt free ok)
    | finish b _ ih => exact .finish b ih
    | record _ ih => exact .record ih
    | ack _ ih => exact .ack ih
  · intro incl t p u a r
    exact (LocalAdmission.prefixSafe inh opt (forget (incl _ _ _ _ r))).2

/-- With a visible durable-record signal the unknown count can replace w.
    The first write may then be followed by a second without a return ack. -/
inductive Signalled : List Event → Nat → List Bool → Nat → Prop where
  | start : Signalled [] 0 [] 0
  | admit {t p u a} : Signalled t p u a → p < 1 → u.length + p < 1 →
      Signalled (.admit :: t) (p+1) u a
  | finish {t p u a} (b : Bool) : Signalled t (p+1) u a →
      Signalled (.finish b :: t) p (b::u) a
  | record {t p u a b} : Signalled t p (b::u) a → Signalled (.record :: t) p u (a+1)
  | ack {t p u a} : Signalled t p u (a+1) → Signalled (.ack :: t) p u a

theorem signalSafe (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (r : Signalled t p u a) : p ≤ 1 ∧ Can (d+1) (batch (u.length + p) g) := by
  have h : p ≤ 1 ∧ u.length + p ≤ 1 := by
    induction r with
    | start => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | admit _ free spare _ => exact ⟨free, spare⟩
    | @finish _ i xs _ _ _ ih =>
      refine ⟨Nat.le_trans (Nat.le_succ i) ih.1, ?_⟩
      change xs.length + 1 + i ≤ 1
      rw [Nat.succ_add]
      exact ih.2
    | @record _ i xs _ _ _ ih =>
      exact ⟨ih.1, Nat.le_trans (Nat.add_le_add_right (Nat.le_succ xs.length) i) ih.2⟩
    | ack _ ih => exact ih
  exact ⟨h.1, (fits _ inh opt).mpr (Nat.add_le_add_left h.2 d)⟩

def exampleTrace : List Event := [.admit, .record, .finish true, .admit]

theorem signalGain (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (safe : Safe 1 (d+1) gate g) :
    Signalled exampleTrace 1 [] 1 ∧ ¬ Run 1 gate exampleTrace 1 [] 1 := by
  constructor
  · exact .admit (.record (.finish true (.admit .start (Nat.succ_pos 0) (Nat.succ_pos 0))))
      (Nat.succ_pos 0) (Nat.succ_pos 0)
  · intro r
    have h := (traceCriterion (k := 1) inh opt).mp safe _ _ _ _ r
    have bound := SlotRelease.invariant (LocalAdmission.projections (forget h)).2
    exact Nat.lt_irrefl 1 bound

end AdmissionHistory
