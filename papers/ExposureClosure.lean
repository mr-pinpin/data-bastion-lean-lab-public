import ClosureView

/- Exposure stated inside the closure model. After the barriers of
   ClosureView, a fixed inventory covers the old reservations of one retired
   generation; each key is reserved once and resolves by a durable save or a
   durable cancellation. `owed` counts the reservations still able to save.
   The cap is a hypothesis on that number at the cut, not part of the model.
   Run sh papers/check.sh. -/
namespace ExposureClosure
open ClosureView

/-- Old reservations that can still leave an effect. -/
def owed : {k : Nat} → State k → Nat
  | _, .nil => 0
  | _, .cons .pending s => owed s + 1
  | _, .cons .free s => owed s
  | _, .cons .saved s => owed s

/-- Every resolution, a save or a cancellation, uses up one of them. -/
theorem stepOne {k : Nat} {s t : State k} {b : Bool} (step : Step s b t) :
    owed t + 1 = owed s := by
  induction step with
  | cancel => rfl
  | save => rfl
  | @next _ _ _ _ x _ ih =>
    cases x with
    | free => exact ih
    | saved => exact ih
    | pending => exact congrArg (· + 1) ih

/-- A finite continuation after the cut; the number counts its new effects. -/
inductive Run : {k : Nat} → State k → Nat → State k → Prop
  | done {k : Nat} {s : State k} : Run s 0 s
  | cancel {k : Nat} {s t u : State k} {m : Nat} : Step s false t → Run t m u → Run s m u
  | save {k : Nat} {s t u : State k} {m : Nat} : Step s true t → Run t m u → Run s (m + 1) u

/-- New effects plus what is still owed never exceed what was owed at the cut. -/
theorem runCount {k : Nat} {s u : State k} {m : Nat} (r : Run s m u) :
    m + owed u ≤ owed s := by
  induction r with
  | done => exact Nat.le_of_eq (Nat.zero_add _)
  | cancel st _ ih =>
    rw [← stepOne st]
    exact Nat.le_trans ih (Nat.le_succ _)
  | save st _ ih =>
    rw [← stepOne st, Nat.add_right_comm]
    exact Nat.succ_le_succ ih

/-- With at most `c` reservations owed at the cut, at most `c` late effects. -/
theorem budget {k : Nat} {s u : State k} {m c : Nat} (cap : owed s ≤ c) (r : Run s m u) :
    m ≤ c :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right m (owed u)) (runCount r)) cap

theorem liftRun {k : Nat} {s u : State k} {m : Nat} (x : Phase) (r : Run s m u) :
    Run (.cons x s) m (.cons x u) := by
  induction r with
  | done => exact Run.done
  | cancel st _ ih => exact Run.cancel (Step.next st) ih
  | save st _ ih => exact Run.save (Step.next st) ih

/-- The bound is reached: every owed reservation may be saved. -/
theorem tight {k : Nat} (s : State k) : ∃ u, Run s (owed s) u ∧ owed u = 0 := by
  induction s with
  | nil => exact ⟨.nil, Run.done, rfl⟩
  | cons x s ih =>
    obtain ⟨u, r, hz⟩ := ih
    cases x with
    | free => exact ⟨.cons .free u, liftRun .free r, hz⟩
    | saved => exact ⟨.cons .saved u, liftRun .saved r, hz⟩
    | pending => exact ⟨.cons .saved u, Run.save Step.save (liftRun .saved r), hz⟩

/-- The bound says nothing about the actual number: all of them may be cancelled. -/
theorem noneToo {k : Nat} (s : State k) : ∃ u, Run s 0 u ∧ owed u = 0 := by
  induction s with
  | nil => exact ⟨.nil, Run.done, rfl⟩
  | cons x s ih =>
    obtain ⟨u, r, hz⟩ := ih
    cases x with
    | free => exact ⟨.cons .free u, liftRun .free r, hz⟩
    | saved => exact ⟨.cons .saved u, liftRun .saved r, hz⟩
    | pending => exact ⟨.cons .free u, Run.cancel Step.cancel (liftRun .free r), hz⟩

theorem runLate {k : Nat} {s u : State k} {m : Nat} (r : Run s m u) : m ≠ 0 → Late s := by
  induction r with
  | done => exact fun h => absurd rfl h
  | cancel st _ ih => exact fun h => Late.later st (ih h)
  | save st _ _ => exact fun _ => Late.now st

/-- While something is owed, a late effect is still possible. -/
theorem owedLate {k : Nat} (s : State k) (h : owed s ≠ 0) : Late s := by
  obtain ⟨_, r, _⟩ := tight s
  exact runLate r h

theorem lateOwed {k : Nat} {s : State k} (late : Late s) : owed s ≠ 0 := by
  cases late with
  | now st => exact fun h => Nat.noConfusion ((stepOne st).trans h)
  | later st _ => exact fun h => Nat.noConfusion ((stepOne st).trans h)

/-- Closing in ClosureView's sense is exactly owing nothing. -/
theorem closedExactly {k : Nat} (s : State k) : owed s = 0 ↔ ¬ Late s :=
  ⟨fun h late => lateOwed late h,
   fun safe => Decidable.byContradiction fun h => safe (owedLate s h)⟩

/-- The same statement through ClosureView's own test. -/
theorem clearExactly {k : Nat} (s : State k) : owed s = 0 ↔ clear s = true :=
  ⟨fun h => (closure s).mpr ((closedExactly s).mp h),
   fun h => (closedExactly s).mpr ((closure s).mp h)⟩

end ExposureClosure
