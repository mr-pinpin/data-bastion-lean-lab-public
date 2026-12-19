import Exposure
import ExposureClosure

/- Joins the admission model (Exposure) to the closure model (ClosureView).
   The cap at the cut stops being a hypothesis: admission keeps it in every
   reachable state, and the closure row read from that state owes exactly the
   pending reservations. The match is on counts, not key by key.
   Run sh papers/check.sh. -/
namespace ExposureBridge
open ClosureView ExposureClosure

/-- The closure-model inventory for a list of unresolved reservations. -/
def row : (l : List Exposure.Key) → State l.length
  | [] => .nil
  | _ :: l => .cons .pending (row l)

theorem owedRow (l : List Exposure.Key) : owed (row l) = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- Admission keeps the cap in every state it reaches. -/
theorem capHolds {c : Nat} {t : Exposure.State}
    (h : Exposure.Reach (some c) Exposure.init t) : t.pending.length ≤ c :=
  (Exposure.inv_reach h).1

/-- So the closure-model bound holds with no assumption on the state at the cut. -/
theorem budget {c : Nat} {t : Exposure.State} (h : Exposure.Reach (some c) Exposure.init t)
    {m : Nat} {u : State t.pending.length} (r : Run (row t.pending) m u) : m ≤ c :=
  ExposureClosure.budget (Nat.le_trans (Nat.le_of_eq (owedRow t.pending)) (capHolds h)) r

/-- Any number of saves up to what is owed is a run of the closure model. -/
theorem saveSome {k : Nat} (s : State k) :
    ∀ m, m ≤ owed s → ∃ u, Run s m u ∧ owed u + m = owed s := by
  induction s with
  | nil =>
    intro m h
    cases m with
    | zero => exact ⟨.nil, Run.done, rfl⟩
    | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | cons x s ih =>
    intro m h
    cases x with
    | free =>
      obtain ⟨u, r, e⟩ := ih m h
      exact ⟨.cons .free u, liftRun .free r, e⟩
    | saved =>
      obtain ⟨u, r, e⟩ := ih m h
      exact ⟨.cons .saved u, liftRun .saved r, e⟩
    | pending =>
      cases m with
      | zero => exact ⟨.cons .pending s, Run.done, rfl⟩
      | succ m =>
        obtain ⟨u, r, e⟩ := ih m (Nat.le_of_succ_le_succ h)
        exact ⟨.cons .saved u, Run.save Step.save (liftRun .saved r), congrArg (· + 1) e⟩

theorem cancelLeft : ∀ (a : Nat) {b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact cancelLeft a (Nat.succ.inj h)

theorem cancelRight : ∀ (c : Nat) {a b : Nat}, a + c = b + c → a = b
  | 0, _, _, h => h
  | c + 1, _, _, h => cancelRight c (Nat.succ.inj h)

theorem gained (a d l p q : Nat) (hd : l = a + d) (h : l + p = a + q) : d + p = q := by
  rw [hd, Nat.add_assoc] at h
  exact cancelLeft a h

theorem left (o d p q : Nat) (e : o + d = q) (h : d + p = q) : o = p := by
  rw [← h, Nat.add_comm d p] at e
  exact cancelRight d e

/-- Every continuation of the admission model after the cut has a run of the
    closure model with the same number of late effects and the same number
    still owed. -/
theorem simulate {cap : Option Nat} {s t : Exposure.State} (cut : s.excluded = true)
    (h : Exposure.Reach cap s t) (d : Nat) (more : t.late = s.late + d) :
    ∃ u, Run (row s.pending) d u ∧ owed u = t.pending.length := by
  have count : d + t.pending.length = s.pending.length :=
    gained _ _ _ _ _ more (Exposure.afterCut cut h).2
  have fits : d ≤ owed (row s.pending) := by
    rw [owedRow, ← count]
    exact Nat.le_add_right _ _
  obtain ⟨u, r, e⟩ := saveSome (row s.pending) d fits
  rw [owedRow] at e
  exact ⟨u, r, left _ _ _ _ e count⟩

end ExposureBridge
