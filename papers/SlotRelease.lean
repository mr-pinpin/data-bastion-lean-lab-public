/- Admission before isolation, one window, distinct keys. Each resolution is
   final (true = saved, false = cancelled). The list contains the outcomes
   still missing at the supervisor, newest first. 'a' counts records already
   durable there whose individual acknowledgement has not returned. The
   recorder takes the head. Omitted deliveries may be delayed forever.
   This is an accounting model, not a channel or a keyed implementation. -/
namespace SlotRelease

inductive Policy where
  | resolve
  | confirm

def used (mode : Policy) (p : Nat) (u : List Bool) (a : Nat) : Nat :=
  match mode with
  | .resolve => p
  | .confirm => a + u.length + p

inductive Reach (mode : Policy) (c : Nat) : Nat → List Bool → Nat → Prop where
  | start : Reach mode c 0 [] 0
  | admit {p u a} : Reach mode c p u a → used mode p u a < c →
      Reach mode c (p+1) u a
  | finish {p u a} (b : Bool) : Reach mode c (p+1) u a →
      Reach mode c p (b::u) a
  | record {p u a b} : Reach mode c p (b::u) a → Reach mode c p u (a+1)
  | ack {p u a} : Reach mode c p u (a+1) → Reach mode c p u a

variable {mode : Policy} {c p a : Nat} {u : List Bool}

theorem invariant (r : Reach mode c p u a) : used mode p u a ≤ c := by
  induction r with
  | start => cases mode <;> exact Nat.zero_le _
  | admit _ h _ => cases mode <;> exact h
  | @finish i v j b _ ih =>
    cases mode with
    | resolve => exact Nat.le_trans (Nat.le_succ i) ih
    | confirm =>
      change j + (v.length + 1) + i ≤ c
      rw [Nat.add_succ, Nat.succ_add]
      exact ih
  | @record i v j b _ ih =>
    cases mode with
    | resolve => exact ih
    | confirm =>
      change j + 1 + v.length + i ≤ c
      rw [Nat.succ_add]
      exact ih
  | @ack i v j _ ih =>
    cases mode with
    | resolve => exact ih
    | confirm =>
      exact Nat.le_trans (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.le_succ j) v.length) i) ih

/-- Even a single slot can leave every binary history possible. -/
theorem silent (positive : 0 < c) (bs : List Bool) : Reach .resolve c 0 bs 0 := by
  induction bs with
  | nil => exact .start
  | cons b _ ih => exact .finish b (.admit ih positive)

theorem bounded (r : Reach .confirm c p u a) : u.length ≤ c :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (invariant r))

theorem exactly (bs : List Bool) : Reach .confirm c 0 bs 0 ↔ bs.length ≤ c := by
  constructor
  · exact bounded
  · intro h
    induction bs with
    | nil => exact .start
    | cons b v ih =>
      have lt : v.length < c := h
      have free : used .confirm 0 v 0 < c := by
        change 0 + v.length < c
        rw [Nat.zero_add]
        exact lt
      exact .finish b (.admit (ih (Nat.le_of_lt lt)) free)

/-- Compare any fully resolved silent batch that fills the window. -/
theorem contrast (positive : 0 < c) (full : u.length = c) :
    Reach .resolve c 0 u 0 ∧ used .resolve 0 u 0 < c ∧
    Reach .confirm c 0 u 0 ∧ ¬ used .confirm 0 u 0 < c := by
  refine ⟨silent positive _, positive, (exactly u).mpr (Nat.le_of_eq full), ?_⟩
  change ¬ 0 + u.length < c
  rw [Nat.zero_add, full]
  exact Nat.lt_irrefl c

private theorem recordAll (r : Reach .confirm c 0 u a) :
    Reach .confirm c 0 [] (a + u.length) := by
  induction u generalizing a with
  | nil => exact r
  | cons b v ih =>
    have h := ih (Reach.record r)
    rw [Nat.succ_add] at h
    exact h

private def saved : Nat → List Bool
  | 0 => []
  | n+1 => true :: saved n

private theorem countSaved (k : Nat) : (saved k).length = k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-- Even with zero missing results, lost return acknowledgements can stop admission.
    Returning just one restores capacity. -/
theorem returnLost (k : Nat) :
    Reach .confirm (k+1) 0 [] (k+1) ∧ ¬ used .confirm 0 [] (k+1) < k+1 ∧
    Reach .confirm (k+1) 0 [] k ∧ used .confirm 0 [] k < k+1 := by
  have len := countSaved (k+1)
  have r := recordAll ((exactly _).mpr (Nat.le_of_eq len))
  rw [len, Nat.zero_add] at r
  exact ⟨r, Nat.lt_irrefl _, .ack r, Nat.lt_succ_self _⟩

end SlotRelease
