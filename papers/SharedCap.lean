/- Two identities reserve against their own caps and one shared cap. `A` may
   be excluded. Counters only: no keys, no time, no delivery. A reservation of
   `A` pending at its exclusion still resolves, by a late save or by a durable
   cancellation. Imports nothing. Run sh papers/check.sh. -/
namespace SharedCap

structure State where
  pa : Nat
  pb : Nat
  cut : Bool
  late : Nat

abbrev init : State := ⟨0, 0, false, 0⟩

inductive Step (ca cb C : Nat) : State → State → Prop
  | reserveA {a b l : Nat} : a < ca → a + b < C →
      Step ca cb C ⟨a, b, false, l⟩ ⟨a + 1, b, false, l⟩
  | reserveB {a b l : Nat} {x : Bool} : b < cb → a + b < C →
      Step ca cb C ⟨a, b, x, l⟩ ⟨a, b + 1, x, l⟩
  | doneA {a b l : Nat} : Step ca cb C ⟨a + 1, b, false, l⟩ ⟨a, b, false, l⟩
  | doneB {a b l : Nat} {x : Bool} : Step ca cb C ⟨a, b + 1, x, l⟩ ⟨a, b, x, l⟩
  | exclude {a b l : Nat} {x : Bool} : Step ca cb C ⟨a, b, x, l⟩ ⟨a, b, true, l⟩
  | lateA {a b l : Nat} : Step ca cb C ⟨a + 1, b, true, l⟩ ⟨a, b, true, l + 1⟩
  | cancelA {a b l : Nat} : Step ca cb C ⟨a + 1, b, true, l⟩ ⟨a, b, true, l⟩

inductive Reach (ca cb C : Nat) (s : State) : State → Prop
  | refl : Reach ca cb C s s
  | step {t u : State} : Reach ca cb C s t → Step ca cb C t u → Reach ca cb C s u

variable {ca cb C : Nat}

def Inv (ca cb C : Nat) (s : State) : Prop :=
  s.pa + s.pb ≤ C ∧ s.pb ≤ cb ∧ s.late + s.pa ≤ ca ∧ s.late + s.pa ≤ C ∧
  (s.cut = false → s.late = 0)

theorem inv_step {s t : State} (hi : Inv ca cb C s) (h : Step ca cb C s t) : Inv ca cb C t := by
  cases h with
  | @reserveA a b l ha hc =>
    obtain ⟨_, h2, _, _, h5⟩ := hi
    have z : l = 0 := h5 rfl
    refine ⟨?_, h2, ?_, ?_, h5⟩
    · show a + 1 + b ≤ C
      rw [Nat.add_right_comm]
      exact hc
    · show l + (a + 1) ≤ ca
      rw [z, Nat.zero_add]
      exact ha
    · show l + (a + 1) ≤ C
      rw [z, Nat.zero_add]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right a b)) hc
  | reserveB hb hc =>
    obtain ⟨_, _, h3, h4, h5⟩ := hi
    exact ⟨hc, hb, h3, h4, h5⟩
  | @doneA a b l =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_succ a) b) h1, h2,
      Nat.le_trans (Nat.le_succ _) h3, Nat.le_trans (Nat.le_succ _) h4, h5⟩
  | doneB =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    exact ⟨Nat.le_trans (Nat.le_succ _) h1, Nat.le_trans (Nat.le_succ _) h2, h3, h4, h5⟩
  | exclude =>
    obtain ⟨h1, h2, h3, h4, _⟩ := hi
    exact ⟨h1, h2, h3, h4, fun h => Bool.noConfusion h⟩
  | @lateA a b l =>
    obtain ⟨h1, h2, h3, h4, _⟩ := hi
    refine ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_succ a) b) h1, h2, ?_, ?_,
      fun h => Bool.noConfusion h⟩
    · show l + 1 + a ≤ ca
      rw [Nat.add_right_comm]
      exact h3
    · show l + 1 + a ≤ C
      rw [Nat.add_right_comm]
      exact h4
  | @cancelA a b l =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hi
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_succ a) b) h1, h2,
      Nat.le_trans (Nat.le_succ _) h3, Nat.le_trans (Nat.le_succ _) h4, h5⟩

theorem inv_reach {s : State} (r : Reach ca cb C init s) : Inv ca cb C s := by
  induction r with
  | refl => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
  | step _ st ih => exact inv_step ih st

/-- Late effects of the excluded identity: at most its own cap and at most the shared one. -/
theorem lateBound {s : State} (r : Reach ca cb C init s) : s.late ≤ ca ∧ s.late ≤ C :=
  have i := inv_reach r
  ⟨Nat.le_trans (Nat.le_add_right _ _) i.2.2.1, Nat.le_trans (Nat.le_add_right _ _) i.2.2.2.1⟩

/-- If the caps fit under the shared cap, the shared cap never refuses `B`. -/
theorem independent {s : State} (fit : ca + cb ≤ C) (r : Reach ca cb C init s)
    (room : s.pb < cb) : s.pa + s.pb < C :=
  have i := inv_reach r
  Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ _) i.2.2.1) room) fit

/-- With every shared slot taken, no step gives `B` a new reservation. -/
theorem noReserve {s t : State} (full : s.pa + s.pb = C) (h : Step ca cb C s t) :
    t.pb ≤ s.pb := by
  cases h with
  | @reserveB a b l x hb hc =>
    have e : a + b = C := full
    rw [e] at hc
    exact absurd hc (Nat.lt_irrefl C)
  | doneB => exact Nat.le_succ _
  | reserveA _ _ => exact Nat.le_refl _
  | doneA => exact Nat.le_refl _
  | exclude => exact Nat.le_refl _
  | lateA => exact Nat.le_refl _
  | cancelA => exact Nat.le_refl _

theorem fillA : ∀ n, n ≤ ca → n ≤ C → Reach ca cb C init ⟨n, 0, false, 0⟩
  | 0, _, _ => Reach.refl
  | n + 1, h1, h2 =>
    Reach.step (fillA n (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)) (Step.reserveA h1 h2)

theorem fillB {a : Nat} (r : Reach ca cb C init ⟨a, 0, false, 0⟩) :
    ∀ m, m ≤ cb → a + m ≤ C → Reach ca cb C init ⟨a, m, false, 0⟩
  | 0, _, _ => r
  | m + 1, h1, h2 =>
    Reach.step (fillB r m (Nat.le_of_succ_le h1) (Nat.le_trans (Nat.le_succ _) h2))
      (Step.reserveB h1 h2)

/-- An identity whose cap reaches the shared cap can take every slot alone,
    and its exclusion does not give one back. -/
theorem cutKeepsBlock (big : C ≤ ca) :
    ∃ s, Reach ca cb C init s ∧ s.cut = true ∧ s.pb = 0 ∧
      ∀ t, Step ca cb C s t → t.pb ≤ s.pb :=
  ⟨⟨C, 0, true, 0⟩, Reach.step (fillA C big (Nat.le_refl C)) Step.exclude, rfl, rfl,
    fun _ h => noReserve rfl h⟩

/-- One resolution of a reservation of the excluded identity frees a slot. -/
theorem release {a b l : Nat} (full : a + 1 + b = C) (room : b < cb) :
    Step ca cb C ⟨a + 1, b, true, l⟩ ⟨a, b, true, l⟩ ∧
    Step ca cb C ⟨a, b, true, l⟩ ⟨a, b + 1, true, l⟩ := by
  refine ⟨Step.cancelA, Step.reserveB room ?_⟩
  rw [← full, Nat.add_right_comm]
  exact Nat.lt_succ_self _

theorem ltCancel : ∀ (k : Nat) {n m : Nat}, k + n < k + m → n < m
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ltCancel k (Nat.lt_of_succ_lt_succ h)

theorem posOf : ∀ {n m : Nat}, n < n + m → 0 < m
  | n, 0, h => absurd h (Nat.lt_irrefl n)
  | _, _ + 1, _ => Nat.succ_pos _

/-- If the caps do not fit, some reachable state fills the shared cap while an
    identity is still below its own cap. -/
theorem mustInterfere (over : C < ca + cb) :
    ∃ s, Reach ca cb C init s ∧ s.pa + s.pb = C ∧ (s.pa < ca ∨ s.pb < cb) := by
  cases Nat.lt_or_ge ca C with
  | inl lt =>
    obtain ⟨d, e⟩ := Nat.le.dest (Nat.le_of_lt lt)
    have room : d < cb := ltCancel ca (by rw [e]; exact over)
    exact ⟨⟨ca, d, false, 0⟩,
      fillB (fillA ca (Nat.le_refl ca) (Nat.le_of_lt lt)) d (Nat.le_of_lt room) (Nat.le_of_eq e),
      e, Or.inr room⟩
  | inr ge =>
    refine ⟨⟨C, 0, false, 0⟩, fillA C ge (Nat.le_refl C), rfl, ?_⟩
    cases Nat.lt_or_eq_of_le ge with
    | inl lt => exact Or.inl lt
    | inr eq =>
      rw [← eq] at over
      exact Or.inr (posOf over)

end SharedCap
