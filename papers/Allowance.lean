/- Allowance. One worker, one faithful authority and store. The authority
   grants an allowance of `B` authorizations at each renewal; an unused
   remainder is lost at the next renewal. `c` limits reservations pending at
   once. After the exclusion is recorded there is no renewal and no reservation.
   Counters only: keys are abstracted away, and there is no clock.
   Self-contained, no imports. Run sh papers/check.sh. -/
namespace Allowance

structure State where
  left : Nat
  pending : Nat
  renewals : Nat
  effects : Nat
  excluded : Bool
  late : Nat

abbrev init : State := ⟨0, 0, 0, 0, false, 0⟩

inductive Step (B c : Nat) : State → State → Prop
  | renew {s : State} : s.excluded = false →
      Step B c s { s with left := B, renewals := s.renewals + 1 }
  | reserve {s : State} {l : Nat} : s.excluded = false → s.left = l + 1 → s.pending < c →
      Step B c s { s with left := l, pending := s.pending + 1 }
  | persistEarly {s : State} {p : Nat} : s.excluded = false → s.pending = p + 1 →
      Step B c s { s with pending := p, effects := s.effects + 1 }
  | persistLate {s : State} {p : Nat} : s.excluded = true → s.pending = p + 1 →
      Step B c s { s with pending := p, effects := s.effects + 1, late := s.late + 1 }
  | exclude {s : State} : Step B c s { s with excluded := true }
  | refused {s : State} : s.excluded = true → Step B c s s

inductive Reach (B c : Nat) (s : State) : State → Prop
  | refl : Reach B c s s
  | step {t u : State} : Reach B c s t → Step B c t u → Reach B c s u

theorem Reach.head {B c : Nat} {s t u : State} (h : Step B c s t) (r : Reach B c t u) :
    Reach B c s u := by
  induction r with
  | refl => exact Reach.step Reach.refl h
  | step _ hs ih => exact Reach.step ih hs

theorem Reach.trans {B c : Nat} {s t u : State} (a : Reach B c s t) (b : Reach B c t u) :
    Reach B c s u := by
  induction b with
  | refl => exact a
  | step _ hs ih => exact Reach.step ih hs

theorem tf {P : Prop} (h : true = false) : P := Bool.noConfusion h

theorem renewLe (e p l B m X r : Nat) (ih : e + p + l + m ≤ X + B * r) :
    e + p + B + m ≤ X + B * (r + 1) := by
  have h1 : e + p + m ≤ e + p + l + m := Nat.add_le_add_right (Nat.le_add_right (e + p) l) m
  have h2 : e + p + m + B ≤ X + B * r + B := Nat.add_le_add_right (Nat.le_trans h1 ih) B
  rw [Nat.add_right_comm (e + p) B m, Nat.mul_succ, ← Nat.add_assoc]
  exact h2

theorem reserveLe (e p l m Y : Nat) (h : e + p + (l + 1) + m ≤ Y) : e + (p + 1) + l + m ≤ Y := by
  have e1 : e + (p + 1) + l = e + p + (l + 1) := Nat.add_right_comm (e + p) 1 l
  rw [e1]
  exact h

theorem persistLe (e p l m Y : Nat) (h : e + (p + 1) + l + m ≤ Y) : e + 1 + p + l + m ≤ Y := by
  have e1 : e + 1 + p = e + (p + 1) := Nat.add_right_comm e 1 p
  rw [e1]
  exact h

theorem lateEq (a p x : Nat) (h : a + (p + 1) = x) : a + 1 + p = x := by
  have e1 : a + 1 + p = a + (p + 1) := Nat.add_right_comm a 1 p
  rw [e1]
  exact h

theorem lifeLe (e p l x : Nat) (h : e + p + l ≤ 0 + x) : e ≤ x := by
  rw [Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right e p) (Nat.le_add_right (e + p) l)) h

/- Between any two moments: what was stored, reserved or still in hand at the
   end is at most what there was at the start plus `B` per renewal in between. -/
theorem between {B c : Nat} {s t : State} (h : Reach B c s t) :
    t.effects + t.pending + t.left + B * s.renewals ≤
      s.effects + s.pending + s.left + B * t.renewals := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hstep ih =>
    cases hstep with
    | renew _ => exact renewLe _ _ _ _ _ _ _ ih
    | reserve _ hleft _ =>
      rw [hleft] at ih
      exact reserveLe _ _ _ _ _ ih
    | persistEarly _ hp =>
      rw [hp] at ih
      exact persistLe _ _ _ _ _ ih
    | persistLate _ hp =>
      rw [hp] at ih
      exact persistLe _ _ _ _ _ ih
    | exclude => exact ih
    | refused _ => exact ih

/- Over the whole life of the worker: at most `B` effects per renewal granted,
   whatever the number of attempts. -/
theorem lifetime {B c : Nat} {t : State} (h : Reach B c init t) :
    t.effects ≤ B * t.renewals := by
  have h' : t.effects + t.pending + t.left ≤ 0 + B * t.renewals := between h
  exact lifeLe _ _ _ _ h'

/- After the cut: no renewal, no reservation, and each late effect consumes
   one reservation that was pending. -/
theorem afterCut {B c : Nat} {s t : State} (hs : s.excluded = true) (h : Reach B c s t) :
    t.excluded = true ∧ t.renewals = s.renewals ∧ t.left = s.left ∧
      t.late + t.pending = s.late + s.pending := by
  induction h with
  | refl => exact ⟨hs, rfl, rfl, rfl⟩
  | step _ hstep ih =>
    obtain ⟨he, hr, hl, hc⟩ := ih
    cases hstep with
    | renew hfalse => exact tf (he.symm.trans hfalse)
    | reserve hfalse _ _ => exact tf (he.symm.trans hfalse)
    | persistEarly hfalse _ => exact tf (he.symm.trans hfalse)
    | persistLate _ hp =>
      rw [hp] at hc
      exact ⟨he, hr, hl, lateEq _ _ _ hc⟩
    | exclude => exact ⟨rfl, hr, hl, hc⟩
    | refused _ => exact ⟨he, hr, hl, hc⟩

theorem spend (B c : Nat) (hc : 0 < c) : ∀ j e r,
    Reach B c ⟨j, 0, r, e, false, 0⟩ ⟨0, 0, r, e + j, false, 0⟩
  | 0, _, _ => Reach.refl
  | j + 1, e, r => by
    have s1 : Step B c ⟨j + 1, 0, r, e, false, 0⟩ ⟨j, 1, r, e, false, 0⟩ :=
      Step.reserve (s := ⟨j + 1, 0, r, e, false, 0⟩) (l := j) rfl rfl hc
    have s2 : Step B c ⟨j, 1, r, e, false, 0⟩ ⟨j, 0, r, e + 1, false, 0⟩ :=
      Step.persistEarly (s := ⟨j, 1, r, e, false, 0⟩) (p := 0) rfl rfl
    have r3 := spend B c hc j (e + 1) r
    have e1 : e + 1 + j = e + (j + 1) := Nat.add_right_comm e 1 j
    rw [e1] at r3
    exact Reach.head s1 (Reach.head s2 r3)

theorem rounds (B c : Nat) (hc : 0 < c) : ∀ r, Reach B c init ⟨0, 0, r, B * r, false, 0⟩
  | 0 => Reach.refl
  | r + 1 => by
    have r1 := rounds B c hc r
    have s1 : Step B c ⟨0, 0, r, B * r, false, 0⟩ ⟨B, 0, r + 1, B * r, false, 0⟩ :=
      Step.renew (s := ⟨0, 0, r, B * r, false, 0⟩) rfl
    have r2 := spend B c hc B (B * r) (r + 1)
    exact Reach.trans (Reach.step r1 s1) r2

/- The lifetime bound is reached for every number of renewals. -/
theorem tight (B c : Nat) (hc : 0 < c) (r : Nat) :
    ∃ t, Reach B c init t ∧ t.renewals = r ∧ t.effects = B * r :=
  ⟨_, rounds B c hc r, rfl, rfl⟩

end Allowance

#print axioms Allowance.between
#print axioms Allowance.lifetime
#print axioms Allowance.afterCut
#print axioms Allowance.tight
