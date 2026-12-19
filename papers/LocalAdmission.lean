import SlotRelease
import RecoveryMargin

/- One window, distinct keys. Admission observes only p (pending)
   and w (resolved without a returned acknowledgement). Recording a result
   at the supervisor is invisible to this rule. A cut can interrupt any prefix.
   After closure each pending or unrecorded outcome is a free bit accessible
   by its own query. The old recovery problem is fixed throughout the window. -/
namespace LocalAdmission
open SlotRelease RecoveryMargin

abbrev Rule := Nat → Nat → Prop

inductive Run (c : Nat) (gate : Rule) : Nat → List Bool → Nat → Prop where
  | start : Run c gate 0 [] 0
  | admit {p u a} : Run c gate p u a → p < c → gate p (a + u.length) →
      Run c gate (p+1) u a
  | finish {p u a} (b : Bool) : Run c gate (p+1) u a → Run c gate p (b::u) a
  | record {p u a b} : Run c gate p (b::u) a → Run c gate p u (a+1)
  | ack {p u a} : Run c gate p u (a+1) → Run c gate p u a

def room (k : Nat) : Rule := fun p w => w + p < k

variable {c k p a d : Nat} {u : List Bool} {gate : Rule} {g : Problem}

/-- For any local rule, replay the same visible counts with arbitrary missing
    bits. Omit hidden records and insert one just before each returned ack. -/
theorem replay (r : Run c gate p u a) (v : List Bool) (len : v.length = a + u.length) :
    Run c gate p v 0 := by
  induction r generalizing v with
  | start => cases v with
    | nil => exact .start
    | cons => exact Nat.noConfusion len
  | admit _ h ok ih =>
    apply Run.admit (ih v len) h
    rw [Nat.zero_add, len]
    exact ok
  | @finish i xs j b _ ih =>
    cases v with
    | nil => exact Nat.noConfusion len
    | cons y ys => exact .finish y (ih ys (Nat.succ.inj len))
  | @record i xs j b _ ih =>
    rw [Nat.succ_add] at len
    exact ih v len
  | @ack i xs j _ ih =>
    have h : (true :: v).length = j+1 + xs.length := by
      rw [Nat.succ_add]
      exact congrArg Nat.succ len
    exact .ack (.record (ih _ h))

theorem projections (r : Run c (room k) p u a) :
    Reach .resolve c p u a ∧ Reach .confirm k p u a := by
  induction r with
  | start => exact ⟨.start, .start⟩
  | admit _ h ok ih => exact ⟨.admit ih.1 h, .admit ih.2 ok⟩
  | finish b _ ih => exact ⟨.finish b ih.1, .finish b ih.2⟩
  | record _ ih => exact ⟨.record ih.1, .record ih.2⟩
  | ack _ ih => exact ⟨.ack ih.1, .ack ih.2⟩

/-- At each prefix, allow no further deliveries and resolve every pending key. -/
theorem prefixSafe (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (r : Run c (room k) p u a) :
    p ≤ c ∧ Can (d+k) (batch (u.length + p) g) := by
  obtain ⟨physical, evidence⟩ := projections r
  refine ⟨invariant physical, (fits _ inh opt).mpr (Nat.add_le_add_left ?_ d)⟩
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left u.length a) p)
    (invariant evidence)

private theorem cancel {x y : Nat} (h : d + x ≤ d + y) : x ≤ y := by
  induction d with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ i ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private def zeros : Nat → List Bool
  | 0 => []
  | n+1 => false :: zeros n

private theorem size (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-- Can one more operation be accepted for every hidden state consistent
    with the observed counts? The previous rule need not have been room. -/
def SafeNext (c q : Nat) (gate : Rule) (g : Problem) (p w : Nat) : Prop :=
  p < c ∧ ∀ v b, Run c gate p v b → b + v.length = w →
    Can q (batch (v.length + p + 1) g)

theorem exactRule (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (r : Run c gate p u a) :
    SafeNext c (d+k) gate g p (a + u.length) ↔ p < c ∧ room k p (a + u.length) := by
  constructor
  · rintro ⟨free, safe⟩
    let v := zeros (a + u.length)
    have len : v.length = a + u.length := size _
    have vis : 0 + v.length = a + u.length := by rw [Nat.zero_add, len]
    have need := (fits _ inh opt).mp (safe v 0 (replay r v len) vis)
    rw [len] at need
    exact ⟨free, cancel need⟩
  · rintro ⟨free, ok⟩
    refine ⟨free, ?_⟩
    intro v b _ vis
    apply (fits _ inh opt).mpr
    apply Nat.add_le_add_left
    rw [← vis] at ok
    exact Nat.le_trans (Nat.succ_le_succ
      (Nat.add_le_add_right (Nat.le_add_left v.length b) p)) ok

/-- Any local rule meeting the recovery obligation at every prefix
    reaches only states also reachable under the two tests. -/
theorem maximal (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (safe : ∀ i v j, Run c gate i v j → Can (d+k) (batch (v.length + i) g))
    (r : Run c gate p u a) : Run c (room k) p u a := by
  induction r with
  | start => exact .start
  | admit prev free ok ih =>
    apply Run.admit ih free
    refine ((exactRule inh opt prev).mp ⟨free, ?_⟩).2
    intro v b other vis
    rw [← vis] at ok
    exact safe _ _ _ (.admit other free ok)
  | finish b _ ih => exact .finish b ih
  | record _ ih => exact .record ih
  | ack _ ih => exact .ack ih

private theorem recorded (positive : 0 < c) (n : Nat) (h : n ≤ k) :
    Run c (room k) 0 [] n := by
  induction n with
  | zero => exact .start
  | succ i ih =>
    exact .record (.finish true (.admit (ih (Nat.le_of_lt h)) positive h))

/-- The local rule must block even though this actual supervisor can handle
    another outcome. A single returned acknowledgement restores admission. -/
theorem lost (inh : ∃ x, g.possible x) (opt : Minimum g d) (positive : 0 < c) (n : Nat) :
    Run c (room (n+1)) 0 [] (n+1) ∧ Can (d+(n+1)) (batch 1 g) ∧
    ¬ SafeNext c (d+(n+1)) (room (n+1)) g 0 (n+1) ∧
    Run c (room (n+1)) 0 [] n ∧ SafeNext c (d+(n+1)) (room (n+1)) g 0 n := by
  have r := recorded positive (n+1) (Nat.le_refl _)
  refine ⟨r, (fits _ inh opt).mpr (Nat.add_le_add_left (Nat.succ_pos n) d),
    ?_, .ack r, (exactRule inh opt (.ack r)).mpr ⟨positive, Nat.lt_succ_self _⟩⟩
  intro safe
  exact Nat.lt_irrefl _ ((exactRule inh opt r).mp safe).2

end LocalAdmission
