import RecoveryMargin

/- Finishes have consecutive positions starting at one. An ack names one
   position already stored. It can be delayed, repeated or reordered. The
   supervisor stores a prefix of finishes, invisibly, and never forgets it.
   Histories contain visible actions only, newest first. -/
namespace OrderedRecords
open RecoveryMargin

inductive Event where
  | admit | finish | ack (position : Nat)

abbrev Rule := List Event → Nat → Nat → Prop

def high : List Event → Nat
  | [] => 0
  | .ack i :: t => max i (high t)
  | _ :: t => high t

/-- Indices after the visible history are pending, finished, durable. -/
inductive Run (c : Nat) (gate : Rule) : List Event → Nat → Nat → Nat → Prop where
  | start : Run c gate [] 0 0 0
  | admit {t p f r} : Run c gate t p f r → p < c → gate t p f →
      Run c gate (.admit :: t) (p+1) f r
  | finish {t p f r} : Run c gate t (p+1) f r →
      Run c gate (.finish :: t) p (f+1) r
  | store {t p f r i} : Run c gate t p f r → r ≤ i → i ≤ f → Run c gate t p f i
  | ack {t p f r i} : Run c gate t p f r → 0 < i → i ≤ r →
      Run c gate (.ack i :: t) p f r

variable {c p f r d q m w : Nat} {gate : Rule} {t : List Event} {g : Problem}

private theorem greatest (x y : Nat) :
    x ≤ max x y ∧ y ≤ max x y ∧ ∀ z, x ≤ z → y ≤ z → max x y ≤ z := by
  rw [Nat.max_def]
  by_cases h : x ≤ y
  · rw [if_pos h]
    exact ⟨h, Nat.le_refl _, fun _ _ b => b⟩
  · rw [if_neg h]
    exact ⟨Nat.le_refl _, (Nat.le_total x y).resolve_left h, fun _ a _ => a⟩

theorem bounds (run : Run c gate t p f r) : high t ≤ r ∧ r ≤ f := by
  induction run with
  | start => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | admit _ _ _ ih => exact ih
  | finish _ ih => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
  | store _ up stop ih => exact ⟨Nat.le_trans ih.1 up, stop⟩
  | ack _ _ seen ih => exact ⟨(greatest _ _).2.2 _ seen ih.1, ih.2⟩

/-- Delay durable writes until an ack actually forces them. -/
theorem replay (run : Run c gate t p f r) : Run c gate t p f (high t) := by
  induction run with
  | start => exact .start
  | admit _ free ok ih => exact .admit ih free ok
  | finish _ ih => exact .finish ih
  | store _ _ _ ih => exact ih
  | ack prev pos seen ih =>
    have h := bounds prev
    exact .ack (.store ih ((greatest _ _).2.1)
      (Nat.le_trans ((greatest _ _).2.2 _ seen h.1) h.2)) pos ((greatest _ _).1)

theorem interval (run : Run c gate t p f r) (i : Nat) :
    Run c gate t p f i ↔ high t ≤ i ∧ i ≤ f :=
  ⟨bounds, fun h => .store (replay run) h.1 h.2⟩

/-- m more independent outcomes, with no further evidence. Physical capacity
    is tested separately. The compatible supervisor knows its own prefix. -/
def FitsAll (q : Nat) (gate : Rule) (c : Nat) (t : List Event) (p f m : Nat)
    (g : Problem) : Prop :=
  ∀ i u, Run c gate t p f i → i + u = f → Can q (batch (u+p+m) g)

private theorem cancel {a x y : Nat} (h : a + x ≤ a + y) : x ≤ y := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem exactMargin (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (run : Run c gate t p f r) (gap : high t + w = f) :
    FitsAll q gate c t p f m g ↔ d + (w+p+m) ≤ q := by
  constructor
  · intro safe
    exact (fits _ inh opt).mp (safe _ w (replay run) gap)
  · intro enough i u alt len
    have smaller : u ≤ w := by
      apply cancel (a := high t)
      rw [gap, ← len]
      exact Nat.add_le_add_right (bounds alt).1 u
    exact (fits _ inh opt).mpr (Nat.le_trans (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_right smaller p) m) d) enough)

def test (d q : Nat) : Rule := fun t p f =>
  ∀ w, high t + w = f → d + (w+p+1) ≤ q

def Safe (c q : Nat) (gate : Rule) (g : Problem) : Prop :=
  ∀ t p f i u, Run c gate t p f i → i + u = f → Can q (batch (u+p) g)

private theorem diff {x y : Nat} (h : x ≤ y) : ∃ z, x + z = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨z, e⟩ := ih
    exact ⟨z+1, congrArg Nat.succ e⟩

theorem prefixSafe (inh : ∃ x, g.possible x) (opt : Minimum g d) (base : d ≤ q) :
    Safe c q (test d q) g := by
  intro t p f i u run
  induction run generalizing u with
  | start =>
    intro len
    rw [Nat.zero_add] at len
    subst u
    exact (fits _ inh opt).mpr base
  | admit prev _ ok _ =>
    intro len
    obtain ⟨w, gap⟩ := diff (Nat.le_trans (bounds prev).1 (bounds prev).2)
    exact (exactMargin (q := q) (m := 1) inh opt prev gap).mpr (ok w gap) _ u prev len
  | @finish _ j n b prev ih =>
    intro len
    cases u with
    | zero =>
      have le := (bounds prev).2
      have e : b = n+1 := len
      rw [e] at le
      exact False.elim (Nat.lt_irrefl n le)
    | succ v =>
      rw [Nat.succ_add]
      exact ih v (Nat.succ.inj len)
  | @store _ j n b x _ up _ ih =>
    intro len
    obtain ⟨z, e⟩ := diff up
    have h : b + (z+u) = n := by rw [← Nat.add_assoc, e, len]
    have smaller := Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_left u z) j) d
    exact (fits _ inh opt).mpr (Nat.le_trans smaller ((fits _ inh opt).mp (ih _ h)))
  | ack _ _ _ ih => exact ih u

theorem maximal (inh : ∃ x, g.possible x) (opt : Minimum g d)
    (safe : Safe c q gate g) (run : Run c gate t p f r) : Run c (test d q) t p f r := by
  induction run with
  | start => exact .start
  | admit prev free ok ih =>
    refine .admit ih free ?_
    intro w gap
    exact (fits _ inh opt).mp (safe _ _ _ _ w (.admit (replay prev) free ok) gap)
  | finish _ ih => exact .finish ih
  | store _ up stop ih => exact .store ih up stop
  | ack _ pos seen ih => exact .ack ih pos seen

def silent : Nat → List Event
  | 0 => []
  | n+1 => .finish :: .admit :: silent n

private theorem low (n : Nat) : high (silent n) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private theorem build (n : Nat) (h : d+n ≤ q) :
    Run 1 (test d q) (silent n) 0 n 0 := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    refine .finish (.admit (ih (Nat.le_of_lt h)) (Nat.succ_pos 0) ?_)
    intro w gap
    rw [low, Nat.zero_add] at gap
    subst w
    exact h

private theorem top (i n : Nat) : high (.ack i :: silent n) = i := by
  rw [high, low]
  exact Nat.le_antisymm ((greatest _ _).2.2 _ (Nat.le_refl _) (Nat.zero_le _))
    (greatest _ _).1

/-- A single acknowledgement following the same n+1 finishes. At identical
    physical and raw ack counts, the recovery margins differ by n. -/
theorem separation (inh : ∃ x, g.possible x) (opt : Minimum g d) (n : Nat) :
    let q := d+(n+1)
    let first := Event.ack 1 :: silent (n+1)
    let last := Event.ack (n+1) :: silent (n+1)
    Run 1 (test d q) first 0 (n+1) (n+1) ∧
    Run 1 (test d q) last 0 (n+1) (n+1) ∧
    ∀ m, (FitsAll q (test d q) 1 first 0 (n+1) m g ↔ m ≤ 1) ∧
         (FitsAll q (test d q) 1 last 0 (n+1) m g ↔ m ≤ n+1) := by
  intro q first last
  have stored := Run.store (build (d := d) (n+1) (Nat.le_refl _))
    (Nat.zero_le (n+1)) (Nat.le_refl _)
  have one : Run 1 (test d q) first 0 (n+1) (n+1) :=
    .ack stored (Nat.succ_pos 0) (Nat.succ_pos n)
  have all : Run 1 (test d q) last 0 (n+1) (n+1) :=
    .ack stored (Nat.succ_pos n) (Nat.le_refl _)
  have left : high first + n = n+1 := by
    rw [top, Nat.succ_add, Nat.zero_add]
  have right : high last + 0 = n+1 := top _ _
  refine ⟨one, all, fun m => ⟨(exactMargin inh opt one left).trans ?_,
    (exactMargin inh opt all right).trans ?_⟩⟩
  · exact ⟨fun h => cancel (a := n) (cancel (a := d) h),
      fun h => Nat.add_le_add_left (Nat.add_le_add_left h n) d⟩
  · change d + (0+m) ≤ d + (n+1) ↔ m ≤ n+1
    rw [Nat.zero_add]
    exact ⟨cancel, fun h => Nat.add_le_add_left h d⟩

/-- Alternate recorder. A previously finished position can be stored
    independently. The list contains exactly the durable positions. -/
inductive Sparse (gate : Rule) : List Event → Nat → Nat → List Nat → Prop where
  | start : Sparse gate [] 0 0 []
  | admit {t p f xs} : Sparse gate t p f xs → p < 2 → gate t p f →
      Sparse gate (.admit :: t) (p+1) f xs
  | finish {t p f xs} : Sparse gate t (p+1) f xs →
      Sparse gate (.finish :: t) p (f+1) xs
  | store {t p f xs i} : Sparse gate t p f xs → 0 < i → i ≤ f → i ∉ xs →
      Sparse gate t p f (i::xs)
  | ack {t p f xs i} : Sparse gate t p f xs → i ∈ xs →
      Sparse gate (.ack i :: t) p f xs

/-- Under the same gate but with a gap before position 2, one finished
    result and two pending writes would require three new queries. -/
theorem hole (inh : ∃ x, g.possible x) (opt : Minimum g d) :
    Sparse (test d (d+2)) (.admit :: .admit :: .ack 2 :: silent 2) 2 2 [2] ∧
    ¬ Can (d+2) (batch (1+2) g) := by
  have ok : ∀ t p f, high t = f → p < 2 → test d (d+2) t p f := by
    intro t p f eq free w gap
    rw [eq] at gap
    have le : w ≤ 0 := cancel (a := f) (Nat.le_of_eq gap)
    have h := Nat.add_le_add_right le p
    rw [Nat.zero_add] at h
    exact Nat.add_le_add_left (Nat.lt_of_le_of_lt h free) d
  have s : Sparse (test d (d+2)) (silent 1) 0 1 [] :=
    .finish (.admit .start (Nat.succ_pos 1) (ok [] 0 0 rfl (Nat.succ_pos 1)))
  have t : Sparse (test d (d+2)) (silent 2) 0 2 [] := by
    refine .finish (.admit s (Nat.succ_pos 1) ?_)
    intro w h
    rw [low, Nat.zero_add] at h
    subst w
    exact Nat.le_refl _
  have r : Sparse (test d (d+2)) (.ack 2 :: silent 2) 0 2 [2] :=
    .ack (.store t (Nat.succ_pos 1) (Nat.le_refl _) (by intro h; cases h)) (.head _)
  have a := Sparse.admit r (Nat.succ_pos 1) (ok _ _ _ (top 2 2) (Nat.succ_pos 1))
  exact ⟨.admit a (Nat.lt_succ_self 1)
    (ok (.admit :: .ack 2 :: silent 2) 1 2 (top 2 2) (Nat.lt_succ_self 1)),
    fun h => Nat.lt_irrefl 2 (cancel ((fits _ inh opt).mp h))⟩

end OrderedRecords
