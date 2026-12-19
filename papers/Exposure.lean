/- Exposure budget. One worker, several action keys, one faithful control and
   store. The control records which keys the worker has reserved and not yet
   stored. `cap` is an optional limit on that number. After the control records
   the exclusion, no reservation is granted; a refused attempt changes nothing.
   There is no readmission and no clock. Self-contained, no imports.
   Run sh papers/check.sh. -/
namespace Exposure

abbrev Key := Nat

def remove (k : Key) : List Key → List Key
  | [] => []
  | x :: xs => if x = k then xs else x :: remove k xs

theorem remove_head (k : Key) (l : List Key) : remove k (k :: l) = l := by
  show (if k = k then l else k :: remove k l) = l
  rw [if_pos rfl]

theorem length_remove (k : Key) : ∀ (l : List Key), k ∈ l → (remove k l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    show (if x = k then xs else x :: remove k xs).length + 1 = (x :: xs).length
    by_cases hx : x = k
    · rw [if_pos hx]
      rfl
    · rw [if_neg hx]
      have hmem : k ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      show (remove k xs).length + 1 + 1 = xs.length + 1
      rw [length_remove k xs hmem]

theorem tf {P : Prop} (h : true = false) : P := Bool.noConfusion h

theorem shift (a r p x : Nat) (h1 : r + 1 = p) (h2 : a + p = x) : a + 1 + r = x := by
  rw [Nat.add_right_comm, Nat.add_assoc, h1]
  exact h2

theorem shiftLe (a r p c : Nat) (h1 : r + 1 = p) (h2 : a + p ≤ c) : a + 1 + r ≤ c := by
  rw [Nat.add_right_comm, Nat.add_assoc, h1]
  exact h2

theorem dropLe (r p c : Nat) (h1 : r + 1 = p) (h2 : p ≤ c) : r ≤ c := by
  rw [← h1] at h2
  exact Nat.le_trans (Nat.le_succ r) h2

structure State where
  pending : List Key
  stored : List Key
  excluded : Bool
  late : Nat

abbrev init : State := ⟨[], [], false, 0⟩

/- `late` counts effects stored after the exclusion was recorded. -/
inductive Step (cap : Option Nat) : State → State → Prop
  | reserve {s : State} {k : Key} : s.excluded = false → k ∉ s.pending → k ∉ s.stored →
      (∀ c, cap = some c → s.pending.length < c) →
      Step cap s { s with pending := k :: s.pending }
  | persistEarly {s : State} {k : Key} : s.excluded = false → k ∈ s.pending →
      Step cap s { s with pending := remove k s.pending, stored := k :: s.stored }
  | persistLate {s : State} {k : Key} : s.excluded = true → k ∈ s.pending →
      Step cap s { s with pending := remove k s.pending, stored := k :: s.stored,
                          late := s.late + 1 }
  | exclude {s : State} : Step cap s { s with excluded := true }
  | refused {s : State} : s.excluded = true → Step cap s s

inductive Reach (cap : Option Nat) (s : State) : State → Prop
  | refl : Reach cap s s
  | step {t u : State} : Reach cap s t → Step cap t u → Reach cap s u

theorem Reach.head {cap : Option Nat} {s t u : State} (h : Step cap s t) (r : Reach cap t u) :
    Reach cap s u := by
  induction r with
  | refl => exact Reach.step Reach.refl h
  | step _ hs ih => exact Reach.step ih hs

theorem Reach.trans {cap : Option Nat} {s t u : State} (a : Reach cap s t) (b : Reach cap t u) :
    Reach cap s u := by
  induction b with
  | refl => exact a
  | step _ hs ih => exact Reach.step ih hs

/- After the cut, with or without a cap: the exclusion stays, and every late
   effect consumes exactly one reservation that was pending. -/
theorem afterCut {cap : Option Nat} {s t : State} (hs : s.excluded = true) (h : Reach cap s t) :
    t.excluded = true ∧ t.late + t.pending.length = s.late + s.pending.length := by
  induction h with
  | refl => exact ⟨hs, rfl⟩
  | step _ hstep ih =>
    obtain ⟨he, hc⟩ := ih
    cases hstep with
    | reserve hfalse _ _ _ => exact tf (he.symm.trans hfalse)
    | persistEarly hfalse _ => exact tf (he.symm.trans hfalse)
    | persistLate _ hmem => exact ⟨he, shift _ _ _ _ (length_remove _ _ hmem) hc⟩
    | exclude => exact ⟨rfl, hc⟩
    | refused _ => exact ⟨he, hc⟩

theorem lateAfterCut {cap : Option Nat} {s t : State} (hs : s.excluded = true)
    (h : Reach cap s t) : t.late ≤ s.late + s.pending.length := by
  have e := (afterCut hs h).2
  rw [← e]
  exact Nat.le_add_right _ _

def Inv (c : Nat) (s : State) : Prop :=
  s.pending.length ≤ c ∧ (s.excluded = false → s.late = 0) ∧
  (s.excluded = true → s.late + s.pending.length ≤ c)

theorem inv_step {c : Nat} {s t : State} (hi : Inv c s) (h : Step (some c) s t) : Inv c t := by
  obtain ⟨hp, h0, h1⟩ := hi
  cases h with
  | reserve hfalse _ _ hcap =>
    exact ⟨hcap c rfl, fun _ => h0 hfalse, fun htrue => tf (htrue.symm.trans hfalse)⟩
  | persistEarly hfalse hmem =>
    exact ⟨dropLe _ _ _ (length_remove _ _ hmem) hp, fun _ => h0 hfalse,
      fun htrue => tf (htrue.symm.trans hfalse)⟩
  | persistLate htrue hmem =>
    exact ⟨dropLe _ _ _ (length_remove _ _ hmem) hp, fun hf => tf (htrue.symm.trans hf),
      fun _ => shiftLe _ _ _ _ (length_remove _ _ hmem) (h1 htrue)⟩
  | exclude =>
    refine ⟨hp, fun hf => tf hf, fun _ => ?_⟩
    show s.late + s.pending.length ≤ c
    cases he : s.excluded with
    | false =>
      rw [h0 he, Nat.zero_add]
      exact hp
    | true => exact h1 he
  | refused _ => exact ⟨hp, h0, h1⟩

theorem inv_reach {c : Nat} {t : State} (h : Reach (some c) init t) : Inv c t := by
  induction h with
  | refl => exact ⟨Nat.zero_le c, fun _ => rfl, fun h => tf h.symm⟩
  | step _ hs ih => exact inv_step ih hs

/- With a cap `c`, at most `c` effects are stored after the cut, in every execution. -/
theorem budget {c : Nat} {t : State} (h : Reach (some c) init t) : t.late ≤ c := by
  obtain ⟨_, h0, h1⟩ := inv_reach h
  cases he : t.excluded with
  | false =>
    rw [h0 he]
    exact Nat.zero_le c
  | true => exact Nat.le_trans (Nat.le_add_right _ _) (h1 he)

def keys : Nat → List Key
  | 0 => []
  | n + 1 => n :: keys n

theorem mem_keys : ∀ {n k : Nat}, k ∈ keys n → k < n
  | 0, k, h => by
    have h' : k ∈ ([] : List Key) := h
    cases h'
  | n + 1, k, h => by
    have h' : k ∈ n :: keys n := h
    cases h' with
    | head => exact Nat.lt_succ_self _
    | tail _ h1 => exact Nat.lt_succ_of_lt (mem_keys h1)

theorem length_keys : ∀ n, (keys n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (length_keys n)

theorem fill (cap : Option Nat) : ∀ n, (∀ c, cap = some c → n ≤ c) →
    Reach cap init ⟨keys n, [], false, 0⟩
  | 0, _ => Reach.refl
  | n + 1, h => by
    have r := fill cap n (fun c hc => Nat.le_of_succ_le (h c hc))
    have st : Step cap ⟨keys n, [], false, 0⟩ ⟨n :: keys n, [], false, 0⟩ :=
      Step.reserve (s := ⟨keys n, [], false, 0⟩) (k := n) rfl
        (fun hm => Nat.lt_irrefl n (mem_keys hm))
        (fun hm => by
          have h' : n ∈ ([] : List Key) := hm
          cases h')
        (fun c hc => by
          show (keys n).length < c
          rw [length_keys]
          exact h c hc)
    exact Reach.step r st

theorem drain (cap : Option Nat) : ∀ n stored late,
    ∃ st, Reach cap ⟨keys n, stored, true, late⟩ ⟨[], st, true, late + n⟩
  | 0, stored, _ => ⟨stored, Reach.refl⟩
  | n + 1, stored, late => by
    obtain ⟨st, r⟩ := drain cap n (n :: stored) (late + 1)
    have hstep : Step cap ⟨n :: keys n, stored, true, late⟩
        ⟨remove n (n :: keys n), n :: stored, true, late + 1⟩ :=
      Step.persistLate (s := ⟨n :: keys n, stored, true, late⟩) (k := n) rfl (List.Mem.head _)
    rw [remove_head] at hstep
    have e : late + 1 + n = late + (n + 1) := by
      rw [Nat.add_right_comm, Nat.add_assoc]
    have r' := Reach.head hstep r
    rw [e] at r'
    exact ⟨st, r'⟩

theorem reaches (cap : Option Nat) (n : Nat) (h : ∀ c, cap = some c → n ≤ c) :
    ∃ t, Reach cap init t ∧ t.late = n := by
  have r1 := fill cap n h
  have r2 : Reach cap init ⟨keys n, [], true, 0⟩ := Reach.step r1 Step.exclude
  obtain ⟨st, r3⟩ := drain cap n [] 0
  exact ⟨⟨[], st, true, 0 + n⟩, Reach.trans r2 r3, Nat.zero_add n⟩

/- The bound is exact: some execution stores `c` late effects. -/
theorem tight (c : Nat) : ∃ t, Reach (some c) init t ∧ t.late = c :=
  reaches (some c) c (fun c' hc => by
    cases hc
    exact Nat.le_refl _)

/- Without a cap there is no bound. -/
theorem unbounded (n : Nat) : ∃ t, Reach none init t ∧ t.late = n :=
  reaches none n (fun c hc => by cases hc)

/- A refused attempt after the cut leaves the state as it was. -/
theorem refusedChangesNothing {cap : Option Nat} {s : State} (h : s.excluded = true) :
    Step cap s s := Step.refused h

end Exposure

#print axioms Exposure.afterCut
#print axioms Exposure.lateAfterCut
#print axioms Exposure.budget
#print axioms Exposure.tight
#print axioms Exposure.unbounded
