/- Exact deterministic identification after a trusted closure and a fixed
   piece of retained evidence. An old query sees only the old plan.
   Each fresh key adds one freely chosen bit and just its own query.
   A leaf needs at most one compatible plan (impossible branches are free). -/
namespace RecoveryMargin

structure Problem where
  Plan : Type
  Key : Type
  read : Key → Plan → Bool
  possible : Plan → Prop

def unique (g : Problem) : Prop :=
  ∀ x y, g.possible x → g.possible y → x = y

def after (g : Problem) (i : g.Key) (b : Bool) : Problem :=
  { g with possible := fun x => g.possible x ∧ g.read i x = b }

def Can : Nat → Problem → Prop
  | 0, g => unique g
  | q+1, g => unique g ∨ ∃ i : g.Key, ∀ b, Can q (after g i b)

def query {I X : Type} (f : I → X → Bool) : Option I → (Bool × X) → Bool
  | none, x => x.1
  | some i, x => f i x.2

def extra (g : Problem) : Problem where
  Plan := Bool × g.Plan
  Key := Option g.Key
  read := query g.read
  possible := fun x => g.possible x.2

def batch : Nat → Problem → Problem
  | 0, g => g
  | m+1, g => extra (batch m g)

def Minimum (g : Problem) (d : Nat) : Prop :=
  Can d g ∧ ∀ q, Can q g → d ≤ q

variable {g : Problem} {q d : Nat}

private theorem stop (u : unique g) : Can q g := by
  cases q with
  | zero => exact u
  | succ => exact Or.inl u

private theorem more (h : Can q g) : Can (q+1) g := by
  induction q generalizing g with
  | zero => exact Or.inl h
  | succ q ih =>
    rcases h with u | ⟨i, branches⟩
    · exact Or.inl u
    · exact Or.inr ⟨i, fun b => ih (branches b)⟩

/-- Run the old strategy, then read the new key. -/
theorem extend (h : Can q g) : Can (q+1) (extra g) := by
  have finish : ∀ (s : Problem) (n : Nat), unique s → Can (n+1) (extra s) := by
    intro s n u
    refine Or.inr ⟨none, fun b => stop ?_⟩
    intro x y hx hy
    exact Prod.ext (Eq.trans hx.2 (Eq.symm hy.2)) (u x.2 y.2 hx.1 hy.1)
  induction q generalizing g with
  | zero => exact finish g 0 h
  | succ q ih =>
    rcases h with u | ⟨i, branches⟩
    · exact finish g _ u
    · exact Or.inr ⟨some i, fun b => ih (branches b)⟩

/-- Simulate a subtree with the first bit fixed to false. It can be
    queried again, in which case we follow the false branch for free. -/
private theorem freeze (q : Nat) (s : Problem) (p : (extra s).Plan → Prop)
    (incl : ∀ x, s.possible x → p (false, x))
    (h : Can q { extra s with possible := p }) : Can q s := by
  have solved : ∀ (t : Problem) (p' : (extra t).Plan → Prop),
      (∀ x, t.possible x → p' (false,x)) →
      unique { extra t with possible := p' } → unique t := by
    intro t p' inc u x y hx hy
    exact congrArg Prod.snd (u (false,x) (false,y) (inc x hx) (inc y hy))
  induction q generalizing s with
  | zero => exact solved s p incl h
  | succ q ih =>
    rcases h with u | ⟨i, branches⟩
    · exact Or.inl (solved s p incl u)
    · change Option s.Key at i
      cases i with
      | none =>
        exact more (ih s (fun z => p z ∧ z.1 = false)
          (fun x hx => ⟨incl x hx, rfl⟩) (branches false))
      | some j =>
        exact Or.inr ⟨j, fun b => ih (after s j b)
          (fun z => p z ∧ s.read j z.2 = b)
          (fun x hx => ⟨incl x hx.1, hx.2⟩) (branches b)⟩

private theorem impossible (u : unique (extra g)) (x : g.Plan) (hx : g.possible x) :
    False := Bool.noConfusion (congrArg Prod.fst (u (true,x) (false,x) hx hx))

/-- Erase the first query of the new key on each path. No ordering of the
    queries is assumed, and empty branches do not need such a query. -/
theorem prune (h : Can (q+1) (extra g)) : Can q g := by
  induction q generalizing g with
  | zero =>
    intro x y hx hy
    rcases h with u | ⟨i, branches⟩
    · exact False.elim (impossible u x hx)
    · change Option g.Key at i
      cases i with
      | none => exact freeze 0 g _ (fun _ h' => ⟨h', rfl⟩) (branches false) x y hx hy
      | some j =>
        exact False.elim (impossible (g := after g j (g.read j x))
          (branches (g.read j x)) x ⟨hx,rfl⟩)
  | succ q ih =>
    rcases h with u | ⟨i, branches⟩
    · exact stop (fun x _ hx _ => False.elim (impossible u x hx))
    · change Option g.Key at i
      cases i with
      | none => exact freeze _ g _ (fun _ h' => ⟨h', rfl⟩) (branches false)
      | some j => exact Or.inr ⟨j, fun b => ih (g := after g j b) (branches b)⟩

theorem additive (m : Nat) (inh : ∃ x, g.possible x) (opt : Minimum g d) :
    Minimum (batch m g) (d+m) := by
  induction m with
  | zero => exact opt
  | succ m ih =>
    refine ⟨extend ih.1, ?_⟩
    intro q h
    cases q with
    | succ q => exact Nat.succ_le_succ (ih.2 q (prune h))
    | zero =>
      have witness : ∀ n, ∃ x, (batch n g).possible x := by
        intro n
        induction n with
        | zero => exact inh
        | succ _ prev =>
          obtain ⟨x,hx⟩ := prev
          exact ⟨(false,x), hx⟩
      obtain ⟨x,hx⟩ := witness m
      exact False.elim (impossible (g := batch m g) h x hx)

theorem fits (m : Nat) (inh : ∃ x, g.possible x) (opt : Minimum g d) :
    Can q (batch m g) ↔ d+m ≤ q := by
  have result := additive m inh opt
  refine ⟨result.2 q, ?_⟩
  intro h
  induction h with
  | refl => exact result.1
  | step _ ih => exact more ih

def pair (f : Bool → Bool) : Problem where
  Plan := Bool × Bool
  Key := Bool
  read := fun i x => if i then x.2 else x.1
  possible := fun x => x.2 = f x.1

/-- Identity or negation represents the two possible relation reports.
    The same proof works for any known function of the first outcome. -/
theorem pairDepth (f : Bool → Bool) : Minimum (pair f) 1 := by
  constructor
  · refine Or.inr ⟨false, ?_⟩
    intro b x y hx hy
    have h : x.1 = y.1 := Eq.trans hx.2 (Eq.symm hy.2)
    exact Prod.ext h (Eq.trans hx.1 (Eq.trans (congrArg f h) (Eq.symm hy.1)))
  · intro q h
    cases q with
    | zero => exact Bool.noConfusion (congrArg Prod.fst
        (h (true, f true) (false, f false) rfl rfl))
    | succ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem twoReads (f : Bool → Bool) :
    Can 2 (batch 1 (pair f)) ∧ ¬ Can 2 (batch 2 (pair f)) := by
  have witness : ∃ x, (pair f).possible x := ⟨(false, f false), rfl⟩
  exact ⟨(fits 1 witness (pairDepth f)).mpr (Nat.le_refl 2),
    fun h => Nat.lt_irrefl 2 ((fits 2 witness (pairDepth f)).mp h)⟩

/-- If the new key just copies the first outcome, one read still suffices. -/
def copied (f : Bool → Bool) : Problem :=
  { extra (pair f) with possible := fun z => (pair f).possible z.2 ∧ z.1 = z.2.1 }

theorem dependent (f : Bool → Bool) :
    Can 1 (copied f) ∧ ¬ Can 1 (extra (pair f)) := by
  constructor
  · refine Or.inr ⟨none, ?_⟩
    intro b x y hx hy
    have h : x.1 = y.1 := Eq.trans hx.2 (Eq.symm hy.2)
    have j : x.2.1 = y.2.1 := Eq.trans (Eq.symm hx.1.2) (Eq.trans h hy.1.2)
    exact Prod.ext h (Prod.ext j (Eq.trans hx.1.1
      (Eq.trans (congrArg f j) (Eq.symm hy.1.1))))
  · intro h
    exact Nat.lt_irrefl 0 ((pairDepth f).2 0 (prune h))

end RecoveryMargin
