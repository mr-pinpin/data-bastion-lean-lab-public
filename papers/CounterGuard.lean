import Twin

/-! Exactness for one fixed policy, peer and permission under Twin's update rules. -/
namespace CounterGuard
open Twin

variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]
  {D : Decision U R P} {ps : List (Rule R P)} {u : U} {p : P}

/-- For flat rules, any allowed request has a witness with only one role.
    Removing the other roles cannot activate a forbid. -/
theorem singleRole (c : CedarLike D) {m : Members U R}
    (yes : D ps m ⟨u, p⟩ = true) :
    ∃ r, D ps (setRole none0 u r true) ⟨u, p⟩ = true := by
  obtain ⟨x, hx, he, hr, hp⟩ := byRole c yes
  refine ⟨x.role, c.permits hx he (satOf (setRoleSame _ u x.role true) hp) ?_⟩
  intro y hy hf
  cases hs : sat (setRole none0 u x.role true) ⟨u, p⟩ y with
  | false => rfl
  | true =>
    obtain ⟨held, same⟩ := both hs
    have eq : y.role = x.role := by
      change (if u = u then (if y.role = x.role then true else false) else false) = true at held
      rw [if_pos rfl] at held
      split at held
      · assumption
      · cases held
    have old : m u y.role = true := by rw [eq]; exact hr
    have veto : D ps m ⟨u, p⟩ = false := c.forbids hy hf (pair old same)
    cases veto.symm.trans yes

/-- Revoking an absent role increments the counter but leaves the request denied. -/
theorem emptyRevocation (c : CedarLike D) (r : R) :
    D ps (setRole none0 u r false) ⟨u, p⟩ = false := by
  apply defaultDeny c
  intro y _ _
  change ((if u = u then (if y.role = r then false else false) else false) &&
    decide (y.perm = p)) = false
  rw [if_pos rfl]
  split <;> rfl

def observe (D : Decision U R P) (ps : List (Rule R P)) (es : List (Event U R P)) :=
  run D ⟨ps, .epoch, false⟩ (init none0) es

/-- The guard may be chosen specifically for these rules, this peer and this
    permission. It sees the whole stream and all users' counters. -/
def Exact (D : Decision U R P) (ps : List (Rule R P)) (u : U) (p : P)
    (g : Twin.Stream U P → (U → Nat) → P → Bool) : Prop :=
  ∀ (es : List (Event U R P)) (st : Twin.Stream U P),
    (observe D ps es).stream = some st → st.peer = u →
    g st (observe D ps es).epochOf p = D ps (observe D ps es).member ⟨u, p⟩

/-- Even from an empty initial assignment, the only permissions that admit
    exact guards of this form are those that can never be granted. -/
theorem exactIff (c : CedarLike D) (ps : List (Rule R P)) (u : U) (p : P) :
    (∃ g, Exact D ps u p g) ↔ ∀ m, D ps m ⟨u, p⟩ = false := by
  constructor
  · rintro ⟨g, hg⟩ m
    cases allowed : D ps m ⟨u, p⟩ with
    | false => rfl
    | true =>
      obtain ⟨r, yes⟩ := singleRole c allowed
      let st : Twin.Stream U P := ⟨u, fun q => D ps none0 ⟨u, q⟩, 0⟩
      have keep := dropKeep u (some st)
      have a := hg [.open u, .assign u r] st keep rfl
      have b := hg [.open u, .revoke u r] st keep rfl
      have no := emptyRevocation (ps := ps) (u := u) (p := p) c r
      have clash : true = false := yes.symm.trans (a.symm.trans (b.trans no))
      cases clash
  · intro never
    exact ⟨fun _ _ _ => false, fun es _ _ _ => (never (observe D ps es).member).symm⟩

/-- A second allowed singleton cannot introduce a veto on the first.
    This uses the fact that each rule tests exactly one role. -/
theorem twoAllowed (c : CedarLike D) {r s : R}
    (a : D ps (setRole none0 u r true) ⟨u, p⟩ = true)
    (b : D ps (setRole none0 u s true) ⟨u, p⟩ = true) :
    D ps (setRole (setRole none0 u r true) u s true) ⟨u, p⟩ = true := by
  obtain ⟨x, hx, he, held, hp⟩ := byRole c a
  have keep : setRole (setRole none0 u r true) u s true u x.role = true := by
    by_cases h : x.role = s
    · rw [h]; exact setRoleSame _ u s true
    · rw [setRoleOtherRole _ u _ h]; exact held
  refine c.permits hx he (satOf keep hp) ?_
  intro y hy hf
  unfold sat
  change (setRole _ u s true u y.role && decide (y.perm = p)) = false
  by_cases h : y.role = s
  · have veto := notForbidden c b y hy hf
    change (setRole none0 u s true u y.role && decide (y.perm = p)) = false at veto
    rw [h, setRoleSame] at veto ⊢
    exact veto
  · rw [setRoleOtherRole _ u true h]
    exact notForbidden c a y hy hf

/-- Agreement on one trace from an empty opening. The observations in the
    two traces of each pair are definitionally identical. -/
def Agrees (D : Decision U R P) (ps : List (Rule R P)) (u : U) (p : P)
    (g : Twin.Stream U P → (U → Nat) → P → Bool) (xs : List (Event U R P)) : Prop :=
  let t := observe D ps (.open u :: xs)
  g ⟨u, fun q => D ps none0 ⟨u, q⟩, 0⟩ t.epochOf p = D ps t.member ⟨u, p⟩

/-- With a choice of two distinct roles, every usable permission admits an
    ambiguity even if every update must actually change membership. -/
theorem effectiveChanges (c : CedarLike D) {m : Members U R}
    (yes : D ps m ⟨u, p⟩ = true) (other : ∀ r : R, ∃ s, r ≠ s) :
    ∃ r s : R, r ≠ s ∧ ∀ g, ¬
      (Agrees D ps u p g [.assign u r] ∧ Agrees D ps u p g [.assign u s] ∧
       Agrees D ps u p g [.assign u r, .assign u s] ∧
       Agrees D ps u p g [.assign u r, .revoke u r]) := by
  obtain ⟨r, a⟩ := singleRole c yes
  obtain ⟨s, ne⟩ := other r
  refine ⟨r, s, ne, ?_⟩
  rintro g ⟨ar, as', ars, arr⟩
  cases b : D ps (setRole none0 u s true) ⟨u, p⟩ with
  | false =>
    have clash : true = false := a.symm.trans (ar.symm.trans (as'.trans b))
    cases clash
  | true =>
    have no : D ps (setRole (setRole none0 u r true) u r false) ⟨u, p⟩ = false := by
      apply defaultDeny c
      intro y _ _
      change (setRole _ u r false u y.role && decide (y.perm = p)) = false
      by_cases h : y.role = r
      · rw [h, setRoleSame]; rfl
      · rw [setRoleOtherRole _ u false h, setRoleOtherRole _ u true h]; rfl
    have clash : true = false :=
      (twoAllowed c a b).symm.trans (ars.symm.trans (arr.trans no))
    cases clash

end CounterGuard
