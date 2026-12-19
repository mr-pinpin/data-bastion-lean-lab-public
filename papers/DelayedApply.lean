import VersionedApply

/- The unit of comparison is the entire original request, including its
   principal, attempt and schema. A relay is not a substitute principal.
   Quantification over all answers includes the authentic positive answer
   when eligible at the source. No availability assumption is proved. -/
namespace DelayedApply
open VersionedApply

abbrev Scope := Call → Prop

def Safe (pending : Scope) (s t : Snapshot) : Prop :=
  ∀ c, pending c → ∀ peer a, commit s t peer c a = true →
    eligible t peer c ∧ a = expected t c

def Preserves (pending : Scope) (s t : Snapshot) : Prop :=
  s.rev = t.rev → ∀ c, pending c → eligible s c.node c → eligible t c.node c

variable {s t u : Snapshot} {c : Call} {pending : Scope}

theorem accepts (e : eligible s c.node c) (same : s.rev = t.rev) :
    commit s t c.node c (expected s c) = true := by
  unfold commit
  rw [if_pos same]
  unfold check
  exact decide_eq_true ⟨rfl, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, rfl⟩

theorem exactCondition : Safe pending s t ↔ Preserves pending s t := by
  constructor
  · intro safe same q m e
    exact (safe q m _ _ (accepts e same)).1
  · intro keep q m peer a h
    obtain ⟨same, ok⟩ := fence h
    obtain ⟨early, ans⟩ := checked ok
    have ident := early.1
    subst peer
    refine ⟨keep same q m early, ?_⟩
    unfold expected at *
    rw [← same]
    exact ans

theorem coherentEnough (coh : ∀ q, pending q → Coherent s t q) :
    Preserves pending s t :=
  exactCondition.mp (fun q m _ _ h => endToEnd (coh q m) h)

/-- The stream's final predicate is a parameter, not Cedar or RBAC code.
    Its translation need only be sound on eligible requests at the target. -/
theorem atEffect {final : Call → Prop}
    (keep : Preserves pending s t)
    (bridge : ∀ q, pending q → eligible t q.node q → final q)
    (m : pending c) {peer : Nat} {a : Answer}
    (h : commit s t peer c a = true) : peer = c.node ∧ final c := by
  have e := (exactCondition.mpr keep c m peer a h).1
  have ident := e.1
  subst peer
  exact ⟨rfl, bridge _ m e⟩

/-- Each adjacent update is checked against the same pending scope.
    A return to the original revision through a different value is excluded. -/
theorem through (ab : Preserves pending s t) (bc : Preserves pending t u)
    (noReturn : s.rev = u.rev → s.rev = t.rev) : Preserves pending s u := by
  intro same q m early
  have st := noReturn same
  exact bc (st.symm.trans same) q m (ab st q m early)

private def allCalls : Scope := fun _ => True
private def put : Call := ⟨7, 1, 2, 8, 4, 9, 5, 3⟩
private def other : Call := {put with resource := 11}
private def active : Snapshot := ⟨10, 3, fun _ => true, fun _ => true, fun _ => true⟩
private def restricted : Snapshot := {active with policy := fun q => decide (q.resource = 8)}
private def withdrawn : Snapshot := {active with policy := fun _ => false}

/-- Adding permission for another object breaks equality on that object,
    while preserving all old grants and actually applying one of them. -/
theorem widening :
    Preserves allCalls restricted active ∧
    ¬ Coherent restricted active other ∧
    commit restricted active put.node put (expected restricted put) = true := by
  refine ⟨?_, ?_, rfl⟩
  · intro _ _ _ e
    exact ⟨rfl, e.2.1, rfl, rfl, rfl⟩
  · intro h
    exact Bool.noConfusion (show false = true from (h rfl).2.2.2)

theorem lostPermission :
    restricted.admitted put.node = withdrawn.admitted put.node ∧
    restricted.schema = withdrawn.schema ∧ restricted.policy put = true ∧
    withdrawn.policy put = false ∧
    commit restricted withdrawn put.node put (expected restricted put) = true ∧
    ¬ Safe allCalls restricted withdrawn := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have e := (h put trivial put.node (expected restricted put) rfl).1
  exact Bool.noConfusion (show false = true from e.2.2.2.2)

private def between : Snapshot := {withdrawn with rev := 11}

theorem reused :
    Safe allCalls restricted between ∧ Safe allCalls between withdrawn ∧
    ¬ Safe allCalls restricted withdrawn := by
  refine ⟨exactCondition.mpr ?_, exactCondition.mpr ?_, lostPermission.2.2.2.2.2⟩
  · intro h
    exact False.elim ((by decide : (10 : Nat) ≠ 11) h)
  · intro h
    exact False.elim ((by decide : (11 : Nat) ≠ 10) h)

/-- Endpoint safety does not revoke a pre-existing attempt forever. -/
theorem readmission :
    Safe allCalls restricted active ∧
    commit restricted between put.node put (expected restricted put) = false ∧
    between.policy put = false ∧ active.policy put = true ∧
    commit restricted active put.node put (expected restricted put) = true :=
  ⟨exactCondition.mpr widening.1, rfl, rfl, rfl, rfl⟩

end DelayedApply
