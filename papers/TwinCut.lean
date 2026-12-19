import Twin

/-
A cut and a resumption, written as role changes on the twin.

One role permits a permission. A second role, the quarantine, forbids it.
Cutting a user is assigning the quarantine role; resuming is revoking it.
The results below are corollaries of `Twin`: they say what each way of
checking a message does with a stream that was already open when the cut
came, and with the same stream when the cut is lifted.

Everything is abstract. No product code, no real protocol, no time.
-/
set_option linter.unusedSectionVars false

namespace TwinCut
open Twin

variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]

/-- Role `r` permits `p`; role `q`, the quarantine, forbids it. -/
def cutRules (r q : R) (p : P) : List (Rule R P) :=
  [⟨.permit, r, p⟩, ⟨.forbid, q, p⟩]

theorem held {D : Decision U R P} (c : CedarLike D) (m : Members U R) (u : U)
    (r q : R) (p : P) (hq : m u q = true) :
    D (cutRules r q p) m ⟨u, p⟩ = false :=
  quarantine c (List.Mem.tail _ (List.Mem.head _)) hq

theorem free {D : Decision U R P} (c : CedarLike D) (m : Members U R) (u : U)
    (r q : R) (p : P) (hr : m u r = true) (hq : m u q = false) :
    D (cutRules r q p) m ⟨u, p⟩ = true := by
  refine c.permits (x := ⟨.permit, r, p⟩) (List.Mem.head _) rfl (satOf hr rfl) ?_
  intro y hy hye
  cases hy with
  | head => cases hye
  | tail _ h' =>
    cases h' with
    | head =>
      show (m u q && decide (p = p)) = false
      rw [hq]
      rfl
    | tail _ h'' => cases h''

theorem runSnoc (D : Decision U R P) (cfg : Config R P) (e : Event U R P) :
    ∀ (es : List (Event U R P)) (s : State U R P),
      run D cfg s (es ++ [e]) = step D cfg (run D cfg s es) e
  | [], _ => rfl
  | e' :: es, s => runSnoc D cfg e es (step D cfg s e')

/-- If the record stays clean, a message the decision refuses now adds
    nothing to it. -/
theorem noEffect {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Twin.Stream U P} {p : P}
    (clean : Clean (step D cfg s (.send p)).log) (hst : s.stream = some st)
    (no : D cfg.rules s.member ⟨st.peer, p⟩ = false) :
    (step D cfg s (.send p)).log = s.log := by
  cases hp : passes D cfg.rules cfg.check s st p with
  | false => exact sendBlocked hst hp
  | true =>
    have hlog : (step D cfg s (.send p)).log
        = Entry.mk st.peer p (!D cfg.rules s.member ⟨st.peer, p⟩) :: s.log := by
      show emitOn D cfg.rules cfg.check s p s.stream = _
      rw [hst]
      show cond (passes D cfg.rules cfg.check s st p)
        (Entry.mk st.peer p (!D cfg.rules s.member ⟨st.peer, p⟩) :: s.log) s.log = _
      rw [hp]
      rfl
    rw [hlog] at clean
    have bad : (!D cfg.rules s.member ⟨st.peer, p⟩) = false :=
      clean _ (List.Mem.head _)
    rw [no] at bad
    have bad' : true = false := bad
    cases bad'

/-- **The cut reaches the open stream.** In every configuration in which a
    role change reaches a stream, and in every state a run can reach: while
    the peer holds the quarantine role, a message asking for the permission
    produces no effect. -/
theorem cutCloses {D : Decision U R P} (c : CedarLike D) {cfg : Config R P}
    (good : Reaches cfg) {r q : R} {p : P} (hr : cfg.rules = cutRules r q p)
    (m : Members U R) (es : List (Event U R P)) {st : Twin.Stream U P}
    (hst : (run D cfg (init m) es).stream = some st)
    (hq : (run D cfg (init m) es).member st.peer q = true) :
    (step D cfg (run D cfg (init m) es) (.send p)).log
      = (run D cfg (init m) es).log := by
  have clean : Clean (run D cfg (init m) (es ++ [.send p])).log :=
    freshFromStart c good m (es ++ [.send p])
  rw [runSnoc D cfg (.send p) es (init m)] at clean
  have no : D cfg.rules (run D cfg (init m) es).member ⟨st.peer, p⟩ = false := by
    rw [hr]
    exact held c _ st.peer r q p hq
  exact noEffect clean hst no

/-! ## The answer fixed at open misses the cut -/

/-- The answer is computed at open and a role change does not close the
    stream. -/
def openCut (r q : R) (p : P) : Config R P := ⟨cutRules r q p, .atOpen, false⟩

/-- The plain counter: a moved counter refuses the message. -/
def countCut (r q : R) (p : P) : Config R P := ⟨cutRules r q p, .epoch, false⟩

/-- A moved counter makes the check decide again. -/
def refreshCut (r q : R) (p : P) : Config R P := ⟨cutRules r q p, .refresh, false⟩

/-- The stream opened by `u` while holding the permit role only. -/
def cutStream (D : Decision U R P) (u : U) (r q : R) (p : P) : Twin.Stream U P :=
  ⟨u, fun x => D (cutRules r q p) (setRole (none0 : Members U R) u r true) ⟨u, x⟩,
    bump (fun _ => 0) u u⟩

/-- The state after: assign the permit role, open, assign the quarantine. -/
def afterCut (D : Decision U R P) (cfg : Config R P) (u : U) (r q : R) :
    State U R P :=
  run D cfg (init none0) [.assign u r, .open u, .assign u q]

/-- **Fixed at open, the cut is missed.** A stream opened before the
    quarantine keeps producing effects during it, and there is no bound on
    how many. -/
theorem cutMissed {D : Decision U R P} (c : CedarLike D) (u : U) {r q : R}
    (h : q ≠ r) (p : P) (n : Nat) :
    stales (run D (openCut r q p) (init none0)
      (.assign u r :: .open u :: .assign u q :: List.replicate n (.send p))).log
      = n := by
  have hst : (afterCut D (openCut r q p) u r q).stream
      = some (cutStream D u r q p) := by
    show drop false u (some (cutStream D u r q p)) = some (cutStream D u r q p)
    exact dropKeep u _
  have hg : (cutStream D u r q p).grant p = true :=
    free c _ u r q p (setRoleSame _ u r true) (setRoleOtherRole _ u true h)
  have no : D (openCut r q p).rules (afterCut D (openCut r q p) u r q).member
      ⟨(cutStream D u r q p).peer, p⟩ = false :=
    held c _ u r q p (setRoleSame _ u q true)
  have key := manySends (D := D) (cfg := openCut r q p)
    (st := cutStream D u r q p) (p := p) rfl hg n
    (afterCut D (openCut r q p) u r q) hst no
  have z : stales (afterCut D (openCut r q p) u r q).log = 0 := rfl
  rw [z, Nat.zero_add] at key
  exact key

/-! ## Lifting the cut -/

theorem liftedHolds (u : U) {r q : R} (h : q ≠ r) :
    setRole (setRole (setRole (none0 : Members U R) u r true) u q true)
      u q false u r = true := by
  have h' : r ≠ q := fun e => h e.symm
  rw [setRoleOtherRole _ u false h', setRoleOtherRole _ u true h']
  exact setRoleSame _ u r true

/-- **Resuming with the refreshing check.** On one stream: the message sent
    during the quarantine produces nothing, and the message sent after the
    quarantine is lifted produces its effect, with no reopening. -/
theorem resumeExact {D : Decision U R P} (c : CedarLike D) (u : U) {r q : R}
    (h : q ≠ r) (p : P) :
    (run D (refreshCut r q p) (init none0)
      [.assign u r, .open u, .assign u q, .send p, .revoke u q, .send p]).log
      = [⟨u, p, false⟩] := by
  have hst1 : (run D (refreshCut r q p) (init none0)
      [.assign u r, .open u, .assign u q]).stream
      = some (cutStream D u r q p) := by
    show drop false u (some (cutStream D u r q p)) = some (cutStream D u r q p)
    exact dropKeep u _
  have key1 := refreshExact c (cfg := refreshCut r q p) rfl none0
    [.assign u r, .open u, .assign u q] p hst1
  have no1 : D (refreshCut r q p).rules
      (run D (refreshCut r q p) (init none0)
        [.assign u r, .open u, .assign u q]).member
      ⟨(cutStream D u r q p).peer, p⟩ = false :=
    held c _ u r q p (setRoleSame _ u q true)
  rw [no1] at key1
  have hl : (run D (refreshCut r q p) (init none0)
      [.assign u r, .open u, .assign u q, .send p, .revoke u q]).log = [] := key1
  have hst2 : (run D (refreshCut r q p) (init none0)
      [.assign u r, .open u, .assign u q, .send p, .revoke u q]).stream
      = some (cutStream D u r q p) := by
    show drop false u (some (cutStream D u r q p)) = some (cutStream D u r q p)
    exact dropKeep u _
  have key2 := refreshExact c (cfg := refreshCut r q p) rfl none0
    [.assign u r, .open u, .assign u q, .send p, .revoke u q] p hst2
  have yes2 : D (refreshCut r q p).rules
      (run D (refreshCut r q p) (init none0)
        [.assign u r, .open u, .assign u q, .send p, .revoke u q]).member
      ⟨(cutStream D u r q p).peer, p⟩ = true :=
    free c _ u r q p (liftedHolds u h) (setRoleSame _ u q false)
  rw [yes2, hl] at key2
  exact key2

/-- **Resuming with the plain counter.** After the quarantine is lifted the
    decision allows the request again, yet the stream that was open through
    the cut produces nothing. -/
theorem resumeBlocked {D : Decision U R P} (c : CedarLike D) (u : U) {r q : R}
    (h : q ≠ r) (p : P) :
    D (cutRules r q p)
        (run D (countCut r q p) (init none0)
          [.assign u r, .open u, .assign u q, .revoke u q]).member ⟨u, p⟩ = true ∧
      (run D (countCut r q p) (init none0)
          [.assign u r, .open u, .assign u q, .revoke u q, .send p]).log = [] := by
  refine ⟨free c _ u r q p (liftedHolds u h) (setRoleSame _ u q false), ?_⟩
  have hst : (run D (countCut r q p) (init none0)
      [.assign u r, .open u, .assign u q, .revoke u q]).stream
      = some (cutStream D u r q p) := by
    show drop false u (drop false u (some (cutStream D u r q p)))
      = some (cutStream D u r q p)
    rw [dropKeep u, dropKeep u]
  have no : passes D (countCut r q p).rules (countCut r q p).check
      (run D (countCut r q p) (init none0)
        [.assign u r, .open u, .assign u q, .revoke u q])
      (cutStream D u r q p) p = false := by
    show (decide (bump (fun _ => 0) u u
        = bump (bump (bump (fun _ => 0) u) u) u u)
      && (cutStream D u r q p).grant p) = false
    rw [bumpSame (bump (bump (fun _ => 0) u) u) u,
      bumpSame (bump (fun _ => 0) u) u,
      decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))]
    rfl
  exact sendBlocked hst no

end TwinCut

#print axioms TwinCut.cutCloses
#print axioms TwinCut.cutMissed
#print axioms TwinCut.resumeExact
#print axioms TwinCut.resumeBlocked
