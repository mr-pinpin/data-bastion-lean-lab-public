/-
A small formal twin of three layers, for reasoning about what survives when
they are composed:

* roles: users hold roles, rules attach an effect to a role and a permission,
  and an administrator assigns and revokes roles;
* a decision: any function that satisfies three hypotheses shaped like the
  basic theorems of a policy engine (an allow needs a satisfied permit rule, a
  satisfied forbid rule denies, a satisfied permit rule with no satisfied forbid
  rule allows). The engine itself is not imported;
* a channel: a stream is opened by a peer, and messages on it ask for effects.

The model is a function from a state and an event to the next state, so it can
be run. Each effect is logged with one audit bit, `stale`: whether the decision
taken on the roles held at that very instant would have refused it.

Everything is abstract. No product code, no real protocol, no time.
-/
set_option linter.unusedSectionVars false

namespace Twin

inductive Effect where
  | permit
  | forbid
  deriving DecidableEq

structure Rule (R P : Type) where
  effect : Effect
  role : R
  perm : P

structure Req (U P : Type) where
  user : U
  perm : P

/-- Who holds which role now. -/
abbrev Members (U R : Type) := U → R → Bool

abbrev Decision (U R P : Type) := List (Rule R P) → Members U R → Req U P → Bool

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

theorem pair {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha; cases hb; rfl

section
variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]

/-- A rule is satisfied by a request when the user holds its role and it names
    the requested permission. -/
def sat (m : Members U R) (q : Req U P) (x : Rule R P) : Bool :=
  m q.user x.role && decide (x.perm = q.perm)

/-- The three hypotheses on the decision. They mirror, for this rule shape, the
    basic authorization theorems of a policy engine; nothing is imported. -/
structure CedarLike (D : Decision U R P) : Prop where
  explicit : ∀ {ps m q}, D ps m q = true →
    ∃ x, x ∈ ps ∧ x.effect = .permit ∧ sat m q x = true
  forbids : ∀ {ps m q x}, x ∈ ps → x.effect = .forbid → sat m q x = true →
    D ps m q = false
  permits : ∀ {ps m q x}, x ∈ ps → x.effect = .permit → sat m q x = true →
    (∀ y, y ∈ ps → y.effect = .forbid → sat m q y = false) → D ps m q = true

theorem satOf {m : Members U R} {u : U} {p : P} {x : Rule R P}
    (hm : m u x.role = true) (hp : x.perm = p) : sat m ⟨u, p⟩ x = true :=
  pair hm (decide_eq_true hp)

/-- Default deny follows from the first hypothesis. -/
theorem defaultDeny {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m : Members U R} {q : Req U P}
    (none : ∀ x, x ∈ ps → x.effect = .permit → sat m q x = false) :
    D ps m q = false := by
  cases h : D ps m q with
  | false => rfl
  | true =>
    obtain ⟨x, hx, he, hs⟩ := c.explicit h
    have := (none x hx he).symm.trans hs
    cases this

/-- Role layer under the decision: an allow means the user holds a role that a
    permit rule ties to the requested permission. -/
theorem byRole {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m : Members U R} {u : U} {p : P}
    (h : D ps m ⟨u, p⟩ = true) :
    ∃ x, x ∈ ps ∧ x.effect = .permit ∧ m u x.role = true ∧ x.perm = p := by
  obtain ⟨x, hx, he, hs⟩ := c.explicit h
  have hb := both hs
  exact ⟨x, hx, he, hb.1, of_decide_eq_true hb.2⟩

/-- An allow also means that no forbid rule is satisfied. -/
theorem notForbidden {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m : Members U R} {q : Req U P}
    (h : D ps m q = true) :
    ∀ y, y ∈ ps → y.effect = .forbid → sat m q y = false := by
  intro y hy hye
  cases hs : sat m q y with
  | false => rfl
  | true =>
    have := (c.forbids hy hye hs).symm.trans h
    cases this

/-- A quarantine role: holding a role that a forbid rule ties to the permission
    denies it, whatever else the user holds. -/
theorem quarantine {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m : Members U R} {u : U} {p : P} {rq : R}
    (hx : (⟨.forbid, rq, p⟩ : Rule R P) ∈ ps) (hm : m u rq = true) :
    D ps m ⟨u, p⟩ = false :=
  c.forbids hx rfl (satOf hm rfl)

theorem satRow {m m' : Members U R} {q : Req U P}
    (h : ∀ r, m q.user r = m' q.user r) (x : Rule R P) :
    sat m q x = sat m' q x := by
  unfold sat; rw [h x.role]

theorem oneWay {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m m' : Members U R} {q : Req U P}
    (h : ∀ r, m q.user r = m' q.user r) (hd : D ps m q = true) :
    D ps m' q = true := by
  obtain ⟨x, hx, he, hs⟩ := c.explicit hd
  refine c.permits hx he ((satRow h x).symm.trans hs) ?_
  intro y hy hye
  cases hsy : sat m' q y with
  | false => rfl
  | true =>
    have h1 : sat m q y = true := (satRow h y).trans hsy
    have h2 := c.forbids hy hye h1
    have := h2.symm.trans hd
    cases this

/-- The decision about a user reads only that user's row of roles. -/
theorem ownRow {D : Decision U R P} (c : CedarLike D)
    {ps : List (Rule R P)} {m m' : Members U R} {q : Req U P}
    (h : ∀ r, m q.user r = m' q.user r) : D ps m q = D ps m' q := by
  cases h1 : D ps m q with
  | true => exact (oneWay c h h1).symm
  | false =>
    cases h2 : D ps m' q with
    | false => rfl
    | true =>
      have := oneWay c (fun r => (h r).symm) h2
      have := h1.symm.trans this
      cases this

/-! ## A decision that satisfies the hypotheses -/

def hit (e : Effect) (m : Members U R) (q : Req U P) : List (Rule R P) → Bool
  | [] => false
  | x :: xs => (decide (x.effect = e) && sat m q x) || hit e m q xs

def ref : Decision U R P :=
  fun ps m q => hit .permit m q ps && !hit .forbid m q ps

theorem hitFound {e : Effect} {m : Members U R} {q : Req U P} :
    ∀ {ps : List (Rule R P)}, hit e m q ps = true →
      ∃ x, x ∈ ps ∧ x.effect = e ∧ sat m q x = true
  | [], h => by cases h
  | x :: xs, h => by
    cases hx : (decide (x.effect = e) && sat m q x) with
    | true =>
      have hb := both hx
      exact ⟨x, List.Mem.head _, of_decide_eq_true hb.1, hb.2⟩
    | false =>
      have h' : hit e m q xs = true := by
        have h0 : ((decide (x.effect = e) && sat m q x) || hit e m q xs) = true := h
        rw [hx] at h0
        exact h0
      obtain ⟨y, hy, hye, hys⟩ := hitFound h'
      exact ⟨y, List.Mem.tail _ hy, hye, hys⟩

theorem hitOf {e : Effect} {m : Members U R} {q : Req U P} {x : Rule R P}
    (he : x.effect = e) (hs : sat m q x = true) :
    ∀ {ps : List (Rule R P)}, x ∈ ps → hit e m q ps = true
  | [], h => by cases h
  | y :: ys, h => by
    cases h with
    | head =>
      show ((decide (x.effect = e) && sat m q x) || hit e m q ys) = true
      rw [pair (decide_eq_true he) hs]
      rfl
    | tail _ h' =>
      show ((decide (y.effect = e) && sat m q y) || hit e m q ys) = true
      rw [hitOf he hs h']
      cases (decide (y.effect = e) && sat m q y) <;> rfl

theorem refCedarLike : CedarLike (ref : Decision U R P) where
  explicit := by
    intro ps m q h
    exact hitFound (both h).1
  forbids := by
    intro ps m q x hx he hs
    show (hit .permit m q ps && !hit .forbid m q ps) = false
    rw [hitOf he hs hx]
    cases hit .permit m q ps <;> rfl
  permits := by
    intro ps m q x hx he hs none
    show (hit .permit m q ps && !hit .forbid m q ps) = true
    rw [hitOf he hs hx]
    cases hf : hit .forbid m q ps with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hye, hys⟩ := hitFound hf
      have := (none y hy hye).symm.trans hys
      cases this

/-! ## The channel -/

/-- What runs when a message arrives on an open stream. -/
inductive Check where
  /-- decide again on the roles held now -/
  | perMessage
  /-- use the answer computed when the stream opened -/
  | atOpen
  /-- use the answer computed at open, after comparing a per-user counter -/
  | epoch
  /-- compare the counter; if it moved, decide again on the roles held now -/
  | refresh

structure Config (R P : Type) where
  rules : List (Rule R P)
  check : Check
  /-- a change to a user's roles closes that user's stream -/
  teardown : Bool

/-- What is fixed when a stream opens. -/
structure Stream (U P : Type) where
  peer : U
  grant : P → Bool
  epoch : Nat

structure Entry (U P : Type) where
  user : U
  perm : P
  /-- audit bit: the decision on the roles held at the instant of the effect
      would have refused it -/
  stale : Bool

structure State (U R P : Type) where
  member : Members U R
  epochOf : U → Nat
  stream : Option (Stream U P)
  log : List (Entry U P)

inductive Event (U R P : Type) where
  | assign (u : U) (r : R)
  | revoke (u : U) (r : R)
  | open (u : U)
  | send (p : P)
  | close

def init (m : Members U R) : State U R P := ⟨m, fun _ => 0, none, []⟩

def setRole (m : Members U R) (u : U) (r : R) (b : Bool) : Members U R :=
  fun u' r' => if u' = u then (if r' = r then b else m u' r') else m u' r'

def bump (e : U → Nat) (u : U) : U → Nat :=
  fun u' => if u' = u then e u' + 1 else e u'

def drop (t : Bool) (u : U) : Option (Stream U P) → Option (Stream U P)
  | none => none
  | some x => if t = true ∧ x.peer = u then none else some x

def change (cfg : Config R P) (s : State U R P) (u : U) (r : R) (b : Bool) :
    State U R P :=
  { member := setRole s.member u r b
    epochOf := bump s.epochOf u
    stream := drop cfg.teardown u s.stream
    log := s.log }

def passes (D : Decision U R P) (rules : List (Rule R P)) :
    Check → State U R P → Stream U P → P → Bool
  | .perMessage, s, st, p => D rules s.member ⟨st.peer, p⟩
  | .atOpen, _, st, p => st.grant p
  | .epoch, s, st, p => decide (st.epoch = s.epochOf st.peer) && st.grant p
  | .refresh, s, st, p =>
    cond (decide (st.epoch = s.epochOf st.peer)) (st.grant p)
      (D rules s.member ⟨st.peer, p⟩)

def emitOn (D : Decision U R P) (rules : List (Rule R P)) (check : Check)
    (s : State U R P) (p : P) : Option (Stream U P) → List (Entry U P)
  | none => s.log
  | some st =>
    cond (passes D rules check s st p)
      (⟨st.peer, p, !D rules s.member ⟨st.peer, p⟩⟩ :: s.log) s.log

def step (D : Decision U R P) (cfg : Config R P) (s : State U R P) :
    Event U R P → State U R P
  | .assign u r => change cfg s u r true
  | .revoke u r => change cfg s u r false
  | .open u =>
    { s with
      stream := some (Stream.mk u (fun p => D cfg.rules s.member ⟨u, p⟩) (s.epochOf u)) }
  | .send p => { s with log := emitOn D cfg.rules cfg.check s p s.stream }
  | .close => { s with stream := none }

def run (D : Decision U R P) (cfg : Config R P) (s : State U R P)
    (es : List (Event U R P)) : State U R P :=
  es.foldl (step D cfg) s

def Clean (l : List (Entry U P)) : Prop := ∀ e, e ∈ l → e.stale = false

def stales : List (Entry U P) → Nat
  | [] => 0
  | e :: l => cond e.stale (stales l + 1) (stales l)

theorem setRoleSame (m : Members U R) (u : U) (r : R) (b : Bool) :
    setRole m u r b u r = b := by
  show (if u = u then (if r = r then b else m u r) else m u r) = b
  rw [if_pos rfl, if_pos rfl]

theorem setRoleOtherRole (m : Members U R) (u : U) {r r' : R} (b : Bool)
    (h : r' ≠ r) : setRole m u r b u r' = m u r' := by
  show (if u = u then (if r' = r then b else m u r') else m u r') = m u r'
  rw [if_pos rfl, if_neg h]

theorem setRoleOther (m : Members U R) {u u' : U} (r : R) (b : Bool) (r' : R)
    (h : u' ≠ u) : setRole m u r b u' r' = m u' r' := by
  show (if u' = u then (if r' = r then b else m u' r') else m u' r') = m u' r'
  rw [if_neg h]

theorem bumpSame (e : U → Nat) (u : U) : bump e u u = e u + 1 := by
  show (if u = u then e u + 1 else e u) = e u + 1
  rw [if_pos rfl]

theorem bumpOther (e : U → Nat) {u u' : U} (h : u' ≠ u) :
    bump e u u' = e u' := by
  show (if u' = u then e u' + 1 else e u') = e u'
  rw [if_neg h]

theorem dropSome {t : Bool} {u : U} {o : Option (Stream U P)} {st : Stream U P}
    (h : drop t u o = some st) : o = some st ∧ ¬ (t = true ∧ st.peer = u) := by
  cases o with
  | none => cases h
  | some x =>
    have h0 : (if t = true ∧ x.peer = u then none else some x) = some st := h
    by_cases hc : t = true ∧ x.peer = u
    · rw [if_pos hc] at h0; cases h0
    · rw [if_neg hc] at h0; cases h0; exact ⟨rfl, hc⟩

theorem dropKeep (u : U) (o : Option (Stream U P)) : drop false u o = o := by
  cases o with
  | none => rfl
  | some x =>
    show (if false = true ∧ x.peer = u then none else some x) = some x
    rw [if_neg (fun h => Bool.noConfusion h.1)]

/-! ## Invariants -/

/-- An open stream never carries a counter ahead of its peer's, and while the
    two are equal its stored answers are the answers the decision gives now. -/
def Synced (D : Decision U R P) (cfg : Config R P) (s : State U R P) : Prop :=
  ∀ st, s.stream = some st →
    st.epoch ≤ s.epochOf st.peer ∧
    (st.epoch = s.epochOf st.peer →
      ∀ p, st.grant p = D cfg.rules s.member ⟨st.peer, p⟩)

/-- An open stream carries its peer's current counter. -/
def Tight (s : State U R P) : Prop :=
  ∀ st, s.stream = some st → st.epoch = s.epochOf st.peer

theorem syncedChange {D : Decision U R P} (c : CedarLike D) {cfg : Config R P}
    {s : State U R P} (u : U) (r : R) (b : Bool) (h : Synced D cfg s) :
    Synced D cfg (change cfg s u r b) := by
  intro st hst
  obtain ⟨hs, _⟩ := dropSome hst
  obtain ⟨hle, heq⟩ := h st hs
  by_cases hp : st.peer = u
  · have hb : bump s.epochOf u st.peer = s.epochOf st.peer + 1 := by
      rw [hp]; exact bumpSame s.epochOf u
    refine ⟨?_, ?_⟩
    · show st.epoch ≤ bump s.epochOf u st.peer
      rw [hb]; exact Nat.le_succ_of_le hle
    · intro he
      have he' : st.epoch = s.epochOf st.peer + 1 := he.trans hb
      rw [he'] at hle
      exact absurd hle (Nat.not_succ_le_self _)
  · have hb : bump s.epochOf u st.peer = s.epochOf st.peer := bumpOther s.epochOf hp
    refine ⟨?_, ?_⟩
    · show st.epoch ≤ bump s.epochOf u st.peer
      rw [hb]; exact hle
    · intro he p
      have he' : st.epoch = s.epochOf st.peer := he.trans hb
      rw [heq he' p]
      exact ownRow c (fun r' => (setRoleOther s.member r b r' hp).symm)

theorem syncedStep {D : Decision U R P} (c : CedarLike D) {cfg : Config R P}
    {s : State U R P} (h : Synced D cfg s) (e : Event U R P) :
    Synced D cfg (step D cfg s e) := by
  cases e with
  | assign u r => exact syncedChange c u r true h
  | revoke u r => exact syncedChange c u r false h
  | «open» u =>
    intro st hst
    cases hst
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | send p => exact h
  | close =>
    intro st hst
    cases hst

theorem tightStep {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    (ht : cfg.teardown = true) (h : Tight s) (e : Event U R P) :
    Tight (step D cfg s e) := by
  have key : ∀ u r b, Tight (change cfg s u r b) := by
    intro u r b st hst
    obtain ⟨hs, hn⟩ := dropSome hst
    have hp : st.peer ≠ u := fun hp => hn ⟨ht, hp⟩
    show st.epoch = bump s.epochOf u st.peer
    rw [bumpOther s.epochOf hp]
    exact h st hs
  cases e with
  | assign u r => exact key u r true
  | revoke u r => exact key u r false
  | «open» u =>
    intro st hst
    cases hst
    rfl
  | send p => exact h
  | close =>
    intro st hst
    cases hst

theorem emitMem {D : Decision U R P} {rules : List (Rule R P)} {check : Check}
    {s : State U R P} {p : P} {o : Option (Stream U P)} {e : Entry U P}
    (h : e ∈ emitOn D rules check s p o) :
    e ∈ s.log ∨ ∃ st, o = some st ∧ passes D rules check s st p = true ∧
      e = ⟨st.peer, p, !D rules s.member ⟨st.peer, p⟩⟩ := by
  cases o with
  | none => exact Or.inl h
  | some st =>
    have h0 : e ∈ cond (passes D rules check s st p)
        (⟨st.peer, p, !D rules s.member ⟨st.peer, p⟩⟩ :: s.log) s.log := h
    cases hp : passes D rules check s st p with
    | false => rw [hp] at h0; exact Or.inl h0
    | true =>
      rw [hp] at h0
      cases h0 with
      | head => exact Or.inr ⟨st, rfl, hp, rfl⟩
      | tail _ h' => exact Or.inl h'

/-- A configuration in which a role change reaches an open stream. -/
def Reaches (cfg : Config R P) : Prop :=
  match cfg.check with
  | .perMessage => True
  | .epoch => True
  | .refresh => True
  | .atOpen => cfg.teardown = true

/-- While the invariant holds, the refreshing check answers what the decision
    answers on the roles held now. -/
theorem refreshPasses {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Stream U P} (hs : Synced D cfg s) (hst : s.stream = some st) (p : P) :
    passes D cfg.rules .refresh s st p = D cfg.rules s.member ⟨st.peer, p⟩ := by
  show cond (decide (st.epoch = s.epochOf st.peer)) (st.grant p)
    (D cfg.rules s.member ⟨st.peer, p⟩) = _
  by_cases he : st.epoch = s.epochOf st.peer
  · rw [decide_eq_true he]
    exact (hs st hst).2 he p
  · rw [decide_eq_false he]
    rfl

theorem cleanStep {D : Decision U R P} {cfg : Config R P}
    {s : State U R P} (good : Reaches cfg) (hs : Synced D cfg s)
    (ht : cfg.teardown = true → Tight s) (hc : Clean s.log) (e : Event U R P) :
    Clean (step D cfg s e).log := by
  cases e with
  | assign u r => exact hc
  | revoke u r => exact hc
  | «open» u => exact hc
  | close => exact hc
  | send p =>
    intro en hen
    have hen' : en ∈ emitOn D cfg.rules cfg.check s p s.stream := hen
    cases emitMem hen' with
    | inl old => exact hc en old
    | inr new =>
      obtain ⟨st, hst, hp, rfl⟩ := new
      show (!D cfg.rules s.member ⟨st.peer, p⟩) = false
      have now : D cfg.rules s.member ⟨st.peer, p⟩ = true := by
        cases hk : cfg.check with
        | perMessage =>
          rw [hk] at hp
          exact hp
        | epoch =>
          rw [hk] at hp
          have hb := both hp
          have he : st.epoch = s.epochOf st.peer := of_decide_eq_true hb.1
          exact ((hs st hst).2 he p).symm.trans hb.2
        | refresh =>
          rw [hk] at hp
          exact (refreshPasses hs hst p).symm.trans hp
        | atOpen =>
          have gt : cfg.teardown = true := by
            unfold Reaches at good
            rw [hk] at good
            exact good
          rw [hk] at hp
          have he : st.epoch = s.epochOf st.peer := ht gt st hst
          exact ((hs st hst).2 he p).symm.trans hp
      rw [now]
      rfl

/-- **What holds.** If messages are decided again, or a per-user counter is
    compared on every message (whether a moved counter refuses the message or
    makes the check decide again), or a role change closes the user's stream,
    then no effect is ever one that the decision would have refused on the
    roles held at that instant. -/
theorem fresh {D : Decision U R P} (c : CedarLike D) {cfg : Config R P}
    (good : Reaches cfg) :
    ∀ (es : List (Event U R P)) (s : State U R P), Synced D cfg s →
      (cfg.teardown = true → Tight s) → Clean s.log →
      Clean (run D cfg s es).log
  | [], _, _, _, hc => hc
  | e :: es, s, hs, ht, hc =>
    fresh c good es (step D cfg s e) (syncedStep c hs e)
      (fun gt => tightStep gt (ht gt) e) (cleanStep good hs ht hc e)

theorem freshFromStart {D : Decision U R P} (c : CedarLike D)
    {cfg : Config R P} (good : Reaches cfg) (m : Members U R)
    (es : List (Event U R P)) : Clean (run D cfg (init m) es).log :=
  fresh c good es (init m) (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ h => by cases h)

/-- With a check on every message, the next message of a user whose roles no
    longer allow the permission produces no effect. -/
theorem nextRefused {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Stream U P} {p : P} (hk : cfg.check = .perMessage)
    (hst : s.stream = some st)
    (no : D cfg.rules s.member ⟨st.peer, p⟩ = false) :
    (step D cfg s (.send p)).log = s.log := by
  show emitOn D cfg.rules cfg.check s p s.stream = s.log
  rw [hst, hk]
  show cond (D cfg.rules s.member ⟨st.peer, p⟩) _ s.log = s.log
  rw [no]
  rfl

/-! ## What fails: the answer computed at open, with nothing else -/

def none0 : Members U R := fun _ _ => false

/-- One permit rule; the check happens at open; a role change does not close
    the stream. -/
def openOnly (r : R) (p : P) : Config R P := ⟨[⟨.permit, r, p⟩], .atOpen, false⟩

theorem heldAllows {D : Decision U R P} (c : CedarLike D) (m : Members U R)
    (u : U) (r : R) (p : P) (hm : m u r = true) :
    D [⟨.permit, r, p⟩] m ⟨u, p⟩ = true := by
  refine c.permits (x := ⟨.permit, r, p⟩) (List.Mem.head _) rfl (satOf hm rfl) ?_
  intro y hy hye
  cases hy with
  | head => cases hye
  | tail _ h' => cases h'

theorem lostDenies {D : Decision U R P} (c : CedarLike D) (m : Members U R)
    (u : U) (r : R) (p : P) (hm : m u r = false) :
    D [⟨.permit, r, p⟩] m ⟨u, p⟩ = false := by
  apply defaultDeny c
  intro x hx _
  cases hx with
  | head =>
    show (m u r && decide (p = p)) = false
    rw [hm]
    rfl
  | tail _ h' => cases h'

/-- The stream that the witness runs leave open: opened by `u` while holding
    the role. -/
def opened (D : Decision U R P) (u : U) (r : R) (p : P) : Stream U P :=
  ⟨u, fun q => D [⟨.permit, r, p⟩] (setRole (none0 : Members U R) u r true) ⟨u, q⟩,
    bump (fun _ => 0) u u⟩

/-- The state after: assign the role, open the stream, revoke the role. -/
def afterRevoke (D : Decision U R P) (u : U) (r : R) (p : P) : State U R P :=
  run D (openOnly r p) (init none0) [.assign u r, .open u, .revoke u r]

theorem sendStale {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Stream U P} {p : P} (hk : cfg.check = .atOpen)
    (hst : s.stream = some st) (hg : st.grant p = true)
    (no : D cfg.rules s.member ⟨st.peer, p⟩ = false) :
    (step D cfg s (.send p)).log = ⟨st.peer, p, true⟩ :: s.log := by
  show emitOn D cfg.rules cfg.check s p s.stream = _
  rw [hst, hk]
  show cond (st.grant p) (⟨st.peer, p, !D cfg.rules s.member ⟨st.peer, p⟩⟩ :: s.log)
    s.log = _
  rw [hg, no]
  rfl

theorem manySends {D : Decision U R P} {cfg : Config R P} {st : Stream U P}
    {p : P} (hk : cfg.check = .atOpen) (hg : st.grant p = true) :
    ∀ (n : Nat) (s : State U R P), s.stream = some st →
      D cfg.rules s.member ⟨st.peer, p⟩ = false →
      stales (run D cfg s (List.replicate n (.send p))).log = stales s.log + n
  | 0, _, _, _ => rfl
  | n + 1, s, hst, no => by
    show stales (run D cfg (step D cfg s (.send p))
      (List.replicate n (.send p))).log = stales s.log + (n + 1)
    rw [manySends hk hg n (step D cfg s (.send p)) hst no, sendStale hk hst hg no]
    show stales s.log + 1 + n = stales s.log + (n + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 n]

/-- **What fails.** With the answer computed at open and nothing else, a user
    whose role was revoked after opening still produces effects, and there is
    no bound on how many: for every `n` there is a run with `n` effects that
    the decision would have refused at the instant they happened. -/
theorem unbounded {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) (n : Nat) :
    stales (run D (openOnly r p) (init none0)
      (.assign u r :: .open u :: .revoke u r :: List.replicate n (.send p))).log
      = n := by
  have h1 : (setRole (none0 : Members U R) u r true) u r = true :=
    setRoleSame _ u r true
  have h2 : (setRole (setRole (none0 : Members U R) u r true) u r false) u r
      = false := setRoleSame _ u r false
  have hst : (afterRevoke D u r p).stream = some (opened D u r p) := by
    show drop false u (some (opened D u r p)) = some (opened D u r p)
    exact dropKeep u _
  have key := manySends (D := D) (cfg := openOnly r p)
    (st := opened D u r p) (p := p) rfl
    (heldAllows c _ u r p h1) n (afterRevoke D u r p)
    hst (lostDenies c _ u r p h2)
  have z : stales (afterRevoke D u r p).log = 0 := rfl
  rw [z, Nat.zero_add] at key
  exact key

/-! ## What a role change needs in order to reach an open stream -/

/-- Two runs that leave the same open stream: in one the peer still holds the
    role, in the other it was revoked. -/
theorem sameStream {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) :
    ∃ st : Stream U P,
      (run D (openOnly r p) (init none0) [.assign u r, .open u]).stream
        = some st ∧
      (run D (openOnly r p) (init none0)
        [.assign u r, .open u, .revoke u r]).stream = some st ∧
      D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0) [.assign u r, .open u]).member
        ⟨st.peer, p⟩ = true ∧
      D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0)
          [.assign u r, .open u, .revoke u r]).member ⟨st.peer, p⟩ = false :=
  ⟨opened D u r p, rfl,
    (show drop false u (some (opened D u r p)) = some (opened D u r p) from
      dropKeep u _),
    heldAllows c _ u r p (setRoleSame _ u r true),
    lostDenies c _ u r p (setRoleSame _ u r false)⟩

/-- **Exact agreement is out of reach for a guard that reads only what was
    fixed when the stream opened.** In some run it differs from the decision
    taken now: it either lets through an effect the decision refuses, or
    blocks one it allows. This is about agreeing exactly. A guard that always
    refuses is never unsafe; `safeGuardBlocks` says what such a guard pays. -/
theorem localGuardWrong {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) (g : Stream U P → P → Bool) :
    ∃ (es : List (Event U R P)) (st : Stream U P),
      (run D (openOnly r p) (init none0) es).stream = some st ∧
      g st p ≠ D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0) es).member ⟨st.peer, p⟩ := by
  obtain ⟨st, h1, h2, a1, a2⟩ := sameStream c u r p
  cases hg : g st p with
  | true =>
    refine ⟨[.assign u r, .open u, .revoke u r], st, h2, ?_⟩
    rw [hg, a2]
    intro h
    cases h
  | false =>
    refine ⟨[.assign u r, .open u], st, h1, ?_⟩
    rw [hg, a1]
    intro h
    cases h

/-- **Safe only by blocking.** A guard that reads only what was fixed when
    the stream opened, and that never lets through an effect the decision
    refuses now, refuses in some run a message the decision allows now. -/
theorem safeGuardBlocks {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) (g : Stream U P → P → Bool)
    (safe : ∀ (es : List (Event U R P)) (st : Stream U P),
      (run D (openOnly r p) (init none0) es).stream = some st →
      g st p = true →
      D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0) es).member ⟨st.peer, p⟩ = true) :
    ∃ (es : List (Event U R P)) (st : Stream U P),
      (run D (openOnly r p) (init none0) es).stream = some st ∧
      D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0) es).member ⟨st.peer, p⟩ = true ∧
      g st p = false := by
  obtain ⟨st, h1, h2, a1, a2⟩ := sameStream c u r p
  refine ⟨[.assign u r, .open u], st, h1, a1, ?_⟩
  cases hg : g st p with
  | false => rfl
  | true => cases (safe _ st h2 hg).symm.trans a2

/-! ## What each way of reaching the stream costs -/

theorem sendBlocked {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Stream U P} {p : P} (hst : s.stream = some st)
    (no : passes D cfg.rules cfg.check s st p = false) :
    (step D cfg s (.send p)).log = s.log := by
  show emitOn D cfg.rules cfg.check s p s.stream = s.log
  rw [hst]
  show cond (passes D cfg.rules cfg.check s st p) _ s.log = s.log
  rw [no]
  rfl

theorem sendNoStream {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {p : P} (hst : s.stream = none) : (step D cfg s (.send p)).log = s.log := by
  show emitOn D cfg.rules cfg.check s p s.stream = s.log
  rw [hst]
  rfl

/-- With a check on every message, a message the decision allows now always
    produces its effect, and the effect is not stale. Together with
    `nextRefused`: this check lets through exactly what the decision allows at
    that instant. -/
theorem nextAllowed {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Stream U P} {p : P} (hk : cfg.check = .perMessage)
    (hst : s.stream = some st)
    (yes : D cfg.rules s.member ⟨st.peer, p⟩ = true) :
    (step D cfg s (.send p)).log = ⟨st.peer, p, false⟩ :: s.log := by
  show emitOn D cfg.rules cfg.check s p s.stream = _
  rw [hst, hk]
  show cond (D cfg.rules s.member ⟨st.peer, p⟩)
    (⟨st.peer, p, !D cfg.rules s.member ⟨st.peer, p⟩⟩ :: s.log) s.log = _
  rw [yes]
  rfl

/-- One permit rule; the per-user counter is compared on every message. -/
def counted (r : R) (p : P) : Config R P := ⟨[⟨.permit, r, p⟩], .epoch, false⟩

/-- One permit rule; the answer is computed at open and a role change closes
    the user's stream. -/
def closing (r : R) (p : P) : Config R P := ⟨[⟨.permit, r, p⟩], .atOpen, true⟩

/-- **The counter blocks healthy work.** After a role change that takes
    nothing away (the same role assigned again), the decision still allows the
    request, yet the open stream produces no effect until it is reopened. -/
theorem counterOverBlocks {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) :
    D [⟨.permit, r, p⟩]
        (run D (counted r p) (init none0)
          [.assign u r, .open u, .assign u r]).member ⟨u, p⟩ = true ∧
      (run D (counted r p) (init none0)
          [.assign u r, .open u, .assign u r, .send p]).log = [] := by
  refine ⟨heldAllows c _ u r p (setRoleSame _ u r true), ?_⟩
  have hst : (run D (counted r p) (init none0)
      [.assign u r, .open u, .assign u r]).stream = some (opened D u r p) := by
    show drop false u (some (opened D u r p)) = some (opened D u r p)
    exact dropKeep u _
  have no : passes D (counted r p).rules (counted r p).check
      (run D (counted r p) (init none0) [.assign u r, .open u, .assign u r])
      (opened D u r p) p = false := by
    show (decide (bump (fun _ => 0) u u = bump (bump (fun _ => 0) u) u u)
      && (opened D u r p).grant p) = false
    rw [bumpSame (bump (fun _ => 0) u) u,
      decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self _))]
    rfl
  exact sendBlocked hst no

/-- **Closing the stream blocks healthy work too.** Same run: the decision
    still allows the request, and nothing is produced because the stream is
    gone. -/
theorem teardownOverBlocks {D : Decision U R P} (c : CedarLike D) (u : U)
    (r : R) (p : P) :
    D [⟨.permit, r, p⟩]
        (run D (closing r p) (init none0)
          [.assign u r, .open u, .assign u r]).member ⟨u, p⟩ = true ∧
      (run D (closing r p) (init none0)
          [.assign u r, .open u, .assign u r, .send p]).log = [] := by
  refine ⟨heldAllows c _ u r p (setRoleSame _ u r true), ?_⟩
  have hst : (run D (closing r p) (init none0)
      [.assign u r, .open u, .assign u r]).stream = none := by
    show (if true = true ∧ u = u then none else some (opened D u r p)) = none
    rw [if_pos ⟨rfl, rfl⟩]
  exact sendNoStream hst

/-! ## The counter says that something changed, not what -/

/-- One permit rule; the counter is compared on every message and, if it
    moved, the message is decided again. -/
def refreshing (r : R) (p : P) : Config R P := ⟨[⟨.permit, r, p⟩], .refresh, false⟩

/-- The stream left open by a peer that held two roles when it opened. -/
def openedTwo (D : Decision U R P) (u : U) (r r' : R) (p : P) : Stream U P :=
  ⟨u, fun q => D [⟨.permit, r, p⟩]
      (setRole (setRole (none0 : Members U R) u r true) u r' true) ⟨u, q⟩,
    bump (bump (fun _ => 0) u) u u⟩

/-- The state after: assign `r` and `r'`, open the stream, revoke `x`. -/
def twoRoles (D : Decision U R P) (u : U) (r r' x : R) (p : P) : State U R P :=
  run D (counted r p) (init none0)
    [.assign u r, .assign u r', .open u, .revoke u x]

/-- Two runs that leave the same open stream and the same counters. Only role
    `r` allows `p`. In one run the peer lost `r`, in the other it lost a role
    that no rule mentions. The decision now is opposite. -/
theorem sameCounter {D : Decision U R P} (c : CedarLike D) (u : U) {r r' : R}
    (h : r ≠ r') (p : P) :
    (twoRoles D u r r' r p).stream = some (openedTwo D u r r' p) ∧
    (twoRoles D u r r' r' p).stream = some (openedTwo D u r r' p) ∧
    (twoRoles D u r r' r p).epochOf = (twoRoles D u r r' r' p).epochOf ∧
    D [⟨.permit, r, p⟩] (twoRoles D u r r' r p).member ⟨u, p⟩ = false ∧
    D [⟨.permit, r, p⟩] (twoRoles D u r r' r' p).member ⟨u, p⟩ = true := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · show drop false u (some (openedTwo D u r r' p)) = some (openedTwo D u r r' p)
    exact dropKeep u _
  · show drop false u (some (openedTwo D u r r' p)) = some (openedTwo D u r r' p)
    exact dropKeep u _
  · exact lostDenies c _ u r p (setRoleSame _ u r false)
  · apply heldAllows c _ u r p
    show setRole (setRole (setRole (none0 : Members U R) u r true) u r' true)
      u r' false u r = true
    rw [setRoleOtherRole _ u false h, setRoleOtherRole _ u true h]
    exact setRoleSame _ u r true

/-- **The counter cannot give the exact answer either.** A guard may read what
    was fixed when the stream opened and, in addition, every user's current
    counter. If it never lets through an effect the decision refuses now, then
    in some run it refuses a message the decision allows now. -/
theorem safeCounterGuardBlocks {D : Decision U R P} (c : CedarLike D) (u : U)
    {r r' : R} (h : r ≠ r') (p : P) (g : Stream U P → (U → Nat) → P → Bool)
    (safe : ∀ (es : List (Event U R P)) (st : Stream U P),
      (run D (counted r p) (init none0) es).stream = some st →
      g st (run D (counted r p) (init none0) es).epochOf p = true →
      D [⟨.permit, r, p⟩]
        (run D (counted r p) (init none0) es).member ⟨st.peer, p⟩ = true) :
    ∃ (es : List (Event U R P)) (st : Stream U P),
      (run D (counted r p) (init none0) es).stream = some st ∧
      D [⟨.permit, r, p⟩]
        (run D (counted r p) (init none0) es).member ⟨st.peer, p⟩ = true ∧
      g st (run D (counted r p) (init none0) es).epochOf p = false := by
  obtain ⟨h1, h2, he, a1, a2⟩ := sameCounter c u h p
  refine ⟨[.assign u r, .assign u r', .open u, .revoke u r'],
    openedTwo D u r r' p, h2, a2, ?_⟩
  show g (openedTwo D u r r' p) (twoRoles D u r r' r' p).epochOf p = false
  cases hg : g (openedTwo D u r r' p) (twoRoles D u r r' r' p).epochOf p with
  | false => rfl
  | true =>
    have hg' : g (openedTwo D u r r' p) (twoRoles D u r r' r p).epochOf p
        = true := by
      rw [he]
      exact hg
    cases (safe [.assign u r, .assign u r', .open u, .revoke u r]
      (openedTwo D u r r' p) h1 hg').symm.trans a1

theorem syncedRun {D : Decision U R P} (c : CedarLike D) {cfg : Config R P} :
    ∀ (es : List (Event U R P)) (s : State U R P), Synced D cfg s →
      Synced D cfg (run D cfg s es)
  | [], _, h => h
  | e :: es, s, h => syncedRun c es (step D cfg s e) (syncedStep c h e)

/-- **A moved counter used as a reason to decide again is exact.** In every
    state a run can reach, with a stream open, the next message produces its
    effect exactly when the decision allows it on the roles held now, and the
    effect is not stale. -/
theorem refreshExact {D : Decision U R P} (c : CedarLike D) {cfg : Config R P}
    (hk : cfg.check = .refresh) (m : Members U R) (es : List (Event U R P))
    {st : Stream U P} (p : P)
    (hst : (run D cfg (init m) es).stream = some st) :
    (step D cfg (run D cfg (init m) es) (.send p)).log =
      cond (D cfg.rules (run D cfg (init m) es).member ⟨st.peer, p⟩)
        (⟨st.peer, p, false⟩ :: (run D cfg (init m) es).log)
        (run D cfg (init m) es).log := by
  have hs : Synced D cfg (run D cfg (init m) es) :=
    syncedRun c es (init m) (fun _ h => by cases h)
  show emitOn D cfg.rules cfg.check (run D cfg (init m) es) p
    (run D cfg (init m) es).stream = _
  rw [hst, hk]
  show cond (passes D cfg.rules .refresh (run D cfg (init m) es) st p)
    (⟨st.peer, p, !D cfg.rules (run D cfg (init m) es).member ⟨st.peer, p⟩⟩ ::
      (run D cfg (init m) es).log) (run D cfg (init m) es).log = _
  rw [refreshPasses hs hst p]
  cases D cfg.rules (run D cfg (init m) es).member ⟨st.peer, p⟩ <;> rfl

/-- The run in which the plain counter blocks healthy work
    (`counterOverBlocks`), with the refreshing check: the effect is produced. -/
theorem refreshKeepsWork {D : Decision U R P} (c : CedarLike D) (u : U) (r : R)
    (p : P) :
    (run D (refreshing r p) (init none0)
      [.assign u r, .open u, .assign u r, .send p]).log = [⟨u, p, false⟩] := by
  have hst : (run D (refreshing r p) (init none0)
      [.assign u r, .open u, .assign u r]).stream = some (opened D u r p) := by
    show drop false u (some (opened D u r p)) = some (opened D u r p)
    exact dropKeep u _
  have key := refreshExact c (cfg := refreshing r p) rfl none0
    [.assign u r, .open u, .assign u r] p hst
  have yes : D (refreshing r p).rules
      (run D (refreshing r p) (init none0)
        [.assign u r, .open u, .assign u r]).member ⟨(opened D u r p).peer, p⟩
      = true := heldAllows c _ u r p (setRoleSame _ u r true)
  rw [yes] at key
  exact key

end

#print axioms Twin.defaultDeny
#print axioms Twin.byRole
#print axioms Twin.notForbidden
#print axioms Twin.quarantine
#print axioms Twin.ownRow
#print axioms Twin.refCedarLike
#print axioms Twin.fresh
#print axioms Twin.freshFromStart
#print axioms Twin.nextRefused
#print axioms Twin.nextAllowed
#print axioms Twin.unbounded
#print axioms Twin.sameStream
#print axioms Twin.localGuardWrong
#print axioms Twin.safeGuardBlocks
#print axioms Twin.counterOverBlocks
#print axioms Twin.teardownOverBlocks
#print axioms Twin.sameCounter
#print axioms Twin.safeCounterGuardBlocks
#print axioms Twin.refreshExact
#print axioms Twin.refreshKeepsWork

end Twin
