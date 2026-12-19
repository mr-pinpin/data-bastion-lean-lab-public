import TwinCost

open Twin
namespace Review
abbrev S := State Nat Nat Nat
abbrev D := Decision Nat Nat Nat
def cfg : Config Nat Nat := { openOnly 1 7 with check := .epoch }
def pre : S := run ref cfg (init none0) [.assign 0 1, .assign 0 2, .open 0]
def lost : S := step ref cfg pre (.revoke 0 1)
def kept : S := step ref cfg pre (.revoke 0 2)
def grant (s : S) := ref cfg.rules s.member ⟨0,7⟩
def gate (s : S) := passes ref cfg.rules .epoch s (pre.stream.getD ⟨0, fun _ => false, 0⟩) 7

theorem indistinguishable :
    lost.stream = kept.stream ∧ lost.epochOf 0 = kept.epochOf 0 ∧
    grant lost = false ∧ grant kept = true ∧
    gate lost = false ∧ gate kept = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem noExactCounter (g : Option (Twin.Stream Nat Nat) → Nat → Nat → Bool) :
    ¬ (g lost.stream (lost.epochOf 0) 7 = grant lost ∧
       g kept.stream (kept.epochOf 0) 7 = grant kept) := by
  intro h
  exact Bool.noConfusion (show false = true from h.1.symm.trans h.2)

def other : D := fun _ m _ => m 1 1
def trace := [Event.assign 1 1, .open 0, .revoke 1 1, .send 7]
theorem crossUser :
    stales (run other cfg (init none0) trace).log = 1 ∧
    stales (run other {cfg with check := .atOpen, teardown := true}
      (init none0) trace).log = 1 ∧
    stales (run other {cfg with check := .perMessage} (init none0) trace).log = 0 :=
  ⟨rfl, rfl, rfl⟩

def deny : D := fun _ _ _ => false
theorem constantDeny :
    stales (run deny (openOnly 1 7) (init none0)
      [.assign 0 1, .open 0, .revoke 0 1, .send 7]).log = 0 := rfl

def closeCfg : Config Nat Nat := {openOnly 1 7 with teardown := true}
def first : S := run ref closeCfg (init none0) [.assign 0 1, .open 0]
def last : S := run ref closeCfg first [.open 0, .revoke 0 1]
theorem forgotten :
    last.stream = none ∧ grant last = false ∧
    stales (emitOn ref closeCfg.rules .atOpen last 7 first.stream) = 1 ∧
    stales (emitOn ref closeCfg.rules .epoch last 7 first.stream) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms indistinguishable
#print axioms noExactCounter
#print axioms crossUser
#print axioms constantDeny
#print axioms forgotten
end Review

namespace Duration
open Twin
variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]
    {D : Decision U R P} {cfg : Config R P} {s : State U R P}

def Blocked (cfg : Config R P) (s : State U R P) : Prop :=
  ∀ st, s.stream = some st → cfg.check = .epoch ∧ st.epoch < s.epochOf st.peer

theorem stays (b : Blocked cfg s) (u : U) (r : R) (v : Bool) :
    Blocked cfg (change cfg s u r v) := by
  intro st h
  obtain ⟨kind, lt⟩ := b st (dropSome h).1
  refine ⟨kind, ?_⟩
  show st.epoch < bump s.epochOf u st.peer
  by_cases same : st.peer = u
  · rw [same, bumpSame]
    rw [same] at lt
    exact Nat.lt_succ_of_lt lt
  · rw [bumpOther _ same]
    exact lt

theorem untilOpen (es : List (Event U R P)) (b : Blocked cfg s)
    (no : ∀ e ∈ es, ∀ u, e ≠ .open u) : (run D cfg s es).log = s.log := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (run D cfg (step D cfg s e) es).log = s.log
    have tail := fun a (h : a ∈ es) => no a (.tail _ h)
    cases e with
    | assign u r => exact ih (stays b u r true) tail
    | revoke u r => exact ih (stays b u r false) tail
    | «open» u => exact (no _ (.head _) u rfl).elim
    | close => exact ih (s := step D cfg s .close) (fun _ h => by cases h) tail
    | send p =>
      refine (ih (s := step D cfg s (.send p)) b tail).trans ?_
      cases hx : s.stream with
      | none => exact sendNoStream hx
      | some st =>
        obtain ⟨kind, lt⟩ := b st hx
        apply sendBlocked hx
        rw [kind]
        show (decide (st.epoch = s.epochOf st.peer) && st.grant p) = false
        rw [decide_eq_false (Nat.ne_of_lt lt)]
        rfl

theorem afterRepeat (u : U) (r : R) (p : P) :
    Blocked (counted r p) (run D (counted r p) (init none0)
      [.assign u r, .open u, .assign u r]) ∧
    Blocked (closing r p) (run D (closing r p) (init none0)
      [.assign u r, .open u, .assign u r]) := by
  constructor
  · intro st h
    change drop false u (some (opened D u r p)) = some st at h
    rw [dropKeep] at h
    cases h
    refine ⟨rfl, ?_⟩
    show bump (fun _ => 0) u u < bump (bump (fun _ => 0) u) u u
    rw [bumpSame (bump (fun _ => 0) u) u]
    exact Nat.lt_succ_self _
  · intro st h
    change (if true = true ∧ u = u then none else some (opened D u r p)) = some st at h
    rw [if_pos ⟨rfl, rfl⟩] at h
    cases h

theorem oldDenial :
    let cfg := Twin.openOnly 1 7
    let x : Twin.State Nat Nat Nat :=
      run Twin.ref cfg (init none0) [.assign 0 2, .open 0, .assign 0 1]
    Twin.ref cfg.rules x.member ⟨0,7⟩ = true ∧
    (step Twin.ref cfg x (.send 7)).log = [] := ⟨rfl, rfl⟩

#print axioms oldDenial
#print axioms untilOpen
#print axioms afterRepeat
end Duration

namespace CostExamples
open Twin TwinCost

variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]
  {D : Decision U R P}

omit [DecidableEq P] in
theorem lastStep (D : Decision U R P) (cfg : Config R P) (e : Event U R P)
    (es : List (Event U R P)) (s : State U R P) :
    run D cfg s (es ++ [e]) = step D cfg (run D cfg s es) e := by
  induction es generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (step D cfg s a)

theorem onlyReject (c : CedarLike D) (r : R) (p : P)
    (g : Twin.Stream U P → P → Bool)
    (safe : ∀ (es : List (Event U R P)) (st : Twin.Stream U P),
      (run D (openOnly r p) (init none0) es).stream = some st →
      g st p = true →
      D [⟨.permit, r, p⟩]
        (run D (openOnly r p) (init none0) es).member ⟨st.peer, p⟩ = true)
    (es : List (Event U R P)) (st : Twin.Stream U P)
    (h : (run D (openOnly r p) (init none0) es).stream = some st) :
    g st p = false := by
  cases hg : g st p with
  | false => rfl
  | true =>
    let s := run D (openOnly r p) (init none0) es
    have more : run D (openOnly r p) (init none0) (es ++ [.revoke st.peer r]) =
        step D (openOnly r p) s (.revoke st.peer r) := by
      exact lastStep D (openOnly r p) (.revoke st.peer r) es (init none0)
    have hs : (run D (openOnly r p) (init none0)
        (es ++ [.revoke st.peer r])).stream = some st := by
      rw [more]
      change drop false st.peer s.stream = some st
      rw [dropKeep]
      exact h
    have yes := safe _ st hs hg
    rw [more] at yes
    have no := lostDenies c (setRole s.member st.peer r false) st.peer r p
      (setRoleSame _ _ _ false)
    cases no.symm.trans yes

def guarded (st : Twin.Stream U P) (e : U → Nat) (p : P) :=
  decide (st.epoch = e st.peer) && st.grant p

theorem safeEpoch (c : CedarLike D) (r : R) (p : P)
    (es : List (Event U R P)) (st : Twin.Stream U P)
    (h : (run D (counted r p) (init none0) es).stream = some st)
    (yes : guarded st (run D (counted r p) (init none0) es).epochOf p = true) :
    D [⟨.permit, r, p⟩]
      (run D (counted r p) (init none0) es).member ⟨st.peer, p⟩ = true := by
  have sync := syncedRun c (cfg := counted r p) es (init none0) (fun _ he => by cases he)
  obtain ⟨eq, grant⟩ := both yes
  exact ((sync st h).2 (of_decide_eq_true eq) p).symm.trans grant

omit [DecidableEq P] in
theorem mixedMessages (D : Decision U R P) (cfg : Config R P)
    (st : Twin.Stream U P) (ps : List P) (s : State U R P) (h : s.stream = some st) :
    asksM D cfg s (ps.map Event.send) = ps.length := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change openCount s.stream + asksM D cfg (step D cfg s (.send p))
      (ps.map Event.send) = ps.length + 1
    rw [ih (step D cfg s (.send p)) h, h]
    exact Nat.add_comm 1 _

abbrev E := Event Nat Nat Nat
def rules : List (Rule Nat Nat) := [⟨.permit, 1, 7⟩, ⟨.permit, 1, 8⟩]
def stored (es : List E) := runS Twin.ref (counterCfg rules false) ⟨init none0, 0⟩ es
def each (es : List E) := asksM Twin.ref (messageCfg rules false) (init none0) es
def msgs : List E := [.open 0, .assign 0 1, .send 7]
def saved (s : State Nat Nat Nat) := s.stream.map (fun st => (st.epoch, st.grant 8))

theorem succeeds :
    let s : State Nat Nat Nat :=
      run Twin.ref (counted 1 7) (init none0) [.assign 0 1, .open 0]
    ∃ st, s.stream = some st ∧ guarded st s.epochOf 7 = true :=
  ⟨opened Twin.ref 0 1 7, rfl, rfl⟩

theorem reversal :
    (stored msgs).asks = 2 ∧ each msgs = 1 ∧
    (stored [.open 0, .send 7, .send 8]).asks = 1 ∧ each [.open 0, .send 7, .send 8] = 2 ∧
    (stored [.open 0, .close]).asks = 1 ∧ each [.open 0, .close] = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hidden :
    let a := (stored msgs).state
    let b := run Twin.ref (messageCfg rules false) (init none0) msgs
    a.log = b.log ∧ a.log = [⟨0, 7, false⟩] ∧
      saved a = some (1, true) ∧ saved b = some (0, false) :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms lastStep
#print axioms onlyReject
#print axioms safeEpoch
#print axioms mixedMessages
#print axioms succeeds
#print axioms reversal
#print axioms hidden
end CostExamples
