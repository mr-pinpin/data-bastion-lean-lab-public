import Twin

/-
What the two exact checks of the twin cost, counted.

`Twin` shows two checks that let through exactly what the decision allows now:
deciding again on every message, and comparing a per-user counter and deciding
again only when it moved. `Twin` does not count how often the decision is
consulted, and its refreshing check does not keep the new answer.

This file adds a channel that keeps it. When a message finds that the counter
moved, the channel renews what it fixed at open (peer unchanged, answers and
counter taken now) and then handles the message with the plain counter check.
A consultation is one occasion on which the channel reads the roles held now:
an opening or a renewal. How many permissions are answered on that occasion is
not counted.

Everything is abstract. No product code, no real protocol, no time.
-/
set_option linter.unusedSectionVars false

namespace TwinCost
open Twin

variable {U R P : Type} [DecidableEq U] [DecidableEq R] [DecidableEq P]

/-- A state of the twin together with the number of consultations so far. -/
structure Run (U R P : Type) where
  state : State U R P
  asks : Nat

/-- Rules, the counter compared on every message, and whether a role change
    closes the stream. -/
def counterCfg (rules : List (Rule R P)) (t : Bool) : Config R P :=
  ⟨rules, .epoch, t⟩

/-- The same rules and closing option, deciding again on every message. -/
def messageCfg (rules : List (Rule R P)) (t : Bool) : Config R P :=
  ⟨rules, .perMessage, t⟩

/-- A message on the keeping channel. If the stream carries its peer's current
    counter, the stored answer is used. If the counter moved, the stream is
    renewed first, which is one consultation. -/
def sendS (D : Decision U R P) (cfg : Config R P) (x : Run U R P) (p : P) :
    Option (Twin.Stream U P) → Run U R P
  | none => ⟨step D cfg x.state (.send p), x.asks⟩
  | some st =>
    cond (decide (st.epoch = x.state.epochOf st.peer))
      ⟨step D cfg x.state (.send p), x.asks⟩
      ⟨step D cfg (step D cfg x.state (.open st.peer)) (.send p), x.asks + 1⟩

def stepS (D : Decision U R P) (cfg : Config R P) (x : Run U R P) :
    Event U R P → Run U R P
  | .assign u r => ⟨step D cfg x.state (.assign u r), x.asks⟩
  | .revoke u r => ⟨step D cfg x.state (.revoke u r), x.asks⟩
  | .open u => ⟨step D cfg x.state (.open u), x.asks + 1⟩
  | .send p => sendS D cfg x p x.state.stream
  | .close => ⟨step D cfg x.state .close, x.asks⟩

def runS (D : Decision U R P) (cfg : Config R P) (x : Run U R P)
    (es : List (Event U R P)) : Run U R P :=
  es.foldl (stepS D cfg) x

/-! ## The keeping channel records what the per-message check records -/

def peerOf : Option (Twin.Stream U P) → Option U
  | none => none
  | some st => some st.peer

/-- What a message adds to the record when it is decided on the roles held
    now, written without the stream: only the peer matters. -/
def emitFor (D : Decision U R P) (rules : List (Rule R P)) (member : Members U R)
    (log : List (Entry U P)) (p : P) : Option U → List (Entry U P)
  | none => log
  | some v =>
    cond (D rules member ⟨v, p⟩)
      (Entry.mk v p (!D rules member ⟨v, p⟩) :: log) log

theorem emitPeer (D : Decision U R P) (rules : List (Rule R P))
    (s : State U R P) (p : P) (o : Option (Twin.Stream U P)) :
    emitOn D rules .perMessage s p o
      = emitFor D rules s.member s.log p (peerOf o) := by
  cases o with
  | none => rfl
  | some st => rfl

theorem dropPeer (t : Bool) (u : U) {o o' : Option (Twin.Stream U P)}
    (h : peerOf o = peerOf o') :
    peerOf (drop t u o) = peerOf (drop t u o') := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y => cases h
  | some x =>
    cases o' with
    | none => cases h
    | some y =>
      have hp : x.peer = y.peer := Option.some.inj h
      show peerOf (if t = true ∧ x.peer = u then none else some x)
        = peerOf (if t = true ∧ y.peer = u then none else some y)
      by_cases hc : t = true ∧ x.peer = u
      · have hc' : t = true ∧ y.peer = u := ⟨hc.1, hp.symm.trans hc.2⟩
        rw [if_pos hc, if_pos hc']
      · have hc' : ¬ (t = true ∧ y.peer = u) :=
          fun k => hc ⟨k.1, hp.trans k.2⟩
        rw [if_neg hc, if_neg hc']
        exact h

theorem passesEpoch {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Twin.Stream U P} (hs : Synced D cfg s) (hst : s.stream = some st)
    (he : st.epoch = s.epochOf st.peer) (p : P) :
    passes D cfg.rules .epoch s st p = D cfg.rules s.member ⟨st.peer, p⟩ := by
  show (decide (st.epoch = s.epochOf st.peer) && st.grant p) = _
  rw [decide_eq_true he]
  exact (hs st hst).2 he p

theorem sendEpoch {D : Decision U R P} {cfg : Config R P} {s : State U R P}
    {st : Twin.Stream U P} (hs : Synced D cfg s) (hk : cfg.check = .epoch)
    (hst : s.stream = some st) (he : st.epoch = s.epochOf st.peer) (p : P) :
    (step D cfg s (.send p)).log
      = emitFor D cfg.rules s.member s.log p (some st.peer) := by
  show emitOn D cfg.rules cfg.check s p s.stream = _
  rw [hst, hk]
  exact congrArg
    (fun b => cond b
      (Entry.mk st.peer p (!D cfg.rules s.member ⟨st.peer, p⟩) :: s.log) s.log)
    (passesEpoch hs hst he p)

theorem sendSSame {D : Decision U R P} (c : CedarLike D)
    {rules : List (Rule R P)} {t : Bool} {x : Run U R P}
    (hs : Synced D (counterCfg rules t) x.state) (p : P)
    (o : Option (Twin.Stream U P)) (ho : x.state.stream = o) :
    (sendS D (counterCfg rules t) x p o).state.member = x.state.member ∧
    (sendS D (counterCfg rules t) x p o).state.epochOf = x.state.epochOf ∧
    peerOf (sendS D (counterCfg rules t) x p o).state.stream = peerOf o ∧
    Synced D (counterCfg rules t) (sendS D (counterCfg rules t) x p o).state ∧
    (sendS D (counterCfg rules t) x p o).state.log
      = emitFor D rules x.state.member x.state.log p (peerOf o) := by
  cases o with
  | none =>
    refine ⟨rfl, rfl, ?_, syncedStep c hs (.send p), sendNoStream ho⟩
    show peerOf x.state.stream = peerOf none
    rw [ho]
  | some st =>
    by_cases he : st.epoch = x.state.epochOf st.peer
    · have e : sendS D (counterCfg rules t) x p (some st)
          = ⟨step D (counterCfg rules t) x.state (.send p), x.asks⟩ := by
        show cond (decide (st.epoch = x.state.epochOf st.peer)) _ _ = _
        rw [decide_eq_true he]
        rfl
      rw [e]
      refine ⟨rfl, rfl, ?_, syncedStep c hs (.send p),
        sendEpoch hs rfl ho he p⟩
      show peerOf x.state.stream = peerOf (some st)
      rw [ho]
    · have e : sendS D (counterCfg rules t) x p (some st)
          = ⟨step D (counterCfg rules t)
              (step D (counterCfg rules t) x.state (.open st.peer)) (.send p),
            x.asks + 1⟩ := by
        show cond (decide (st.epoch = x.state.epochOf st.peer)) _ _ = _
        rw [decide_eq_false he]
        rfl
      rw [e]
      refine ⟨rfl, rfl, rfl,
        syncedStep c (syncedStep c hs (.open st.peer)) (.send p), ?_⟩
      exact sendEpoch
        (st := Twin.Stream.mk st.peer
          (fun q => D rules x.state.member ⟨st.peer, q⟩)
          (x.state.epochOf st.peer))
        (syncedStep c hs (.open st.peer)) rfl rfl rfl p

/-- The keeping channel `a` and the per-message channel `b` agree on
    everything except what the stream stores. -/
structure Same (D : Decision U R P) (rules : List (Rule R P)) (t : Bool)
    (a b : State U R P) : Prop where
  member : a.member = b.member
  epochOf : a.epochOf = b.epochOf
  log : a.log = b.log
  peer : peerOf a.stream = peerOf b.stream
  synced : Synced D (counterCfg rules t) a

theorem sameStep {D : Decision U R P} (c : CedarLike D)
    {rules : List (Rule R P)} {t : Bool} {x : Run U R P} {b : State U R P}
    (h : Same D rules t x.state b) (e : Event U R P) :
    Same D rules t (stepS D (counterCfg rules t) x e).state
      (step D (messageCfg rules t) b e) := by
  cases e with
  | assign u r =>
    refine ⟨?_, ?_, h.log, dropPeer t u h.peer,
      syncedStep c h.synced (.assign u r)⟩
    · show setRole x.state.member u r true = setRole b.member u r true
      rw [h.member]
    · show bump x.state.epochOf u = bump b.epochOf u
      rw [h.epochOf]
  | revoke u r =>
    refine ⟨?_, ?_, h.log, dropPeer t u h.peer,
      syncedStep c h.synced (.revoke u r)⟩
    · show setRole x.state.member u r false = setRole b.member u r false
      rw [h.member]
    · show bump x.state.epochOf u = bump b.epochOf u
      rw [h.epochOf]
  | «open» u =>
    exact ⟨h.member, h.epochOf, h.log, rfl, syncedStep c h.synced (.open u)⟩
  | close =>
    exact ⟨h.member, h.epochOf, h.log, rfl, syncedStep c h.synced .close⟩
  | send p =>
    obtain ⟨hm, he, hp, hsy, hl⟩ :=
      sendSSame c h.synced p x.state.stream rfl
    refine ⟨hm.trans h.member, he.trans h.epochOf, ?_, hp.trans h.peer, hsy⟩
    show (sendS D (counterCfg rules t) x p x.state.stream).state.log
      = emitOn D rules .perMessage b p b.stream
    rw [hl, emitPeer D rules b p b.stream, h.member, h.log, h.peer]

theorem sameRun {D : Decision U R P} (c : CedarLike D)
    {rules : List (Rule R P)} {t : Bool} :
    ∀ (es : List (Event U R P)) (x : Run U R P) (b : State U R P),
      Same D rules t x.state b →
      Same D rules t (runS D (counterCfg rules t) x es).state
        (run D (messageCfg rules t) b es)
  | [], _, _, h => h
  | e :: es, x, b, h =>
    sameRun c es (stepS D (counterCfg rules t) x e)
      (step D (messageCfg rules t) b e) (sameStep c h e)

/-- **Keeping the answer loses nothing.** On every run, the channel that keeps
    its answer and renews it only when the counter moved leaves exactly the
    record of effects that deciding again on every message leaves. -/
theorem storedExact {D : Decision U R P} (c : CedarLike D)
    (rules : List (Rule R P)) (t : Bool) (m : Members U R)
    (es : List (Event U R P)) :
    (runS D (counterCfg rules t) ⟨init m, 0⟩ es).state.log
      = (run D (messageCfg rules t) (init m) es).log :=
  (sameRun c es ⟨init m, 0⟩ (init m)
    ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩).log

/-- So the keeping channel never records an effect the decision would have
    refused on the roles held at that instant. -/
theorem storedFresh {D : Decision U R P} (c : CedarLike D)
    (rules : List (Rule R P)) (t : Bool) (m : Members U R)
    (es : List (Event U R P)) :
    Clean (runS D (counterCfg rules t) ⟨init m, 0⟩ es).state.log := by
  rw [storedExact c rules t m es]
  exact freshFromStart c (cfg := messageCfg rules t) True.intro m es

/-! ## What it consults -/

/-- Openings and role changes count one each; messages and closings nothing. -/
def weight : Event U R P → Nat
  | .assign _ _ => 1
  | .revoke _ _ => 1
  | .open _ => 1
  | .send _ => 0
  | .close => 0

def budget : List (Event U R P) → Nat
  | [] => 0
  | e :: es => weight e + budget es

/-- The open stream carries an old counter. -/
def Moved (s : State U R P) : Prop :=
  ∃ st, s.stream = some st ∧ st.epoch ≠ s.epochOf st.peer

/-- Consultations so far fit in `b`, with one to spare while a renewal is
    still owed. -/
def Paid (x : Run U R P) (b : Nat) : Prop :=
  x.asks ≤ b ∧ (Moved x.state → x.asks + 1 ≤ b)

theorem paidSend {D : Decision U R P} {cfg : Config R P} {x : Run U R P}
    {b : Nat} (h : Paid x b) (p : P) (o : Option (Twin.Stream U P))
    (ho : x.state.stream = o) : Paid (sendS D cfg x p o) b := by
  cases o with
  | none =>
    refine ⟨h.1, ?_⟩
    intro ⟨st, hst, _⟩
    have hst' : x.state.stream = some st := hst
    rw [ho] at hst'
    cases hst'
  | some st =>
    by_cases he : st.epoch = x.state.epochOf st.peer
    · have e : sendS D cfg x p (some st)
          = ⟨step D cfg x.state (.send p), x.asks⟩ := by
        show cond (decide (st.epoch = x.state.epochOf st.peer)) _ _ = _
        rw [decide_eq_true he]
        rfl
      rw [e]
      refine ⟨h.1, ?_⟩
      intro ⟨st', hst, hne⟩
      exact h.2 ⟨st', hst, hne⟩
    · have e : sendS D cfg x p (some st)
          = ⟨step D cfg (step D cfg x.state (.open st.peer)) (.send p),
            x.asks + 1⟩ := by
        show cond (decide (st.epoch = x.state.epochOf st.peer)) _ _ = _
        rw [decide_eq_false he]
        rfl
      rw [e]
      refine ⟨h.2 ⟨st, ho, he⟩, ?_⟩
      intro ⟨st', hst, hne⟩
      cases hst
      exact absurd rfl hne

theorem paidStep {D : Decision U R P} {cfg : Config R P} {x : Run U R P}
    {b : Nat} (h : Paid x b) (e : Event U R P) :
    Paid (stepS D cfg x e) (b + weight e) := by
  cases e with
  | assign u r =>
    exact ⟨Nat.le_succ_of_le h.1, fun _ => Nat.succ_le_succ h.1⟩
  | revoke u r =>
    exact ⟨Nat.le_succ_of_le h.1, fun _ => Nat.succ_le_succ h.1⟩
  | «open» u =>
    refine ⟨Nat.succ_le_succ h.1, ?_⟩
    intro ⟨st, hst, hne⟩
    cases hst
    exact absurd rfl hne
  | close =>
    refine ⟨h.1, ?_⟩
    intro ⟨st, hst, _⟩
    cases hst
  | send p => exact paidSend h p x.state.stream rfl

theorem paidRun {D : Decision U R P} {cfg : Config R P} :
    ∀ (es : List (Event U R P)) (x : Run U R P) (b : Nat), Paid x b →
      (runS D cfg x es).asks ≤ b + budget es
  | [], _, _, h => h.1
  | e :: es, x, b, h => by
    have key : (runS D cfg (stepS D cfg x e) es).asks
        ≤ b + weight e + budget es :=
      paidRun es (stepS D cfg x e) (b + weight e) (paidStep h e)
    rw [Nat.add_assoc] at key
    exact key

/-- **What keeping the answer consults.** On every run, at most one
    consultation per opening and per role change, whatever the number of
    messages. Needs no hypothesis on the decision. -/
theorem storedCost {D : Decision U R P} (cfg : Config R P) (m : Members U R)
    (es : List (Event U R P)) :
    (runS D cfg ⟨init m, 0⟩ es).asks ≤ budget es := by
  have key := paidRun (D := D) (cfg := cfg) es ⟨init m, 0⟩ 0
    ⟨Nat.le_refl 0, fun ⟨_, hst, _⟩ => by cases hst⟩
  rw [Nat.zero_add] at key
  exact key

/-! ## What deciding on every message consults -/

def openCount : Option (Twin.Stream U P) → Nat
  | none => 0
  | some _ => 1

/-- The per-message check consults once for every message that finds a stream
    open. Its openings are not counted. -/
def askM (s : State U R P) : Event U R P → Nat
  | .send _ => openCount s.stream
  | .assign _ _ => 0
  | .revoke _ _ => 0
  | .open _ => 0
  | .close => 0

def asksM (D : Decision U R P) (cfg : Config R P) :
    State U R P → List (Event U R P) → Nat
  | _, [] => 0
  | s, e :: es => askM s e + asksM D cfg (step D cfg s e) es

/-- **What deciding on every message consults.** With a stream open, `n`
    messages are `n` consultations. -/
theorem messageCost {D : Decision U R P} {cfg : Config R P} {st : Twin.Stream U P}
    (p : P) :
    ∀ (n : Nat) (s : State U R P), s.stream = some st →
      asksM D cfg s (List.replicate n (.send p)) = n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show askM s (.send p)
      + asksM D cfg (step D cfg s (.send p)) (List.replicate n (.send p))
      = n + 1
    rw [messageCost p n (step D cfg s (.send p)) h]
    show openCount s.stream + n = n + 1
    rw [h]
    exact Nat.add_comm 1 n

end TwinCost

#print axioms TwinCost.storedExact
#print axioms TwinCost.storedFresh
#print axioms TwinCost.storedCost
#print axioms TwinCost.messageCost
