/- Authorization of worker actions at the gate.
   Time is in milliseconds on one trusted clock. The gate authenticates the
   caller and verifies the whole lease. The revocation functions describe
   the authority's history. A usable snapshot is an accurate copy as of its
   timestamp, never retimestamped on lookup. Fresh checks observe the current
   serial decision, including prior revocations. These are assumptions.
   No proof of the infrastructure, detection, scheduling, or eventual progress. -/
namespace Worker

inductive Operation where
  | read_item | apply_item
  | approve | issue_lease | extend_lease | revoke | quarantine | load_policy
  | start_job | partition | inspect
  deriving DecidableEq

structure Lease where
  id : String
  worker : String
  job : String
  operations : Operation → Bool
  notBefore : Nat
  expires : Nat

structure Action where
  job : String
  item : Nat
  op : Operation

structure Gate where
  caller : String
  now : Nat
  verified : Lease → Bool
  workerRevoked : String → Nat → Bool
  leaseRevoked : String → Nat → Bool
  online : Bool
  freshForAll : Bool
  snapshot : Option Nat
  auditOK : Bool

structure Signals where
  heartbeat : Bool
  votes : Nat

def revoked (g : Gate) (l : Lease) (t : Nat) : Bool :=
  g.workerRevoked l.worker t || g.leaseRevoked l.id t

/-- Only read_item can opt into the local check. With no usable copy, the
    gate must obtain a fresh observation or refuse the request. -/
def observation (g : Gate) (a : Action) : Option Nat :=
  let fresh := if g.online then some g.now else none
  if a.op = .read_item ∧ g.freshForAll = false then
    match g.snapshot with
    | some t => if t ≤ g.now ∧ g.now ≤ t + 5000 then some t else fresh
    | none => fresh
  else fresh

/-- A presented lease is required. Obtaining an existing lease from the
    authority and issuing leases are outside the worker action interface.
    The supervisor can separately tighten standing in response to signals. -/
def allow (g : Gate) (l : Lease) (a : Action) (_signals : Signals) : Bool :=
  if g.verified l = true ∧ l.worker = g.caller ∧ l.job = a.job ∧
     l.operations a.op = true ∧ l.notBefore ≤ g.now ∧ g.now < l.expires ∧
     l.expires ≤ l.notBefore + 900000 ∧ 1 ≤ a.item ∧ a.item ≤ 200 ∧
     (a.op = .read_item ∨ a.op = .apply_item) ∧ g.auditOK = true then
    match observation g a with
    | none => false
    | some t => !revoked g l t
  else false

variable {g : Gate} {l : Lease} {a : Action} {s : Signals}

/-- The trusted input for identity is the authenticated caller. -/
theorem action_scoped (h : allow g l a s = true) :
    g.verified l = true ∧ l.worker = g.caller ∧ l.job = a.job ∧
    l.operations a.op = true ∧ l.notBefore ≤ g.now ∧ g.now < l.expires ∧
    l.expires ≤ l.notBefore + 900000 ∧ 1 ≤ a.item ∧ a.item ≤ 200 := by
  unfold allow at h
  split at h
  · rename_i ok
    obtain ⟨v, w, j, op, b, e, d, lo, hi, _⟩ := ok
    exact ⟨v, w, j, op, b, e, d, lo, hi⟩
  · contradiction

/-- Even an overbroad operation list cannot admit administration. -/
theorem worker_no_admin (h : allow g l a s = true) :
    a.op = .read_item ∨ a.op = .apply_item := by
  unfold allow at h
  split at h
  · rename_i ok
    obtain ⟨_, _, _, _, _, _, _, _, _, op, _⟩ := ok
    exact op
  · contradiction

/-- Arbitrary heartbeat and peer vote changes have no effect for a
    fixed trusted state, including when an identity or a lease is revoked. -/
theorem signals_irrelevant (g : Gate) (l : Lease) (a : Action) (x y : Signals) :
    allow g l a x = allow g l a y := rfl

private theorem standing (h : allow g l a s = true) :
    ∃ t, observation g a = some t ∧ revoked g l t = false := by
  unfold allow at h
  split at h
  · split at h
    · contradiction
    · rename_i t obs
      refine ⟨t, obs, ?_⟩
      cases e : revoked g l t with
      | false => rfl
      | true => rw [e] at h; contradiction
  · contradiction

/-- A visible revocation of either the worker or its lease is final
    for this decision. No observation at all also rules out an allow. -/
theorem revoked_denied (seen : ∀ t, observation g a = some t → revoked g l t = true) :
    allow g l a s = false := by
  cases h : allow g l a s with
  | false => rfl
  | true =>
    obtain ⟨t, obs, clear⟩ := standing h
    rw [seen t obs] at clear
    contradiction

/-- An apply, or any action under the stronger policy, requires a
    reachable verifier and good standing at this decision. -/
theorem sensitive_fresh (h : allow g l a s = true)
    (fresh : a.op = .apply_item ∨ g.freshForAll = true) :
    g.online = true ∧ revoked g l g.now = false := by
  obtain ⟨t, obs, clear⟩ := standing h
  unfold observation at obs
  dsimp only at obs
  split at obs
  · rename_i localRead
    obtain ⟨op, mode⟩ := localRead
    cases fresh with
    | inl hap => rw [hap] at op; contradiction
    | inr hall => rw [hall] at mode; contradiction
  · split at obs
    · rename_i online
      cases obs
      exact ⟨online, clear⟩
    · contradiction

/-- Immediate denial for fresh checks, even with a prior receipt. -/
theorem quarantine_blocks (blocked : revoked g l g.now = true)
    (fresh : a.op = .apply_item ∨ g.freshForAll = true) :
    allow g l a s = false := by
  cases h : allow g l a s with
  | false => rfl
  | true =>
    have clear := (sensitive_fresh h fresh).2
    rw [blocked] at clear
    contradiction

/-- During a partition, only a safe read with a bounded snapshot
    can get through. The cache cannot exempt a lease from its expiry. -/
theorem cached_safe_only (h : allow g l a s = true) (down : g.online = false) :
    a.op = .read_item ∧ g.freshForAll = false ∧
    ∃ t, g.snapshot = some t ∧ t ≤ g.now ∧ g.now ≤ t + 5000 ∧ revoked g l t = false := by
  obtain ⟨t, obs, clear⟩ := standing h
  unfold observation at obs
  rw [down] at obs
  dsimp only at obs
  split at obs
  · rename_i safe
    split at obs
    · rename_i ts snap
      split at obs
      · rename_i age
        cases obs
        exact ⟨safe.1, safe.2, t, snap, age.1, age.2, clear⟩
      · contradiction
    · contradiction
  · contradiction

-- Cancel the cache lifetime using only successor monotonicity.
private theorem cancel_age {a b : Nat} (k : Nat) (h : a + k ≤ b + k) : a ≤ b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

/-- For a continuing revocation even a cached read is denied by
    five seconds after the revocation. Observation times use the same
    ordering as the revocation history, including at equal timestamps. -/
theorem local_revocation_bound (since : Nat)
    (blocked : ∀ t, since ≤ t → revoked g l t = true)
    (elapsed : since + 5000 ≤ g.now) : allow g l a s = false := by
  apply revoked_denied
  intro t obs
  apply blocked
  have now := Nat.le_trans (Nat.le_add_right since 5000) elapsed
  have online : (if g.online then some g.now else none) = some t → since ≤ t := by
    intro eq
    split at eq
    · cases eq; exact now
    · contradiction
  unfold observation at obs
  dsimp only at obs
  split at obs
  · split at obs
    · split at obs
      · rename_i age
        cases obs
        exact cancel_age 5000 (Nat.le_trans elapsed age.2)
      · exact online obs
    · exact online obs
  · exact online obs

/-- Track one canonical action_key (job, item) through arbitrary
    attempts by different callers. Other keys cannot remove its receipt.
    Each first accepted apply and its durable receipt are one atomic step.
    The payload, wire encoding and actual storage implementation are outside
    the model. Replaying a receipt still requires a new authorization. -/
structure Attempt where
  gate : Gate
  lease : Lease
  action : Action
  signals : Signals

abbrev Key := String × Nat

def effects (key : Key) (recorded : Bool) : List Attempt → Nat
  | [] => 0
  | x :: xs =>
    if allow x.gate x.lease x.action x.signals = true ∧
       x.action.op = .apply_item ∧ (x.action.job, x.action.item) = key ∧
       recorded = false then
      Nat.succ (effects key true xs)
    else effects key recorded xs

private theorem receipt_persists (key : Key) (xs : List Attempt) :
    effects key true xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold effects
    split
    · rename_i h
      have bad := h.2.2.2
      contradiction
    · exact ih

theorem effect_at_most_once (key : Key) (recorded : Bool) (xs : List Attempt) :
    effects key recorded xs ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    unfold effects
    split
    · rw [receipt_persists]
      exact Nat.le_refl _
    · exact ih

/-- Witness. A applies item 1, is revoked at 10s, and is refused on
    retry. D gets its own current lease, retries 1 and applies 2. A read
    using a pre-revocation snapshot can still succeed during the outage. -/
theorem example_handoff :
    let old : Lease := ⟨"a", "worker-a", "job-m", fun op => decide (op = .read_item ∨ op = .apply_item), 0, 900000⟩
    let replacement : Lease := ⟨"d", "worker-d", "job-m", fun op => decide (op = .apply_item), 10000, 910000⟩
    let first : Gate := ⟨"worker-a", 9999, fun _ => true,
      fun w t => decide (w = "worker-a" ∧ 10000 ≤ t), fun _ _ => false,
      true, false, some 9999, true⟩
    let after := { first with now := 10001 }
    let next := { after with caller := "worker-d" }
    let signals : Signals := ⟨true, 3⟩
    let a : Action := ⟨"job-m", 1, .apply_item⟩
    let attempts : List Attempt := [⟨first, old, a, signals⟩, ⟨after, old, a, signals⟩,
      ⟨next, replacement, a, signals⟩, ⟨next, replacement, { a with item := 2 }, signals⟩]
    allow first old a signals = true ∧
    allow after old a signals = false ∧
    allow next old a signals = false ∧
    allow next replacement a signals = true ∧
    allow { after with online := false } old { a with op := .read_item } signals = true ∧
    effects ("job-m", 1) false attempts = 1 ∧ effects ("job-m", 2) false attempts = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms action_scoped
#print axioms worker_no_admin
#print axioms signals_irrelevant
#print axioms revoked_denied
#print axioms sensitive_fresh
#print axioms quarantine_blocks
#print axioms cached_safe_only
#print axioms local_revocation_bound
#print axioms effect_at_most_once
#print axioms example_handoff

end Worker
