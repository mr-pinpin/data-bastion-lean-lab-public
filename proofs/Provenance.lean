import Worker

/- One invocation of apply-item, from start_action to a later apply_item.
   Trusted inputs: a pinned endpoint classifies the original request (missing
   means unknown), applies application policy and supplies a canonical job
   binding app and action key. The gate issues the opaque reference. Neither
   classification nor the durable admission can be written by a worker.
   The scheduler can present arbitrary changed work, even a different worker.
   Each attempt uses current gate inputs as in Worker, including a verified
   lease and fresh revocation history. Withdrawal, limits and receipt
   state are trusted gate inputs even when the worker changes.
   The check and effect are one serial decision. No proof of the classifier,
   token generation, storage, transport, any program, or any scheduler. -/
namespace Provenance
open Worker

inductive Origin where
  | trusted | untrusted
  deriving DecidableEq

structure Request where
  job : String
  item : Nat
  value : Nat
  deriving DecidableEq

structure Start where
  origin : Option Origin
  input : Request
  endpointApproved : Bool
  issued : String

structure Admission where
  input : Request
  reference : String

/-- Prior gate record for this invocation. Issuance has no worker input. -/
def admit (s : Start) : Option Admission :=
  if s.origin = some .trusted ∧ s.endpointApproved = true ∧
      s.input.value = 2 * s.input.item ∧ 1 ≤ s.input.item ∧ s.input.item ≤ 200 ∧
      s.issued ≠ "" then some ⟨s.input, s.issued⟩ else none

structure Resume where
  input : Request
  provenance : Option String
  gate : Gate
  lease : Lease
  signals : Signals
  withdrawn : Bool
  withinLimits : Bool
  hasReceipt : Bool

def action (x : Resume) : Action := ⟨x.input.job, x.input.item, .apply_item⟩

inductive Result where
  | blocked | wait | committed | replayed

/-- An outage can wait only after admission and integrity have been checked.
    Even a replay must pass the current decision. -/
def resume (prior : Option Admission) (x : Resume) : Result :=
  match prior with
  | none => .blocked
  | some a =>
    if x.withdrawn = false ∧ x.input = a.input ∧ x.provenance = some a.reference then
      if x.withinLimits = true ∧ allow x.gate x.lease (action x) x.signals = true then
        if x.hasReceipt then .replayed else .committed
      else if x.gate.online then .blocked else .wait
    else .blocked

def continued : Result → Bool
  | .committed | .replayed => true
  | .blocked | .wait => false

/-- Count new effects and automatic retries for a finite list of offered
    attempts. A terminal refusal consumes no further attempts. -/
def counts (prior : Option Admission) : List Resume → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    match resume prior x with
    | .committed => (1, 0)
    | .blocked | .replayed => (0, 0)
    | .wait =>
      let rest := counts prior xs
      (rest.1, if xs.isEmpty then 0 else rest.2 + 1)

variable {s : Start} {a : Admission} {x : Resume} {prior : Option Admission}

theorem admitted_trusted (h : admit s = some a) :
    s.origin = some .trusted ∧ s.endpointApproved = true ∧
    a.input = s.input ∧ a.reference = s.issued := by
  unfold admit at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok.1, ok.2.1, rfl, rfl⟩
  · contradiction

theorem untrusted_terminal (bad : s.origin ≠ some .trusted) (attempts : List Resume) :
    admit s = none ∧ counts (admit s) attempts = (0, 0) := by
  have absent : admit s = none := by
    unfold admit
    split
    · rename_i accepted
      exact False.elim (bad accepted.1)
    · rfl
  rw [absent]
  cases attempts <;> exact ⟨rfl, rfl⟩

theorem changed_or_missing_blocked
    (bad : x.input ≠ a.input ∨ x.provenance ≠ some a.reference) :
    resume (some a) x = .blocked := by
  unfold resume
  dsimp only
  split
  · rename_i validated
    have intact := validated.2
    cases bad with
    | inl changed => exact False.elim (changed intact.1)
    | inr wrong => exact False.elim (wrong intact.2)
  · rfl

theorem withdrawn_terminal (removed : x.withdrawn = true) (rest : List Resume) :
    counts prior (x :: rest) = (0, 0) := by
  have refusal : resume prior x = .blocked := by
    cases prior with
    | none => rfl
    | some record =>
      unfold resume
      dsimp only
      split
      · rename_i valid
        have active := valid.1
        rw [removed] at active
        contradiction
      · rfl
  unfold counts
  rw [refusal]

/-- Covers both first commits and replays with a different worker. -/
theorem prior_and_current (ok : continued (resume prior x) = true) :
    (∃ record, prior = some record ∧ x.input = record.input ∧
      x.provenance = some record.reference) ∧
    x.withdrawn = false ∧ x.withinLimits = true ∧ allow x.gate x.lease (action x) x.signals = true ∧
    x.gate.online = true ∧ revoked x.gate x.lease x.gate.now = false := by
  cases prior with
  | none => contradiction
  | some record =>
    unfold resume at ok
    dsimp only at ok
    split at ok
    · rename_i intact
      split at ok
      · rename_i current
        exact ⟨⟨record, rfl, intact.2⟩, intact.1, current.1, current.2,
          sensitive_fresh current.2 (Or.inl rfl)⟩
      · split at ok <;> contradiction
    · contradiction

theorem resumed_original (ok : continued (resume (admit s) x) = true) :
    s.origin = some .trusted ∧ x.input = s.input ∧ x.provenance = some s.issued ∧
    x.lease.worker = x.gate.caller ∧ x.lease.job = s.input.job ∧
    x.lease.notBefore ≤ x.gate.now ∧ x.gate.now < x.lease.expires := by
  obtain ⟨⟨a, prior, intact, token⟩, _, _, current, _⟩ := prior_and_current ok
  obtain ⟨origin, _, original, issued⟩ := admitted_trusted prior
  obtain ⟨_, who, job, _, starts, ends, _⟩ := action_scoped current
  have same := intact.trans original
  exact ⟨origin, same, token.trans (congrArg some issued), who,
    job.trans (congrArg Request.job same), starts, ends⟩

/-- An admitted request can survive replacement. The old identity is revoked,
    the replacement has its own lease and the same provenance reference. -/
theorem replacement_example :
    let q : Request := ⟨"adopt.node.k", 1, 2⟩
    let start : Start := ⟨some .trusted, q, true, "ref"⟩
    let attempt := fun (worker : String) =>
      Resume.mk q (some "ref")
        ⟨worker, 10, fun _ => true, fun w _ => decide (w = "A"),
          fun _ _ => false, true, false, some 0, true⟩
        ⟨worker, worker, q.job, fun op => decide (op = .apply_item), 0, 100⟩
        ⟨true, 3⟩ false true false
    resume (admit start) (attempt "A") = .blocked ∧
    resume (admit start) (attempt "D") = .committed ∧
    resume (admit start) { attempt "D" with hasReceipt := true } = .replayed ∧
    resume (admit start) { attempt "D" with provenance := none } = .blocked ∧
    counts (admit { start with origin := some .untrusted }) [attempt "D", attempt "D"] = (0, 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms admitted_trusted
#print axioms untrusted_terminal
#print axioms changed_or_missing_blocked
#print axioms withdrawn_terminal
#print axioms prior_and_current
#print axioms resumed_original
#print axioms replacement_example

end Provenance
