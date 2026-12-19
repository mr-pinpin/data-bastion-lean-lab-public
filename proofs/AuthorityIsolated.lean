import Oracle
import Provenance

/- Each attempt samples the trusted gate at its own serial decision.
   The authority response is live and authenticated or absent. An outage
   starts at the first absent check. Reports cannot change the gate clock,
   online flag, exclusion, original admission, receipt or withdrawal.
   The store honors the gate. A receipt does not create a second effect.

   Scope: returning an existing lease to a worker, authorizing a write,
   and continuing a durable request. Issuance inside the authority, safe
   reads, pending writes already authorized, detection and eventual progress
   are outside this model. Physical separation and conformance of any program require
   independent evidence. No conclusion survives loss of gate enforcement. -/
namespace AuthorityIsolated
open Oracle Provenance

structure Attempt where
  work : Resume
  excluded : Bool
  reports : Reports

def request (a : Attempt) : Oracle.Request :=
  ⟨a.work.gate, a.work.lease, a.work.input.job, a.work.input.item,
    a.excluded, a.work.signals⟩

/-- The reply is for this worker and job. Absence cannot fall back to a
    previously returned lease. The worker never mints a lease here. -/
def lookup (a : Attempt) (answer : Option Worker.Lease) : Option Worker.Lease :=
  if a.work.gate.online then answer else none

def Returned (v : Variant) (a : Attempt) (answer : Option Worker.Lease) : Prop :=
  a.excluded = false ∧ Required v a.work.gate.now a.reports ∧
  lookup a answer = some a.work.lease

/-- Combine observer checks and the original admission path at one instant.
    Both a new commit and replay of a receipt count as continuation. -/
def Continues (v : Variant) (s : Start) (a : Attempt) : Prop :=
  a.excluded = false ∧ Required v a.work.gate.now a.reports ∧
  continued (resume (admit s) a.work) = true

variable {v : Variant} {s : Start} {a : Attempt}

theorem authorized (ok : Continues v s a) :
    Permitted v (request a) a.reports := by
  obtain ⟨clear, reports, result⟩ := ok
  have allowed := (prior_and_current result).2.2.2.1
  refine ⟨?_, reports⟩
  unfold baseline request
  dsimp only
  rw [clear]
  exact allowed

/-- Even a cached lease, favorable signals, and a supplied positive answer
    cannot give a new authorization while the authority is unreachable. -/
theorem isolated (down : a.work.gate.online = false) :
    (∀ answer, ¬ Returned v a answer) ∧
    ¬ Permitted v (request a) a.reports ∧ ¬ Continues v s a := by
  have blocked : ¬ Permitted v (request a) a.reports := authority_outage down
  refine ⟨?_, blocked, fun h => blocked (authorized h)⟩
  intro answer h
  have reply := h.2.2
  unfold lookup at reply
  rw [down] at reply
  contradiction

theorem recovery (ok : Continues v s a) :
    a.work.gate.online = true ∧ a.work.withdrawn = false ∧
    a.work.withinLimits = true ∧
    (∃ record, admit s = some record ∧ a.work.input = record.input ∧
      a.work.provenance = some record.reference) ∧
    Worker.revoked a.work.gate a.work.lease a.work.gate.now = false ∧
    a.work.lease.notBefore ≤ a.work.gate.now ∧ a.work.gate.now < a.work.lease.expires ∧
    Required v a.work.gate.now a.reports := by
  obtain ⟨prior, active, limits, _, live, standing⟩ := prior_and_current ok.2.2
  obtain ⟨_, _, _, _, _, started, valid⟩ := resumed_original ok.2.2
  exact ⟨live, active, limits, prior, standing, started, valid, ok.2.1⟩

/-- Restoration alone cannot revive a withdrawn admission, even if all
    reports clear the replacement worker and a receipt exists. -/
theorem withdrawn (removed : a.work.withdrawn = true) : ¬ Continues v s a :=
  fun h => Bool.false_ne_true ((recovery h).2.1.symm.trans removed)

/-- Any finite list of fresh attempts during isolation, including attempts
    from replacement workers. No fairness or scheduling assumption. -/
theorem isolated_interval (xs : List Attempt)
    (down : ∀ x ∈ xs, x.work.gate.online = false) :
    ¬ ∃ x ∈ xs, Continues v s x := by
  rintro ⟨x, member, ok⟩
  exact (isolated (v := v) (s := s) (down x member)).2.2 ok

#print axioms authorized
#print axioms isolated
#print axioms recovery
#print axioms withdrawn
#print axioms isolated_interval
end AuthorityIsolated
