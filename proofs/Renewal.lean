import Oracle

/- A loss outside the gate is unannounced. No veto, exclusion or
   revocation is implied by elapsed time. Keep lease renewal separate
   from the arrival of a new favorable report. Reuse the exact sensitive
   decision from Oracle, including live standing on every attempt. -/
namespace Renewal
open Oracle Worker

variable {x : Request} {v : Variant} {r : Reports} {last : Nat}

/-- Fetching the same expiration time again cannot extend permission. -/
theorem fixed_expiry (past : x.lease.expires ≤ x.gate.now) :
    ¬ Permitted v x r :=
  fun allowed => Nat.not_lt_of_ge past (fresh_authority allowed).2.2.2.2.2.2

def NoNewClear (last : Nat) : Report → Prop
  | .good issued => issued ≤ last
  | _ => True

theorem stale {p : Report} {now : Nat} (old : NoNewClear last p)
    (elapsed : last + 2000 ≤ now) : ¬ Fresh now p := by
  cases p with
  | silent | suspect => exact id
  | good t =>
    have cutoff : t + 2000 ≤ now := Nat.le_trans (Nat.add_le_add_right old 2000) elapsed
    exact fun fresh => Nat.not_lt_of_ge cutoff fresh.2

/-- Bounds on the decision clock, independent of which lease is presented.
    There is no bound here on delivery time or when the next probe is sent. -/
theorem single_cutoff (old : NoNewClear last r.oracle)
    (elapsed : last + 2000 ≤ x.gate.now) : ¬ Permitted .B x r :=
  oracle_missing_or_stale (stale old elapsed)

theorem pair_cutoff (old :
    (NoNewClear last r.first ∧ NoNewClear last r.second) ∨
    (NoNewClear last r.first ∧ NoNewClear last r.third) ∨
    (NoNewClear last r.second ∧ NoNewClear last r.third))
    (elapsed : last + 2000 ≤ x.gate.now) : ¬ Permitted .C x r := by
  apply observers_insufficient
  intro pair
  rcases old with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩ <;>
    rcases pair with ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩ <;>
    first
    | exact stale a elapsed f
    | exact stale b elapsed f
    | exact stale b elapsed g
    | exact stale c elapsed g

/-- Two authority-issued leases of equal duration. These are model inputs.
    No transition lets a worker issue or extend one. -/
private def lease (id : String) (start : Nat) : Lease :=
  ⟨id, "worker-a", "job-n", fun op => decide (op = .apply_item), start, start + 120000⟩

private def probe (now : Nat) (l : Lease) : Request :=
  let gate : Gate := ⟨"worker-a", now, fun p => decide (p.id = l.id),
    fun _ _ => false, fun _ _ => false, true, false, none, true⟩
  ⟨gate, l, "job-n", 1, false, ⟨false, 0⟩⟩

private def clears (t : Nat) : Reports := ⟨.good t, .good t, .good t, .good t⟩

/-- Same time, scope, absent alarm and current reports. Only the lease
    accepted by the authority changes. These are alternative decisions,
    not repeated writes to a receipt already recorded. -/
theorem renewal_witness (design : Variant) :
    let original := probe 120001 (lease "original" 0)
    let renewed := probe 120001 (lease "renewed" 119000)
    ¬ Permitted design original (clears 120000) ∧
    Permitted design renewed (clears 120000) := by
  refine ⟨fixed_expiry (by decide), rfl, ?_⟩
  have fresh : Fresh 120001 (.good 120000) := ⟨by decide, by decide⟩
  cases design with
  | A => trivial
  | B => exact fresh
  | C =>
    refine ⟨.inl ⟨fresh, fresh⟩, ?_⟩
    intro veto
    rcases veto with h | h | h <;> contradiction

/-- Holding the last clearance fixed changes two decisions even if an
    independent issuer has supplied a renewed lease. -/
theorem frozen_witness :
    let x := probe 120001 (lease "renewed" 119000)
    Permitted .A x (clears 0) ∧ ¬ Permitted .B x (clears 0) ∧
    ¬ Permitted .C x (clears 0) :=
  ⟨⟨rfl, trivial⟩, single_cutoff (last := 0) (Nat.le_refl _) (by decide),
    pair_cutoff (last := 0) (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) (by decide)⟩

#print axioms fixed_expiry
#print axioms stale
#print axioms single_cutoff
#print axioms pair_cutoff
#print axioms renewal_witness
#print axioms frozen_witness
end Renewal
