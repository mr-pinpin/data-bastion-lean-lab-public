/- A permit for one abstract action. The authority and the clock are
   trusted. A requester's own confidence is not a permission. -/
namespace Authorization

structure Request where
  approved : Bool
  excluded : Bool
  now : Nat
  expiry : Nat
  selfReport : Bool

def accepts (r : Request) : Bool :=
  if r.excluded then false
  else if r.now < r.expiry then r.approved else false

theorem authorizedOnly :
    ∀ r : Request, accepts r = true →
      r.approved = true ∧ r.excluded = false ∧ r.now < r.expiry := by
  intro r ok
  unfold accepts at ok
  cases status : r.excluded with
  | true => rw [status] at ok; contradiction
  | false =>
    rw [status] at ok
    change (if r.now < r.expiry then r.approved else false) = true at ok
    split at ok
    · exact ⟨ok, rfl, by assumption⟩
    · contradiction

end Authorization
