/- A report may include the full history visible to a reader.
   Authorization means the independent policy really permits this action,
   regardless of what the report claims. No prior trusted witness survives
   in the last two results. -/
namespace DomainLoss

structure Execution (View : Type) where
  authorized : Bool
  committed : Bool
  report : View

variable {V : Type}

def Safe (e : Execution V) : Prop := e.committed = true → e.authorized = true

theorem trusted_boundary (e : Execution V) (decision : Bool)
    (enforced : e.committed = true → decision = true)
    (sound : decision = true → e.authorized = true) : Safe e :=
  fun effect => sound (enforced effect)

/-- The second world drops the store's obligation to obey a denial.
    Both can report anything, including the very same denial. -/
theorem same_report (v : V) :
    ∃ a b : Execution V, a.report = b.report ∧ a.authorized = false ∧
      b.authorized = false ∧ Safe a ∧ ¬ Safe b := by
  refine ⟨⟨false, false, v⟩, ⟨false, true, v⟩, rfl, rfl, rfl, ?_, ?_⟩
  · intro impossible
    exact impossible
  · intro safe
    exact Bool.false_ne_true (safe rfl)

/-- No binary verdict based solely on those reports is always correct. -/
theorem no_reliable_verdict (v : V) (judge : V → Bool) :
    ¬ ∀ e : Execution V, judge e.report = true ↔ Safe e := by
  intro correct
  obtain ⟨a, b, same, _, _, ok, bad⟩ := same_report v
  have yes := (correct a).mpr ok
  rw [same] at yes
  exact bad ((correct b).mp yes)

#print axioms trusted_boundary
#print axioms same_report
#print axioms no_reliable_verdict
end DomainLoss
