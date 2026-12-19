/- Team hypothesis. After network and admission barriers for one generation,
   a fixed ordered inventory covers n independent, already reserved writes.
   No new reservation from that generation. The next generation has not begun.
   Assume each key can resolve independently, with a durable receipt or a
   durable cancellation. Only effect replies are observable before the query. -/
namespace ClosureView

inductive Row (α : Type) : Nat → Type
  | nil : Row α 0
  | cons {n} : α → Row α n → Row α (n+1)

inductive Phase where
  | free | pending | saved

open Phase Row
abbrev State := Row Phase
abbrev Bits := Row Bool
variable {n : Nat}

/-- Each old reservation can wait, cancel or save. All replies may be lost.
    A delivered receipt identifies its position, numbered from the right. -/
inductive Seen : {k : Nat} → State k → List Nat → Prop
  | nil : Seen .nil []
  | cancel {k} {s : State k} {r} : Seen s r → Seen (cons free s) r
  | wait {k} {s : State k} {r} : Seen s r → Seen (cons pending s) r
  | lost {k} {s : State k} {r} : Seen s r → Seen (cons saved s) r
  | delivered {k} {s : State k} {r} : Seen s r → Seen (cons saved s) (k :: r)

theorem silent (s : State n) : Seen s [] := by
  induction s with
  | nil => exact .nil
  | cons x _ ih =>
    cases x
    · exact .cancel ih
    · exact .wait ih
    · exact .lost ih

/-- One old reservation resolves. true marks a new effect. -/
inductive Step : {k : Nat} → State k → Bool → State k → Prop
  | cancel {k} {s : State k} : Step (cons pending s) false (cons free s)
  | save {k} {s : State k} : Step (cons pending s) true (cons saved s)
  | next {k} {s t : State k} {b x} :
      Step s b t → Step (cons x s) b (cons x t)

/-- A finite continuation containing a new effect, allowing prior cancellations. -/
inductive Late : {k : Nat} → State k → Prop
  | now {k} {s t : State k} : Step s true t → Late s
  | later {k} {s t : State k} : Step s false t → Late t → Late s

def clear : {k : Nat} → State k → Bool
  | _, .nil => true
  | _, .cons .pending _ => false
  | _, .cons .free s | _, .cons .saved s => clear s

private theorem blocked {s t : State n} {b} (step : Step s b t) :
    clear s = false := by
  induction step with
  | cancel | save => rfl
  | @next _ _ _ _ x _ ih => cases x <;> first | rfl | exact ih

private theorem enabled (s : State n) (h : clear s = false) :
    ∃ t, Step s true t := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    cases x with
    | pending => exact ⟨_, .save⟩
    | free | saved =>
      obtain ⟨_, step⟩ := ih h
      exact ⟨_, .next step⟩

theorem closure (s : State n) : clear s = true ↔ ¬ Late s := by
  constructor
  · intro h bad
    cases bad with
    | now step | later step _ => exact Bool.noConfusion (h.symm.trans (blocked step))
  · intro safe
    cases h : clear s with
    | true => rfl
    | false =>
      obtain ⟨_, step⟩ := enabled s h
      exact False.elim (safe (.now step))

def receipt : {k : Nat} → State k → Bits k
  | _, .nil => .nil
  | _, .cons .saved s => .cons true (receipt s)
  | _, .cons .free s | _, .cons .pending s => .cons false (receipt s)

/-- Wait for global closure, then use the recorded result for true
    and request a freshly authorized attempt for false. -/
def plan (s : State n) : Option (Bits n) :=
  if clear s then some (receipt s) else none

private def resolved : {k : Nat} → Bits k → State k
  | _, .nil => .nil
  | _, .cons true bs => .cons saved (resolved bs)
  | _, .cons false bs => .cons free (resolved bs)

private theorem resolvedOk (bs : Bits n) :
    clear (resolved bs) = true ∧ receipt (resolved bs) = bs := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b <;> exact ⟨ih.1, congrArg (cons _) ih.2⟩

private def emptyRow : (k : Nat) → State k
  | 0 => .nil
  | k+1 => .cons free (emptyRow k)

theorem bothAnswers (k : Nat) (b : Bool) :
    ∃ s : State (k+1), Seen s [] ∧ clear s = b := by
  have ok : clear (emptyRow k) = true := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  cases b with
  | false => exact ⟨cons pending (emptyRow k), silent _, rfl⟩
  | true => exact ⟨cons free (emptyRow k), silent _, ok⟩

def exampleFor : Option (Bits (n+1)) → State (n+1)
  | none => .cons pending (emptyRow n)
  | some bs => resolved bs

theorem allPlans (p : Option (Bits (n+1))) :
    Seen (exampleFor p) [] ∧ plan (exampleFor p) = p := by
  refine ⟨silent _, ?_⟩
  cases p with
  | none => rfl
  | some bs =>
    change plan (resolved bs) = some bs
    unfold plan
    rw [(resolvedOk bs).1, (resolvedOk bs).2]
    rfl

/-- Even with a fixed empty reply history any exact decoder must
    distinguish all the examples. Applies also to the closure question. -/
theorem necessary {V R : Type} (ask : State n → R) (view : State n → V)
    (answer : V → R) (exactOn : ∀ s, Seen s [] → answer (view s) = ask s)
    {s t : State n} (same : view s = view t) : ask s = ask t :=
  (exactOn s (silent s)).symm.trans
    ((congrArg answer same).trans (exactOn t (silent t)))

theorem planLowerBound {V : Type} (view : State (n+1) → V)
    (answer : V → Option (Bits (n+1)))
    (exactOn : ∀ s, Seen s [] → answer (view s) = plan s)
    {p q : Option (Bits (n+1))}
    (same : view (exampleFor p) = view (exampleFor q)) : p = q :=
  (allPlans p).2.symm.trans
    ((necessary plan view answer exactOn same).trans (allPlans q).2)

theorem receiptsMissPending :
    ∃ s t : State 2, Seen s [] ∧ Seen t [] ∧ receipt s = receipt t ∧
      ¬ Late s ∧ Late t :=
  ⟨cons saved (cons free nil), cons saved (cons pending nil), silent _, silent _,
   rfl, (closure _).mp rfl, .now (.next .save)⟩

theorem sameClosureDifferentPlans :
    ∃ s t : State 2, Seen s [] ∧ Seen t [] ∧ clear s = true ∧ clear t = true ∧
      plan s ≠ plan t :=
  ⟨cons saved (cons free nil), cons free (cons saved nil), silent _, silent _,
    rfl, rfl, by intro h; cases h⟩

end ClosureView
