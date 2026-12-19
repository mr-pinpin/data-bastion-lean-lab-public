import AuthorityIsolated

/- One fixed node and one admitted logical key. Event boundaries are
   abstract, not a timing or scheduling model. Input facts are trusted
   snapshots for the same key/node. The issuer and store remain faithful.
   An administrative readmission event means independent approval occurred. -/
namespace Cut
open Oracle AuthorityIsolated

inductive Phase where
  | idle | pending | recorded

structure State where
  excluded : Bool
  phase : Phase

inductive Event where
  | notice | exclude | readmit | authorize | persist | replay | wait

/-- One decision, tied to the exclusion and durable receipt at this step.
    Continues checks the original admission as well as the current lease.
    Its successful branch is used as an eligibility test only. -/
def Ready (v : Variant) (s : Provenance.Start) (a : Attempt) (receipt : Bool) : Prop :=
  Continues v s a ∧ a.work.hasReceipt = receipt

inductive Step (v : Variant) (s : Provenance.Start) : State → Event → State → Prop where
  | notice {x} : Step v s x .notice x
  | exclude {x} : Step v s x .exclude {x with excluded := true}
  | readmit {p} : Step v s ⟨true,p⟩ .readmit ⟨false,p⟩
  | authorize {a} : Ready v s a false →
      Step v s ⟨false,.idle⟩ .authorize ⟨false,.pending⟩
  | persist {b} : Step v s ⟨b,.pending⟩ .persist ⟨b,.recorded⟩
  | replay {a} : Ready v s a true →
      Step v s ⟨false,.recorded⟩ .replay ⟨false,.recorded⟩
  | wait {x} : Step v s x .wait x

inductive Trace (v : Variant) (s : Provenance.Start) : State → List Event → State → Prop where
  | done {x} : Trace v s x [] x
  | next {x y z e es} : Step v s x e y → Trace v s y es z → Trace v s x (e :: es) z

variable {v : Variant} {s : Provenance.Start} {x y z : State} {e : Event} {es : List Event}

theorem checked (h : Step v s x e y) (use : e = .authorize ∨ e = .replay) :
    ∃ a, Continues v s a ∧ Permitted v (request a) a.reports := by
  rcases use with rfl | rfl
  · cases h with | authorize ok => exact ⟨_, ok.1, authorized ok.1⟩
  · cases h with | replay ok => exact ⟨_, ok.1, authorized ok.1⟩

theorem holds (path : Trace v s x es z) (cut : x.excluded = true)
    (locked : Event.readmit ∉ es) :
    z.excluded = true ∧ Event.authorize ∉ es ∧ Event.replay ∉ es := by
  induction path with
  | done => exact ⟨cut, (by intro h; cases h), (by intro h; cases h)⟩
  | @next x y z e es step _ ih =>
    have ne : e ≠ .readmit := by intro eq; cases eq; exact locked (.head _)
    have one : y.excluded = true ∧ e ≠ .authorize ∧ e ≠ .replay := by
      cases step <;> first | contradiction | exact ⟨cut, by intro h; contradiction, by intro h; contradiction⟩
                           | exact ⟨rfl, by intro h; contradiction, by intro h; contradiction⟩
    obtain ⟨endCut, noNew, noReplay⟩ := ih one.1 (fun h => locked (.tail _ h))
    refine ⟨endCut, ?_, ?_⟩
    · intro h
      cases h with
      | head => exact one.2.1 rfl
      | tail _ rest => exact noNew rest
    · intro h
      cases h with
      | head => exact one.2.2 rfl
      | tail _ rest => exact noReplay rest

def effects : List Event → Nat
  | [] => 0
  | .persist :: rest => (effects rest).succ
  | _ :: rest => effects rest

def remaining : Phase → Nat
  | .recorded => 0
  | _ => 1

theorem once (path : Trace v s x es z) : effects es ≤ remaining x.phase := by
  induction path with
  | done => exact Nat.zero_le _
  | next step _ ih =>
    cases step with
    | persist => exact Nat.succ_le_succ ih
    | _ => exact ih

/-- A counterexample to interpreting exclusion as cancellation. -/
theorem late (ok : Ready v s a false) :
    Trace v s ⟨false,.idle⟩ [.authorize,.exclude,.persist] ⟨true,.recorded⟩ :=
  .next (.authorize ok) (.next .exclude (.next .persist .done))

/-- Possible, not inevitable, even when a valid request is available. -/
theorem possible (ok : Ready v s a false) :
    Trace v s ⟨false,.idle⟩ [.authorize,.persist] ⟨false,.recorded⟩ :=
  .next (.authorize ok) (.next .persist .done)

theorem delay (n : Nat) : Trace v s x (List.replicate n .wait) x := by
  induction n with
  | zero => exact .done
  | succ _ ih => rw [List.replicate_succ]; exact .next .wait ih

/-- A concrete admissible input for each design, ruling out vacuity.
    The first notice is emission alone. The later exclusion is effective. -/
theorem witness (design : Variant) :
    ∃ start, Trace design start ⟨false,.idle⟩
      [.notice,.authorize,.exclude,.persist] ⟨true,.recorded⟩ := by
  let q : Provenance.Request := ⟨"job", 1, 2⟩
  let s : Provenance.Start := ⟨some .trusted, q, true, "ref"⟩
  let work : Provenance.Resume := ⟨q, some "ref",
    ⟨"worker", 10, fun _ => true, fun _ _ => false, fun _ _ => false, true, false, none, true⟩,
    ⟨"lease", "worker", q.job, fun op => decide (op = .apply_item), 0, 100⟩,
    ⟨false, 0⟩, false, true, false⟩
  let a : Attempt := ⟨work, false, ⟨.good 9,.good 9,.good 9,.good 9⟩⟩
  refine ⟨s, .next .notice (late (a := a) ⟨⟨rfl, ?_, rfl⟩, rfl⟩)⟩
  have good : Fresh 10 (.good 9) := ⟨by decide, by decide⟩
  cases design with
  | A => trivial
  | B => exact good
  | C =>
    refine ⟨.inl ⟨good, good⟩, ?_⟩
    intro alert
    rcases alert with h | h | h <;> contradiction

#print axioms witness
#print axioms checked
#print axioms holds
#print axioms once
#print axioms late
#print axioms possible
#print axioms delay
end Cut
