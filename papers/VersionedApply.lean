/- A single provisional change. The principal is authenticated separately
   from the decoded request. The oracle reply is an abstract authenticated
   observation, not bytes. The final comparison and effect are one event. -/
namespace VersionedApply

structure Call where
  node : Nat
  job : Nat
  method : Nat
  resource : Nat
  value : Nat
  key : Nat
  attempt : Nat
  schema : Nat
  deriving DecidableEq

structure Snapshot where
  rev : Nat
  schema : Nat
  admitted : Nat → Bool
  original : Call → Bool
  policy : Call → Bool

structure Reply where
  call : Call
  rev : Nat
  yes : Bool
  deriving DecidableEq

def eligible (s : Snapshot) (peer : Nat) (c : Call) : Prop :=
  peer = c.node ∧ s.schema = c.schema ∧ s.admitted c.node = true ∧
  s.original c = true ∧ s.policy c = true

abbrev Answer := Option Reply

def expected (s : Snapshot) (c : Call) : Answer := some ⟨c, s.rev, true⟩

/-- Partial result of a check in the source snapshot. -/
def check (s : Snapshot) (peer : Nat) (c : Call) (a : Answer) : Bool :=
  decide (peer = c.node ∧ s.schema = c.schema ∧ s.admitted c.node = true ∧
          s.original c = true ∧ s.policy c = true ∧ a = expected s c)

/-- Strict acceptance only. false rejects this attempt without applying. -/
def commit (s t : Snapshot) (peer : Nat) (c : Call) (a : Answer) : Bool :=
  if s.rev = t.rev then check s peer c a else false

/-- No revision reuse across any relevant change for this request. -/
def Coherent (s t : Snapshot) (c : Call) : Prop :=
  s.rev = t.rev → s.schema = t.schema ∧ s.admitted c.node = t.admitted c.node ∧
    s.original c = t.original c ∧ s.policy c = t.policy c

variable {s t : Snapshot} {p : Nat} {c : Call} {a : Answer}

theorem checked (h : check s p c a = true) :
    eligible s p c ∧ a = expected s c := by
  unfold check at h
  obtain ⟨hp, hv, hu, hi, ha, hr⟩ := of_decide_eq_true h
  exact ⟨⟨hp, hv, hu, hi, ha⟩, hr⟩

theorem fence (h : commit s t p c a = true) :
    s.rev = t.rev ∧ check s p c a = true := by
  unfold commit at h
  split at h
  · exact ⟨by assumption, h⟩
  · contradiction

theorem endToEnd (consistent : Coherent s t c) (h : commit s t p c a = true) :
    eligible t p c ∧ a = expected t c := by
  obtain ⟨same, ok⟩ := fence h
  obtain ⟨⟨peer, ver, member, intent, allow⟩, answer⟩ := checked ok
  obtain ⟨v, m, i, d⟩ := consistent same
  refine ⟨⟨peer, v.symm.trans ver, m.symm.trans member,
    i.symm.trans intent, d.symm.trans allow⟩, ?_⟩
  unfold expected at *
  rw [← same]
  exact answer

theorem wrongAnswer (wrong : a ≠ expected s c) : commit s t p c a = false := by
  cases h : commit s t p c a with
  | false => rfl
  | true => exact False.elim (wrong (checked (fence h).2).2)

theorem differentAttempt {other : Call} (diff : other.attempt ≠ c.attempt) :
    commit s t p c (expected s other) = false := by
  apply wrongAnswer
  unfold expected
  intro h
  cases h
  exact diff rfl

theorem revoked (consistent : Coherent s t c) (removed : t.admitted c.node = false) :
    commit s t p c a = false := by
  cases h : commit s t p c a with
  | false => rfl
  | true => exact Bool.noConfusion (removed.symm.trans (endToEnd consistent h).1.2.2.1)

/-- A schema announcement can be in transit. At the mediated handoff,
    require that the intended recipient is the actual authenticated peer. -/
def release (t : Snapshot) (target peer version : Nat) : Bool :=
  decide (target = peer ∧ t.admitted peer = true ∧ t.schema = version)

theorem delivered {node version : Nat} (h : release t node p version = true) :
    node = p ∧ t.admitted p = true ∧ t.schema = version := by
  unfold release at h
  exact of_decide_eq_true h

private def start : Snapshot := ⟨10, 3, fun _ => true, fun _ => true, fun _ => true⟩
private def request : Call := ⟨7, 1, 2, 8, 4, 9, 5, 3⟩
private def after : Snapshot := { start with rev := 11, admitted := fun _ => false }

theorem delayed :
    ∃ x y : Snapshot, ∃ q : Call, ∃ r : Answer,
      Coherent x y q ∧ x.schema = y.schema ∧
      commit x x q.node q r = true ∧ check x q.node q r = true ∧
      y.admitted q.node = false ∧ commit x y q.node q r = false ∧
      release x q.node q.node q.schema = true ∧
      release y q.node q.node q.schema = false :=
  ⟨start, after, request, expected start request,
   by intro h; contradiction, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem staleRevision :
    ∃ x y : Snapshot, ∃ q : Call, x.schema = y.schema ∧
      x.rev = y.rev ∧ y.admitted q.node = false ∧
      commit x y q.node q (expected x q) = true :=
  ⟨start, {after with rev := 10}, request, rfl, rfl, rfl, rfl⟩

theorem formatIsNotIdentityOrPermission :
    ∃ x y : Snapshot, ∃ q : Call, ∃ other : Nat, other ≠ q.node ∧
      release x other other q.schema = true ∧ release x q.node q.node q.schema = true ∧
      commit x x q.node q (expected x q) = true ∧
      commit x x other q (expected x q) = false ∧
      release y q.node q.node q.schema = true ∧ y.policy q = false ∧
      commit y y q.node q (expected y q) = false ∧
      commit x y q.node q (expected x q) = false :=
  ⟨start, { start with rev := 11, policy := fun _ => false }, request, 8,
    by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fixing an offline observation cannot decide correctly in both worlds. -/
theorem offlineChoice :
    ∃ x y : Snapshot, ∃ q : Call, ∃ r : Answer,
      Coherent x x q ∧ Coherent x y q ∧ x.schema = y.schema ∧
      ∀ localAnswer : Snapshot → Call → Answer → Bool,
        ¬ (localAnswer x q r = commit x x q.node q r ∧
           localAnswer x q r = commit x y q.node q r) := by
  refine ⟨start, after, request, expected start request,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, by intro h; contradiction, rfl, ?_⟩
  intro _ h
  exact Bool.noConfusion (show true = false from h.1.symm.trans h.2)

end VersionedApply
