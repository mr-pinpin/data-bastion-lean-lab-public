import OutletView

/- A transfer to B represents permanent loss from the shared buffer.
   Nothing ever returns from B. Only A crosses the observed boundary.
   The additional observation is one trustworthy lower bound on the
   cumulative number of losses at the end of the log. -/
namespace OutletLoss
open Outlets OutletView

variable {x y : State} {log : List Reading} {k : Nat}

/-- Keep k losses and restore the other r replies to the buffer.
    B's wire is immaterial and can hold all k indefinitely. -/
def restore (x : State) (k r : Nat) : State :=
  { x with buffered := r + x.buffered, flushedB := k, wireB := k }

theorem project (run : Run log x) : ∀ k r, k + r = x.flushedB →
    Run log (restore x k r) := by
  induction run with
  | start =>
    intro k r h
    change k + r = 0 at h
    have hr := Nat.eq_zero_of_add_eq_zero_right ((Nat.add_comm r k).trans h)
    subst r
    change k = 0 at h
    subst k
    exact .start
  | step _ s ih =>
    intro k r h
    cases s with
    | prepare => have made := Run.step (ih k r h) .prepare; exact made
    | drop => have made := Run.step (ih k r h) .drop; exact made
    | emit => have made := Run.step (ih k r h) .emit; exact made
    | flushA => have made := Run.step (ih k r h) .flushA; exact made
    | crossA => have made := Run.step (ih k r h) .crossA; exact made
    | sealData => have made := Run.step (ih k r h) .sealData; exact made
    | sealA => have made := Run.step (ih k r h) .sealA; exact made
    | sealB => have made := Run.step (ih k r h) .sealB; exact made
    | wait | crossB => have made := Run.step (ih k r h) .wait; exact made
    | flushB =>
      cases r with
      | succ r =>
        have prev := ih k r (Nat.succ.inj h)
        unfold restore
        dsimp only
        rw [succAdd]
        have made := Run.step prev .wait; exact made
      | zero =>
        cases k with
        | zero => cases h
        | succ k => have made := Run.step (ih k 0 (Nat.succ.inj h)) .flushB; exact made

/-- The minimum loss count allowed by the report is always possible
    with this precise sequence of readings. -/
theorem attained (run : Run log x) (bound : k ≤ x.flushedB) :
    ∃ y, Run log y ∧ viewA y = viewA x ∧ y.flushedB = k := by
  obtain ⟨r, h⟩ := Nat.le.dest bound
  exact ⟨_, project run k r h, rfl, rfl⟩

/-- Retained replies plus the two totals exactly account for inputs
    and the observed wire. -/
theorem count (run : Run log x) :
    x.buffered + x.wireA + (x.flushedA + x.flushedB) = x.sent + x.wireA := by
  rw [Nat.add_assoc, Nat.add_comm x.wireA, ← Nat.add_assoc,
      ← Nat.add_assoc, ← balance run]

/-- Sharp upper bound for replies still held. We avoid truncated subtraction.
    This counts physical retention even if the boundary is sealed. -/
theorem maximum (run : Run log x) (bound : k ≤ x.flushedB) :
    (∀ y, Run log y → viewA y = viewA x → k ≤ y.flushedB →
       y.buffered + y.wireA + (x.flushedA + k) ≤ x.sent + x.wireA) ∧
    (∃ y, Run log y ∧ viewA y = viewA x ∧ k ≤ y.flushedB ∧
       y.buffered + y.wireA + (x.flushedA + k) = x.sent + x.wireA) := by
  constructor
  · intro y ry same low
    have f : y.flushedA = x.flushedA := congrArg (fun v : Reading => v.2.2.2.2.2) same
    have s : y.sent = x.sent := congrArg (fun v : Reading => v.2.2.2.2.1) same
    have w : y.wireA = x.wireA := congrArg (fun v : Reading => v.2.2.2.1) same
    rw [← f, ← s, ← w, ← count ry]
    exact Nat.add_le_add_left (Nat.add_le_add_left low _) _
  · obtain ⟨y, ry, same, lost⟩ := attained run bound
    refine ⟨y, ry, same, Nat.le_of_eq lost.symm, ?_⟩
    have f : y.flushedA = x.flushedA := congrArg (fun v : Reading => v.2.2.2.2.2) same
    have s : y.sent = x.sent := congrArg (fun v : Reading => v.2.2.2.2.1) same
    have w : y.wireA = x.wireA := congrArg (fun v : Reading => v.2.2.2.1) same
    rw [← f, ← s, ← w, ← lost]
    exact count ry

def CertainAt (log : List Reading) (v : Reading) (k : Nat) : Prop :=
  ∀ y, Run log y → viewA y = v → k ≤ y.flushedB → Blocks y .crossA

def EnoughAt (k : Nat) : Reading → Prop
  | (_,a,_,w,s,f) => a = true ∨ (w = 0 ∧ s = f + k)

theorem exact (run : Run log x) (data : x.dataSealed = true)
    (bound : k ≤ x.flushedB) :
    CertainAt log (viewA x) k ↔ EnoughAt k (viewA x) := by
  constructor
  · intro cert
    obtain ⟨y, ry, same, lost⟩ := attained run bound
    have dy : y.dataSealed = true := (congrArg Prod.fst same).trans data
    have safe := (exactA dy).mp (cert _ ry same (Nat.le_of_eq lost.symm))
    rw [← same]
    rcases safe with net | ⟨empty, wire⟩
    · exact .inl net
    · have inv := balance ry
      unfold Outlets.Inv at inv
      rw [empty, zeroAdd, lost] at inv
      exact .inr ⟨wire, inv⟩
  · intro yes y ry same low
    have dy : y.dataSealed = true := (congrArg Prod.fst same).trans data
    have ok : EnoughAt k (viewA y) := same.symm ▸ yes
    change y.sealedA = true ∨ (y.wireA = 0 ∧ y.sent = y.flushedA + k) at ok
    rcases ok with net | ⟨wire, allA⟩
    · exact @boundaryA y net
    · have empty := (squeeze (Nat.le_refl y.flushedA) low ((balance ry).symm.trans allA)).1
      exact @closedA y dy empty wire

/-- One permanent loss, empty wire, open network. The loss report
    changes what can be certified for the exact same observed run. -/
theorem oneLoss :
    ∃ log, Run log gone ∧ CertainAt log (viewA gone) 1 ∧ ¬ CertainAt log (viewA gone) 0 := by
  have r := Run.step (Run.step (Run.step (Run.step (Run.step Run.start
    .prepare) .emit) .flushB) .crossB) .sealData
  refine ⟨_, r, (exact r rfl (Nat.le_refl 1)).mpr (.inr ⟨rfl,rfl⟩), ?_⟩
  intro cert
  have h := (exact r rfl (Nat.zero_le 1)).mp cert
  rcases h with net | ⟨_, eq⟩
  · cases net
  · cases eq

#print axioms project
#print axioms attained
#print axioms count
#print axioms maximum
#print axioms exact
#print axioms oneLoss
end OutletLoss
