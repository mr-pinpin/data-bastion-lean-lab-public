import HiddenStage

/- Team hypothesis. Counts the replies that cross the external boundary
   along a run of `HiddenStage`: one retired generation, one outlet, a
   buffer nobody can read, emission checked against the data seal. -/
namespace OutletBudget
open HiddenStage

def crossings : List Event → Nat
  | [] => 0
  | .cross :: es => crossings es + 1
  | _ :: es => crossings es

/-- Replies past the control and not yet outside. -/
def held (x : State) : Nat := x.buffered + x.wire

variable {x y z : State} {es fs : List Event}

/-- After the data seal nothing is added: what crosses later plus what is
    still held equals what was held at the seal. -/
theorem conserved (path : Path x es y) (data : x.dataSealed = true) :
    crossings es + held y = held x := by
  induction path with
  | done => exact zeroAdd _
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flush => exact (ih data).trans (succAdd _ _).symm
    | cross => exact (succAdd _ _).trans (congrArg Nat.succ (ih data))
    | sealData => exact ih rfl
    | drop | sealNetwork | wait => exact ih data

/-- The budget: at most the replies held at the seal cross afterwards. -/
theorem budget (path : Path x es y) (data : x.dataSealed = true) :
    crossings es ≤ held x :=
  Nat.le.intro (conserved path data)

theorem zeroAdd3 (a c : Nat) : 0 + a + c = a + c :=
  congrArg (· + c) (zeroAdd a)

theorem succAdd3 (a b c : Nat) : (a + 1) + b + c = (a + b + c) + 1 :=
  (congrArg (· + c) (succAdd a b)).trans (succAdd (a + b) c)

theorem succInj3 {a c s w : Nat} (h : a + (c + 1) = s + (w + 1)) :
    a + c = s + w := Nat.succ.inj h

theorem heldTotals (inv : Inv x) : held x + x.flushed = x.sent + x.wire :=
  calc x.buffered + x.wire + x.flushed
      = x.buffered + (x.wire + x.flushed) := Nat.add_assoc ..
    _ = x.buffered + (x.flushed + x.wire) :=
        congrArg (x.buffered + ·) (Nat.add_comm ..)
    _ = x.buffered + x.flushed + x.wire := (Nat.add_assoc ..).symm
    _ = x.sent + x.wire := congrArg (· + x.wire) inv.symm

/-- The ledger, with no seal at all: read the outlet total and the wire at
    the start of any run and the inlet total at its end. Their difference
    counts what crossed in between plus what is still held. -/
theorem ledger (path : Path x es y) (inv : Inv x) :
    crossings es + held y + x.flushed = y.sent + x.wire := by
  induction path with
  | done => exact (zeroAdd3 _ _).trans (heldTotals inv)
  | next step _ ih =>
    cases step with
    | emit => exact ih (invStep .emit inv)
    | flush => exact succInj3 (ih (invStep .flush inv))
    | cross => exact (succAdd3 _ _ _).trans (congrArg Nat.succ (ih inv))
    | prepare | drop | sealData | sealNetwork | wait => exact ih inv

/-- The budget from what can be read, all three read at one moment after
    the data seal. -/
theorem fromTotals (path : Path x es y) (data : x.dataSealed = true)
    (inv : Inv x) :
    crossings es + held y + x.flushed = x.sent + x.wire :=
  (ledger path inv).trans (congrArg (· + x.wire) (frozen path data).2)

/-- Inlet total read first, after the data seal (at `x`); outlet total and
    wire read together later (at `y`). The number bounds what crosses from
    the second reading on. -/
theorem sentFirst (p1 : Path x es y) (p2 : Path y fs z)
    (data : x.dataSealed = true) (inv : Inv x) :
    crossings fs + held z + y.flushed = x.sent + y.wire :=
  (fromTotals p2 (frozen p1 data).1 (invPath p1 inv)).trans
    (congrArg (· + y.wire) (frozen p1 data).2)

/-- Outlet total and wire read together first (at `x`, even before the
    seal); inlet total read later, after the data seal (at `y`). The number
    counts everything that crosses from the first reading on. -/
theorem outletFirst (p1 : Path x es y) (p2 : Path y fs z)
    (inv : Inv x) (data : y.dataSealed = true) :
    crossings es + crossings fs + held z + x.flushed = y.sent + x.wire :=
  (congrArg (· + x.flushed) ((Nat.add_assoc ..).trans
    (congrArg (crossings es + ·) (conserved p2 data)))).trans (ledger p1 inv)

/-- The budget is reached: with the network open, every held reply can
    still cross. -/
theorem reached (b : Nat) : ∀ (w p s f : Nat), ∃ es y,
    Path ⟨true,false,p,b,w,s,f⟩ es y ∧ crossings es = b + w := by
  induction b with
  | zero =>
    intro w
    induction w with
    | zero => intro p s f; exact ⟨[], _, .done, rfl⟩
    | succ w ih =>
      intro p s f
      obtain ⟨es, y, path, h⟩ := ih p s f
      exact ⟨.cross :: es, y, .next .cross path, congrArg Nat.succ h⟩
  | succ b ihb =>
    intro w
    induction w with
    | zero =>
      intro p s f
      obtain ⟨es, y, path, h⟩ := ihb 0 p s (f+1)
      exact ⟨.flush :: .cross :: es, y, .next .flush (.next .cross path),
        (congrArg Nat.succ h).trans (succAdd b 0).symm⟩
    | succ w ih =>
      intro p s f
      obtain ⟨es, y, path, h⟩ := ih p s f
      exact ⟨.cross :: es, y, .next .cross path, congrArg Nat.succ h⟩

/-- The inlet total must be read after the data seal. Before it, equal
    totals and an empty wire give the number zero, and any number of
    replies can still cross. -/
theorem unbounded (n : Nat) : ∀ s : Nat, ∃ es y,
    Path ⟨false,false,0,0,0,s,s⟩ es y ∧ crossings es = n := by
  induction n with
  | zero => intro s; exact ⟨[], _, .done, rfl⟩
  | succ n ih =>
    intro s
    obtain ⟨es, y, path, h⟩ := ih (s+1)
    exact ⟨.prepare :: .emit :: .flush :: .cross :: es, y,
      .next .prepare (.next .emit (.next .flush (.next .cross path))),
      congrArg Nat.succ h⟩

/-- Closure is the case of an empty budget. -/
theorem emptyBudget (data : x.dataSealed = true) (zero : held x = 0)
    (path : Path x es y) : crossings es = 0 :=
  Nat.eq_zero_of_le_zero (zero ▸ budget path data)

#print axioms conserved
#print axioms budget
#print axioms ledger
#print axioms fromTotals
#print axioms sentFirst
#print axioms outletFirst
#print axioms reached
#print axioms unbounded
#print axioms emptyBudget
end OutletBudget
