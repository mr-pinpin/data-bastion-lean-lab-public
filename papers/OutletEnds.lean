import OutletBudget

/- Team hypothesis. Evidence taken only at the two ends of the outlet of
   `HiddenStage`: the count of emissions kept by the control (`sent`) and
   a count of crossings kept by the external boundary. Nothing is read
   from the transport: not its buffer, not its outlet total, not the wire.
   Adds no state and no step; the boundary's count is the number of
   `cross` steps of the run since the outlet started. -/
namespace OutletEnds
open HiddenStage OutletBudget

variable {x y z : State} {es fs : List Event}

theorem pathAppend (p1 : Path x es y) (p2 : Path y fs z) :
    Path x (es ++ fs) z := by
  induction p1 with
  | done => exact p2
  | next step _ ih => exact .next step (ih p2)

theorem crossingsAppend : ∀ es fs : List Event,
    crossings (es ++ fs) = crossings es + crossings fs
  | [], _ => (zeroAdd _).symm
  | e :: es, fs => by
    cases e with
    | cross =>
      exact (congrArg Nat.succ (crossingsAppend es fs)).trans (succAdd _ _).symm
    | _ => exact crossingsAppend es fs

theorem heldZero (h : y.buffered + y.wire = 0) :
    y.buffered = 0 ∧ y.wire = 0 :=
  ⟨Nat.eq_zero_of_add_eq_zero_right h,
   Nat.eq_zero_of_add_eq_zero_right ((Nat.add_comm y.wire y.buffered).trans h)⟩

/-- The two end counts differ by exactly what is still between them:
    crossed so far plus held now equals emitted so far. No seal needed. -/
theorem ends (run : Path start es y) : crossings es + held y = y.sent :=
  ledger run (rfl : start.sent = start.buffered + start.flushed)

/-- Data sealed and the two end counts equal: nothing crosses later. -/
theorem certified (run : Path start es y) (data : y.dataSealed = true)
    (same : crossings es = y.sent) : Blocks y .cross := by
  have zero : held y = 0 :=
    cancel ((Nat.add_comm (held y) (crossings es)).trans
      ((ends run).trans same.symm))
  exact @closed y data (heldZero zero).1 (heldZero zero).2

/-- With the data sealed and the network open, the two end counts decide
    closure exactly. -/
theorem exactEnds (run : Path start es y) (data : y.dataSealed = true)
    (net : y.networkSealed = false) :
    Blocks y .cross ↔ crossings es = y.sent := by
  constructor
  · intro block
    cases (exactRoute data).mp @block with
    | inl closedNet => cases net.symm.trans closedNet
    | inr empty =>
      have zero : held y = 0 :=
        (congrArg (· + y.wire) empty.1).trans ((zeroAdd _).trans empty.2)
      exact ((Nat.add_zero _).symm.trans
        (congrArg (crossings es + ·) zero.symm)).trans (ends run)
  · intro same
    exact certified run data same

/-- Crossings counted first, at any time, even before the seal (at `x`);
    emissions read later, after the data seal (at `y`). Equal counts close
    the outlet at the second reading. -/
theorem crossedFirst (r1 : Path start es x) (r2 : Path x fs y)
    (data : y.dataSealed = true) (same : crossings es = y.sent) :
    Blocks y .cross := by
  have total := ends (pathAppend r1 r2)
  have split : crossings es + (crossings fs + held y) = crossings es :=
    ((Nat.add_assoc _ _ _).symm.trans
      ((congrArg (· + held y) (crossingsAppend es fs).symm).trans total)).trans
      same.symm
  have rest : crossings fs + held y = 0 :=
    cancel ((Nat.add_comm (crossings fs + held y) (crossings es)).trans split)
  have zero : held y = 0 :=
    Nat.eq_zero_of_add_eq_zero_right
      ((Nat.add_comm (held y) (crossings fs)).trans rest)
  exact @closed y data (heldZero zero).1 (heldZero zero).2

/-- Emissions read first, after the data seal (at `x`); crossings counted
    later (at `y`). Equal counts close the outlet at the second reading. -/
theorem emittedFirst (r1 : Path start es x) (r2 : Path x fs y)
    (data : x.dataSealed = true) (same : crossings (es ++ fs) = x.sent) :
    Blocks y .cross :=
  certified (pathAppend r1 r2) (frozen r2 data).1
    (same.trans (frozen r2 data).2.symm)

/-- Emissions read before the data seal prove nothing: at the start both
    counts are zero and a reply can still cross. -/
theorem tooEarly :
    crossings ([] : List Event) = start.sent ∧ ¬ Blocks start .cross :=
  ⟨rfl, fun h =>
    h (.next .prepare (.next .emit (.next .flush (.next .cross .done))))
      (.tail _ (.tail _ (.tail _ (.head []))))⟩

#print axioms ends
#print axioms certified
#print axioms exactEnds
#print axioms crossedFirst
#print axioms emittedFirst
#print axioms tooEarly
end OutletEnds
