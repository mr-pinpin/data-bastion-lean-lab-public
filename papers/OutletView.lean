import Outlets

/- What can a supervisor certify on A after observing its own wire and
   the total input count after every step? The labels of hidden events
   are not reported. A wait is always possible. -/
namespace OutletView
open Outlets

theorem squeezedLoss {s b f d upper lower : Nat}
    (balance : s = b + f + d) (hi : s ≤ upper)
    (lo : lower ≤ f) (meet : upper ≤ lower) : b = 0 := by
  have le : s ≤ f := Nat.le_trans hi (Nat.le_trans meet lo)
  rw [balance] at le
  exact leCancel (Nat.le_trans (Nat.le_add_right (b + f) d) le)

theorem localCertificate {x : State} (data : x.dataSealed = true) (inv : Inv x)
    (allA : x.sent = x.flushedA) (empty : x.wireA = 0) : Blocks x .crossA := by
  have b := squeezedLoss (b := x.buffered) (f := x.flushedA) (d := x.flushedB)
    (upper := x.sent) (lower := x.flushedA) inv (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_of_eq allA)
  exact @closedA x data b empty

abbrev Reading := Bool × Bool × Nat × Nat × Nat × Nat

/-- The log is in reverse chronological order. The final reading is
    supplied separately, so a step records its initial state. -/
inductive Run : List Reading → State → Prop where
  | start : Run [] Outlets.start
  | step : Run log x → Step x e y → Run (viewA x :: log) y

variable {log : List Reading} {x y : State} {e : Event}

theorem balance (run : Run log x) : Inv x := by
  induction run with
  | start => rfl
  | step _ step ih => exact invStep step ih

/-- Keep all replies ever routed to B in the shared buffer instead. -/
def retain (x : State) : State :=
  { x with buffered := x.flushedB + x.buffered, flushedB := 0, wireB := 0 }

theorem retainStep (step : Step x e y) : ∃ f, Step (retain x) f (retain y) := by
  cases step with
  | prepare => exact ⟨_, .prepare⟩
  | drop => exact ⟨_, .drop⟩
  | emit => exact ⟨_, .emit⟩
  | flushA => exact ⟨_, .flushA⟩
  | flushB =>
    unfold retain
    dsimp only
    rw [succAdd]
    exact ⟨_, .wait⟩
  | crossA => exact ⟨_, .crossA⟩
  | crossB | wait => exact ⟨_, .wait⟩
  | sealData => exact ⟨_, .sealData⟩
  | sealA => exact ⟨_, .sealA⟩
  | sealB => exact ⟨_, .sealB⟩

theorem replay (run : Run log x) : Run log (retain x) := by
  induction run with
  | start => exact .start
  | step _ step ih =>
    obtain ⟨_, h⟩ := retainStep step
    have made := Run.step ih h
    exact made

def Enough : Reading → Prop
  | (_,a,_,w,s,f) => a = true ∨ (w = 0 ∧ s = f)

/-- Every compatible execution, including the whole log, must be safe. -/
def Certain (log : List Reading) (v : Reading) : Prop :=
  ∀ y, Run log y → viewA y = v → Blocks y .crossA

theorem exact (run : Run log x) (data : x.dataSealed = true) :
    Certain log (viewA x) ↔ Enough (viewA x) := by
  constructor
  · intro cert
    have safe := (exactA (x := retain x) data).mp (cert _ (replay run) rfl)
    rcases safe with net | ⟨empty, wire⟩
    · exact .inl net
    · have inv := balance (replay run)
      unfold Outlets.Inv at inv
      rw [empty, zeroAdd] at inv
      exact .inr ⟨wire, inv⟩
  · intro yes y ry eq
    have dy : y.dataSealed = true := (congrArg Prod.fst eq).trans data
    have ok : Enough (viewA y) := eq.symm ▸ yes
    change y.sealedA = true ∨ (y.wireA = 0 ∧ y.sent = y.flushedA) at ok
    rcases ok with net | ⟨wire, allA⟩
    · exact @boundaryA y net
    · exact @localCertificate y dy (balance ry) allA wire

#print axioms squeezedLoss
#print axioms localCertificate
#print axioms balance
#print axioms retainStep
#print axioms replay
#print axioms exact
end OutletView
