import HiddenStage

/- Three separate samples, one per observable. S reads sent after sealing
   data, F reads flushed, W reads the wire. The three sample points may
   coincide. Their declared order must be safe for every allowed delay. -/
namespace OutletOrder
open HiddenStage

inductive Order where
  | SFW | FSW | FWS | SWF | WSF | WFS

def Report (s f w : State) : Prop :=
  s.dataSealed = true ∧ s.sent = f.flushed ∧ w.wire = 0

def Matches (o : Order) (x y z : State) : Prop :=
  match o with
  | .SFW => Report x y z
  | .FSW => Report y x z
  | .FWS => Report z x y
  | .SWF => Report x z y
  | .WSF => Report y z x
  | .WFS => Report z y x

def Reliable (o : Order) : Prop :=
  ∀ {x y z : State} {es fs : List Event},
    Inv x → Path x es y → Path y fs z → Matches o x y z → Blocks z .cross

def flushBeforeWire : Order → Bool
  | .SFW | .FSW | .FWS => true
  | .SWF | .WSF | .WFS => false

variable {x y z : State} {es fs : List Event}

/-- A later flushed count cannot exceed the total that entered by then. -/
theorem saturated (inv : Inv x) (path : Path x es y)
    (eq : y.sent = x.flushed) : y.flushed = x.flushed := by
  have balance : y.buffered + y.flushed = x.flushed :=
    (invPath path inv).symm.trans eq
  have le : y.buffered + y.flushed ≤ y.flushed := balance ▸ (flow path).1
  have zero := leCancel le
  exact (zeroAdd _).symm.trans ((congrArg (· + y.flushed) zero).symm.trans balance)

theorem afterBoth (inv : Inv x) (sealedData : x.dataSealed = true)
    (eq : x.sent = x.flushed) (p : Path x es y) (wire : y.wire = 0) :
    Blocks y .cross := by
  have f := frozen p sealedData
  have same := saturated inv p (f.2.trans eq)
  exact @closed y f.1 (emptyBuffer (invPath p inv) ((f.2.trans eq).trans same.symm)) wire

theorem positive (o : Order) (ok : flushBeforeWire o = true) : Reliable o := by
  intro x y z es fs inv p q obs
  cases o with
  | SFW =>
    obtain ⟨sealedData,eq,wire⟩ := obs
    have f := frozen p sealedData
    exact @afterBoth y z fs (invPath p inv) f.1 (f.2.trans eq) q wire
  | FSW =>
    obtain ⟨sealedData,eq,wire⟩ := obs
    exact @afterBoth y z fs (invPath p inv) sealedData (eq.trans (saturated inv p eq).symm) q wire
  | FWS =>
    obtain ⟨sealedData,eq,wire⟩ := obs
    have balance := (invPath q (invPath p inv)).symm.trans eq
    have mono := Nat.le_trans (flow p).1 (flow q).1
    have le : z.buffered + z.flushed ≤ z.flushed := balance ▸ mono
    have zero := leCancel le
    have last : z.flushed = x.flushed :=
      (zeroAdd _).symm.trans ((congrArg (· + z.flushed) zero).symm.trans balance)
    have same : y.flushed = x.flushed :=
      Nat.le_antisymm (Nat.le_trans (flow q).1 (Nat.le_of_eq last)) (flow p).1
    exact @backward y z fs (invPath p inv) wire q sealedData (eq.trans same.symm)
  | SWF | WSF | WFS => cases ok

def onWire : State := ⟨true,false,0,0,1,1,1⟩

theorem witness :
    Path start [.prepare,.emit,.sealData] lost ∧
    Path lost [.flush] onWire ∧ Step onWire .cross ⟨true,false,0,0,0,1,1⟩ :=
  ⟨tooEarly.2.2.1, .next .flush .done, .cross⟩

theorem negative (o : Order) (early : flushBeforeWire o = false) : ¬ Reliable o := by
  intro h
  have inv : Inv lost := rfl
  have p := witness.2.1
  have bad : ¬ Blocks onWire .cross := fun b => b (.next witness.2.2 .done) (.head [])
  cases o with
  | SWF => exact bad (h inv .done p ⟨rfl,rfl,rfl⟩)
  | WSF => exact bad (h inv .done p ⟨rfl,rfl,rfl⟩)
  | WFS => exact bad (h inv p .done ⟨rfl,rfl,rfl⟩)
  | SFW | FSW | FWS => cases early

theorem exact (o : Order) : Reliable o ↔ flushBeforeWire o = true := by
  constructor
  · intro good
    cases h : flushBeforeWire o with
    | true => rfl
    | false => exact False.elim (negative o h good)
  · exact positive o

#print axioms saturated
#print axioms afterBoth
#print axioms positive
#print axioms witness
#print axioms negative
#print axioms exact
end OutletOrder
