/- Team hypothesis, one retired generation, one output path with three
   places: replies prepared by the control, replies handed to a transport
   buffer that nobody can read, and replies on the wire before the external
   boundary. Counts forget payload and order. Each seal is effective and
   permanent. Emission checks the data seal. `sent` and `flushed` are
   running totals kept where a reply enters and leaves the buffer.
   No receipt, acknowledgement or clock. -/
namespace HiddenStage

structure State where
  dataSealed : Bool
  networkSealed : Bool
  prepared : Nat
  buffered : Nat
  wire : Nat
  sent : Nat
  flushed : Nat

inductive Event where
  | prepare | drop | emit | flush | cross | sealData | sealNetwork | wait

inductive Step : State → Event → State → Prop where
  | prepare : Step ⟨false,n,p,b,w,s,f⟩ .prepare ⟨false,n,p+1,b,w,s,f⟩
  | drop : Step ⟨d,n,p+1,b,w,s,f⟩ .drop ⟨d,n,p,b,w,s,f⟩
  | emit : Step ⟨false,n,p+1,b,w,s,f⟩ .emit ⟨false,n,p,b+1,w,s+1,f⟩
  | flush : Step ⟨d,n,p,b+1,w,s,f⟩ .flush ⟨d,n,p,b,w+1,s,f+1⟩
  | cross : Step ⟨d,false,p,b,w+1,s,f⟩ .cross ⟨d,false,p,b,w,s,f⟩
  | sealData : Step ⟨d,n,p,b,w,s,f⟩ .sealData ⟨true,n,p,b,w,s,f⟩
  | sealNetwork : Step ⟨d,n,p,b,w,s,f⟩ .sealNetwork ⟨d,true,p,b,w,s,f⟩
  | wait : Step x .wait x

inductive Path : State → List Event → State → Prop where
  | done : Path x [] x
  | next : Step x e y → Path y es z → Path x (e :: es) z

def Blocks (x : State) (e : Event) : Prop :=
  ∀ {events finish}, Path x events finish → e ∉ events

variable {x y z : State} {e : Event} {es fs : List Event}

theorem persists (path : Path x es y) (block : Blocks x e) : Blocks y e := by
  induction path with
  | done => exact block
  | next step _ ih =>
    apply ih
    intro ev finish suffix mem
    exact block (.next step suffix) (.tail _ mem)

theorem boundary (net : x.networkSealed = true) : Blocks x .cross := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    intro mem
    cases mem with
    | head => cases step; cases net
    | tail _ rest =>
      apply ih _ rest
      cases step <;> first | exact net | rfl

/-- With the data sealed, nothing buffered and nothing on the wire, no
    reply can cross later, whatever is still prepared. -/
theorem closed (data : x.dataSealed = true) (buf : x.buffered = 0)
    (wire : x.wire = 0) : Blocks x .cross := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flush => cases buf
    | cross => cases wire
    | sealData =>
      intro m
      cases m with
      | tail _ t => exact ih rfl buf wire t
    | drop | sealNetwork | wait =>
      intro m
      cases m with
      | tail _ t => exact ih data buf wire t

/-- Exact condition after the data seal: a barrier after the buffer, or an
    empty buffer and an empty wire. The check at emission is not enough. -/
theorem exactRoute (data : x.dataSealed = true) :
    Blocks x .cross ↔
    x.networkSealed = true ∨ (x.buffered = 0 ∧ x.wire = 0) := by
  constructor
  · intro h
    obtain ⟨d,n,p,b,w,s,f⟩ := x
    cases n with
    | true => exact .inl rfl
    | false =>
      cases w with
      | succ w => exact False.elim (h (.next .cross .done) (.head []))
      | zero =>
        cases b with
        | zero => exact .inr ⟨rfl, rfl⟩
        | succ b =>
          exact False.elim
            (h (.next .flush (.next .cross .done)) (.tail _ (.head [])))
  · intro h
    rcases h with net | ⟨buf, wire⟩
    · exact boundary net
    · exact closed data buf wire

/-- What a supervisor reads when it can see the two seals, the prepared
    replies and the wire, but not the buffer. -/
def lengths (x : State) := (x.dataSealed, x.networkSealed, x.prepared, x.wire)

def start : State := ⟨false,false,0,0,0,0,0⟩
def lost : State := ⟨true,false,0,1,0,1,0⟩
def clean : State := ⟨true,false,0,0,0,0,0⟩

theorem lostOpen : ¬ Blocks lost .cross :=
  fun h => h (.next .flush (.next .cross .done)) (.tail _ (.head []))

/-- Two histories whose readable lengths agree at every step. One reply is
    dropped in the first and sits in the buffer in the second. -/
theorem blind :
    Path start [.prepare,.drop,.sealData] clean ∧
    Path start [.prepare,.emit,.sealData] lost ∧
    lengths (⟨false,false,0,0,0,0,0⟩ : State) = lengths ⟨false,false,0,1,0,1,0⟩ ∧
    lengths clean = lengths lost ∧
    Blocks clean .cross ∧ ¬ Blocks lost .cross :=
  ⟨.next .prepare (.next .drop (.next .sealData .done)),
   .next .prepare (.next .emit (.next .sealData .done)),
   rfl, rfl, closed rfl rfl rfl, lostOpen⟩

/-- No test on the readable lengths decides closure, even on sealed data. -/
theorem noLengthTest (test : Bool × Bool × Nat × Nat → Bool) :
    ¬ ∀ x : State, x.dataSealed = true →
      (test (lengths x) = true ↔ Blocks x .cross) := by
  intro h
  have yes : test (lengths clean) = true := (h clean rfl).mpr (closed rfl rfl rfl)
  exact lostOpen ((h lost rfl).mp yes)

/- Small facts about addition, proved here so that nothing below leans on
   a library lemma that uses an axiom. -/
theorem succAdd : ∀ n m : Nat, Nat.succ n + m = Nat.succ (n + m)
  | _, 0 => rfl
  | n, m+1 => congrArg Nat.succ (succAdd n m)

theorem zeroAdd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (zeroAdd n)

theorem cancel : ∀ {b f : Nat}, b + f = f → b = 0
  | _, 0, h => h
  | _, _+1, h => cancel (Nat.succ.inj h)

theorem leCancel : ∀ {b f : Nat}, b + f ≤ f → b = 0
  | _, 0, h => Nat.eq_zero_of_le_zero h
  | _, _+1, h => leCancel (Nat.le_of_succ_le_succ h)

/-- The two totals account for the buffer. -/
def Inv (x : State) : Prop := x.sent = x.buffered + x.flushed

theorem invStep (step : Step x e y) (inv : Inv x) : Inv y := by
  cases step with
  | emit => exact (congrArg Nat.succ inv).trans (succAdd _ _).symm
  | flush => exact inv.trans (succAdd _ _)
  | prepare | drop | cross | sealData | sealNetwork | wait => exact inv

theorem invPath (path : Path x es y) (inv : Inv x) : Inv y := by
  induction path with
  | done => exact inv
  | next step _ ih => exact ih (invStep step inv)

/-- After the data seal the sent total no longer moves. -/
theorem frozen (path : Path x es y) (data : x.dataSealed = true) :
    y.dataSealed = true ∧ y.sent = x.sent := by
  induction path with
  | done => exact ⟨data, rfl⟩
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | sealData => exact ih rfl
    | drop | flush | cross | sealNetwork | wait => exact ih data

/-- The flushed total never goes back, and while it stands still the wire
    cannot grow. -/
theorem flow (path : Path x es y) :
    x.flushed ≤ y.flushed ∧ (y.flushed = x.flushed → y.wire ≤ x.wire) := by
  induction path with
  | done => exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | next step _ ih =>
    cases step with
    | flush =>
      refine ⟨Nat.le_trans (Nat.le_succ _) ih.1, fun same => ?_⟩
      exact False.elim (Nat.not_succ_le_self _ (same ▸ ih.1))
    | cross => exact ⟨ih.1, fun same => Nat.le_trans (ih.2 same) (Nat.le_succ _)⟩
    | prepare | drop | emit | sealData | sealNetwork | wait => exact ih

theorem emptyBuffer (inv : Inv x) (same : x.sent = x.flushed) :
    x.buffered = 0 :=
  cancel (inv.symm.trans same)

/-- Totals read in the direction of travel: the sent total after the data
    seal, then the flushed total and the wire. -/
theorem forward (data : x.dataSealed = true) (inv : Inv x)
    (between : Path x es y) (same : y.flushed = x.sent) (wire : y.wire = 0)
    (delay : Path y fs z) : Blocks z .cross := by
  have sealedY := frozen between data
  have buf : y.buffered = 0 :=
    emptyBuffer (invPath between inv) (sealedY.2.trans same.symm)
  have block : Blocks y .cross := @closed y sealedY.1 buf wire
  exact @persists y z .cross fs delay @block

/-- Totals read against the direction of travel: the flushed total and the
    wire at any time, then the sent total after the data seal. -/
theorem backward (inv : Inv x) (wire : x.wire = 0) (between : Path x es y)
    (data : y.dataSealed = true) (same : y.sent = x.flushed) :
    Blocks y .cross := by
  have invY : y.buffered + y.flushed = x.flushed :=
    (invPath between inv).symm.trans same
  have mono := flow between
  have le : y.buffered + y.flushed ≤ y.flushed := invY ▸ mono.1
  have buf : y.buffered = 0 := leCancel le
  have still : y.flushed = x.flushed :=
    (zeroAdd _).symm.trans ((congrArg (· + y.flushed) buf).symm.trans invY)
  have w : y.wire = 0 := Nat.eq_zero_of_le_zero (wire ▸ mono.2 still)
  exact @closed y data buf w

/-- The sent total must be read after the data seal. Read before it, equal
    totals and an empty wire still leave a reply in the buffer. -/
theorem tooEarly :
    Inv start ∧ start.sent = 0 ∧
    Path start [.prepare,.emit,.sealData] lost ∧
    lost.flushed = start.sent ∧ lost.wire = 0 ∧ ¬ Blocks lost .cross :=
  ⟨rfl, rfl, .next .prepare (.next .emit (.next .sealData .done)),
   rfl, rfl, lostOpen⟩

#print axioms succAdd
#print axioms zeroAdd
#print axioms cancel
#print axioms leCancel
#print axioms invPath
#print axioms frozen
#print axioms flow
#print axioms persists
#print axioms closed
#print axioms exactRoute
#print axioms blind
#print axioms noLengthTest
#print axioms forward
#print axioms backward
#print axioms tooEarly
end HiddenStage
