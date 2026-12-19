/- Team hypothesis, one retired generation. One transport buffer that
   nobody can read feeds two wires, A and B, each with its own external
   boundary. Counts forget payload and order. Seals are effective and
   permanent. Emission checks the data seal. `sent` counts replies handed
   to the buffer; `flushedA` and `flushedB` count arrivals on each wire.
   No receipt, acknowledgement or clock. -/
namespace Outlets

structure State where
  dataSealed : Bool
  sealedA : Bool
  sealedB : Bool
  prepared : Nat
  buffered : Nat
  wireA : Nat
  wireB : Nat
  sent : Nat
  flushedA : Nat
  flushedB : Nat

inductive Event where
  | prepare | drop | emit | flushA | flushB | crossA | crossB
  | sealData | sealA | sealB | wait

inductive Step : State → Event → State → Prop where
  | prepare : Step ⟨false,a,b,p,q,u,v,s,f,g⟩ .prepare ⟨false,a,b,p+1,q,u,v,s,f,g⟩
  | drop : Step ⟨d,a,b,p+1,q,u,v,s,f,g⟩ .drop ⟨d,a,b,p,q,u,v,s,f,g⟩
  | emit : Step ⟨false,a,b,p+1,q,u,v,s,f,g⟩ .emit ⟨false,a,b,p,q+1,u,v,s+1,f,g⟩
  | flushA : Step ⟨d,a,b,p,q+1,u,v,s,f,g⟩ .flushA ⟨d,a,b,p,q,u+1,v,s,f+1,g⟩
  | flushB : Step ⟨d,a,b,p,q+1,u,v,s,f,g⟩ .flushB ⟨d,a,b,p,q,u,v+1,s,f,g+1⟩
  | crossA : Step ⟨d,false,b,p,q,u+1,v,s,f,g⟩ .crossA ⟨d,false,b,p,q,u,v,s,f,g⟩
  | crossB : Step ⟨d,a,false,p,q,u,v+1,s,f,g⟩ .crossB ⟨d,a,false,p,q,u,v,s,f,g⟩
  | sealData : Step ⟨d,a,b,p,q,u,v,s,f,g⟩ .sealData ⟨true,a,b,p,q,u,v,s,f,g⟩
  | sealA : Step ⟨d,a,b,p,q,u,v,s,f,g⟩ .sealA ⟨d,true,b,p,q,u,v,s,f,g⟩
  | sealB : Step ⟨d,a,b,p,q,u,v,s,f,g⟩ .sealB ⟨d,a,true,p,q,u,v,s,f,g⟩
  | wait : Step x .wait x

inductive Path : State → List Event → State → Prop where
  | done : Path x [] x
  | next : Step x e y → Path y es z → Path x (e :: es) z

def Blocks (x : State) (e : Event) : Prop :=
  ∀ {events finish}, Path x events finish → e ∉ events

variable {x y z : State} {e : Event} {es fs : List Event}

theorem boundaryA (net : x.sealedA = true) : Blocks x .crossA := by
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

/-- Data sealed, buffer empty and wire A empty: nothing crosses A later,
    whatever wire B still holds. -/
theorem closedA (data : x.dataSealed = true) (buf : x.buffered = 0)
    (wire : x.wireA = 0) : Blocks x .crossA := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flushA => cases buf
    | flushB => cases buf
    | crossA => cases wire
    | sealData =>
      intro m
      cases m with
      | tail _ t => exact ih rfl buf wire t
    | drop | crossB | sealA | sealB | wait =>
      intro m
      cases m with
      | tail _ t => exact ih data buf wire t

theorem closedB (data : x.dataSealed = true) (buf : x.buffered = 0)
    (wire : x.wireB = 0) : Blocks x .crossB := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flushA => cases buf
    | flushB => cases buf
    | crossB => cases wire
    | sealData =>
      intro m
      cases m with
      | tail _ t => exact ih rfl buf wire t
    | drop | crossA | sealA | sealB | wait =>
      intro m
      cases m with
      | tail _ t => exact ih data buf wire t

/-- Exact condition for wire A after the data seal. The shared buffer must
    be empty even if every reply in it would have gone to B. -/
theorem exactA (data : x.dataSealed = true) :
    Blocks x .crossA ↔
    x.sealedA = true ∨ (x.buffered = 0 ∧ x.wireA = 0) := by
  constructor
  · intro h
    obtain ⟨d,a,b,p,q,u,v,s,f,g⟩ := x
    cases a with
    | true => exact .inl rfl
    | false =>
      cases u with
      | succ u => exact False.elim (h (.next .crossA .done) (.head []))
      | zero =>
        cases q with
        | zero => exact .inr ⟨rfl, rfl⟩
        | succ q =>
          exact False.elim
            (h (.next .flushA (.next .crossA .done)) (.tail _ (.head [])))
  · intro h
    rcases h with net | ⟨buf, wire⟩
    · exact boundaryA net
    · exact closedA data buf wire

/-- Everything a supervisor can read about wire A, with the sent total. -/
def viewA (x : State) :=
  (x.dataSealed, x.sealedA, x.prepared, x.wireA, x.sent, x.flushedA)

def start : State := ⟨false,false,false,0,0,0,0,0,0,0⟩
def held : State := ⟨true,false,false,0,1,0,0,1,0,0⟩
def gone : State := ⟨true,false,false,0,0,0,0,1,0,1⟩

theorem heldOpen : ¬ Blocks held .crossA :=
  fun h => h (.next .flushA (.next .crossA .done)) (.tail _ (.head []))

/-- One reply was sent. In `gone` it already left through B; in `held` it
    still sits in the buffer and can leave through A. Wire A reads the same. -/
theorem oneWireBlind :
    Path start [.prepare,.emit,.flushB,.crossB,.sealData] gone ∧
    Path start [.prepare,.emit,.sealData] held ∧
    viewA gone = viewA held ∧
    Blocks gone .crossA ∧ ¬ Blocks held .crossA :=
  ⟨.next .prepare (.next .emit (.next .flushB (.next .crossB (.next .sealData .done)))),
   .next .prepare (.next .emit (.next .sealData .done)),
   rfl, closedA rfl rfl rfl, heldOpen⟩

/-- No test on wire A's own readings and the sent total certifies wire A. -/
theorem noOneWireTest (test : Bool × Bool × Nat × Nat × Nat × Nat → Bool) :
    ¬ ∀ x : State, x.dataSealed = true →
      (test (viewA x) = true ↔ Blocks x .crossA) := by
  intro h
  have yes : test (viewA gone) = true := (h gone rfl).mpr (closedA rfl rfl rfl)
  exact heldOpen ((h held rfl).mp yes)

/- Facts about addition, proved here so that nothing below leans on a
   library lemma that uses an axiom. -/
theorem succAdd : ∀ n m : Nat, Nat.succ n + m = Nat.succ (n + m)
  | _, 0 => rfl
  | n, m+1 => congrArg Nat.succ (succAdd n m)

theorem zeroAdd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (zeroAdd n)

theorem cancel : ∀ {k n : Nat}, k + n = n → k = 0
  | _, 0, h => h
  | _, _+1, h => cancel (Nat.succ.inj h)

theorem leCancel : ∀ {k n : Nat}, k + n ≤ n → k = 0
  | _, 0, h => Nat.eq_zero_of_le_zero h
  | _, _+1, h => leCancel (Nat.le_of_succ_le_succ h)

theorem shuffle (a p b q : Nat) : (a + p) + (b + q) = (p + q) + (a + b) :=
  calc (a + p) + (b + q) = a + (p + (b + q)) := Nat.add_assoc a p (b + q)
    _ = a + ((p + b) + q) := congrArg (a + ·) (Nat.add_assoc p b q).symm
    _ = a + ((b + p) + q) := congrArg (fun t => a + (t + q)) (Nat.add_comm p b)
    _ = a + (b + (p + q)) := congrArg (a + ·) (Nat.add_assoc b p q)
    _ = (a + b) + (p + q) := (Nat.add_assoc a b (p + q)).symm
    _ = (p + q) + (a + b) := Nat.add_comm (a + b) (p + q)

/-- If two parts never exceed their totals and the totals plus a remainder
    add up to the parts, the remainder is zero and each part is complete. -/
theorem squeeze {k a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d)
    (h : k + c + d = a + b) : k = 0 ∧ c = a ∧ d = b := by
  have hk : k = 0 := by
    have eq : k + (c + d) = a + b := (Nat.add_assoc k c d).symm.trans h
    have le : k + (c + d) ≤ c + d := eq ▸ Nat.add_le_add h1 h2
    exact leCancel le
  subst hk
  have sum : c + d = a + b := (congrArg (· + d) (zeroAdd c)).symm.trans h
  obtain ⟨p, hp⟩ := Nat.le.dest h1
  obtain ⟨q, hq⟩ := Nat.le.dest h2
  have e : (a + p) + (b + q) = a + b :=
    (congrArg (· + (b + q)) hp).trans ((congrArg (c + ·) hq).trans sum)
  have pq : p + q = 0 := cancel ((shuffle a p b q).symm.trans e)
  have p0 : p = 0 := Nat.eq_zero_of_add_eq_zero_right pq
  have q0 : q = 0 :=
    Nat.eq_zero_of_add_eq_zero_right ((Nat.add_comm q p).trans pq)
  subst p0
  subst q0
  exact ⟨rfl, hp.symm, hq.symm⟩

/-- The sent total accounts for the buffer and both wires' arrivals. -/
def Inv (x : State) : Prop := x.sent = x.buffered + x.flushedA + x.flushedB

theorem invStep (step : Step x e y) (inv : Inv x) : Inv y := by
  cases step with
  | emit =>
    exact (congrArg Nat.succ inv).trans
      ((succAdd _ _).symm.trans (congrArg (· + _) (succAdd _ _).symm))
  | flushA => exact inv.trans (congrArg (· + _) (succAdd _ _))
  | flushB =>
    exact inv.trans ((congrArg (· + _) (succAdd _ _)).trans (succAdd _ _))
  | prepare | drop | crossA | crossB | sealData | sealA | sealB | wait =>
    exact inv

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
    | drop | flushA | flushB | crossA | crossB | sealA | sealB | wait =>
      exact ih data

theorem flowA (path : Path x es y) :
    x.flushedA ≤ y.flushedA ∧ (y.flushedA = x.flushedA → y.wireA ≤ x.wireA) := by
  induction path with
  | done => exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | next step _ ih =>
    cases step with
    | flushA =>
      refine ⟨Nat.le_trans (Nat.le_succ _) ih.1, fun same => ?_⟩
      exact False.elim (Nat.not_succ_le_self _ (same ▸ ih.1))
    | crossA =>
      exact ⟨ih.1, fun same => Nat.le_trans (ih.2 same) (Nat.le_succ _)⟩
    | prepare | drop | emit | flushB | crossB | sealData | sealA | sealB | wait =>
      exact ih

theorem flowB (path : Path x es y) :
    x.flushedB ≤ y.flushedB ∧ (y.flushedB = x.flushedB → y.wireB ≤ x.wireB) := by
  induction path with
  | done => exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | next step _ ih =>
    cases step with
    | flushB =>
      refine ⟨Nat.le_trans (Nat.le_succ _) ih.1, fun same => ?_⟩
      exact False.elim (Nat.not_succ_le_self _ (same ▸ ih.1))
    | crossB =>
      exact ⟨ih.1, fun same => Nat.le_trans (ih.2 same) (Nat.le_succ _)⟩
    | prepare | drop | emit | flushA | crossA | sealData | sealA | sealB | wait =>
      exact ih

/-- Wire A is read at `x`, wire B at `y`, in no particular order and at
    different times; the sent total is read at `z`, after both and after
    the data seal. If the two arrival totals add up to the sent total and
    each wire read empty, both wires are closed at `z`. -/
theorem staggered (inv : Inv x) (pa : Path x es z) (pb : Path y fs z)
    (data : z.dataSealed = true) (wa : x.wireA = 0) (wb : y.wireB = 0)
    (same : z.sent = x.flushedA + y.flushedB) :
    Blocks z .crossA ∧ Blocks z .crossB := by
  have fa := flowA pa
  have fb := flowB pb
  have sq := squeeze fa.1 fb.1 ((invPath pa inv).symm.trans same)
  have ua : z.wireA = 0 := Nat.eq_zero_of_le_zero (wa ▸ fa.2 sq.2.1)
  have ub : z.wireB = 0 := Nat.eq_zero_of_le_zero (wb ▸ fb.2 sq.2.2)
  exact ⟨@closedA z data sq.1 ua, @closedB z data sq.1 ub⟩

/-- The sent total must be read after the data seal. -/
theorem tooEarly :
    Inv start ∧ start.wireA = 0 ∧ start.wireB = 0 ∧
    Path start [.prepare,.emit,.sealData] held ∧
    start.sent = held.flushedA + held.flushedB ∧ ¬ Blocks held .crossA :=
  ⟨rfl, rfl, rfl, .next .prepare (.next .emit (.next .sealData .done)),
   rfl, heldOpen⟩

#print axioms succAdd
#print axioms zeroAdd
#print axioms cancel
#print axioms leCancel
#print axioms shuffle
#print axioms squeeze
#print axioms invPath
#print axioms frozen
#print axioms flowA
#print axioms flowB
#print axioms closedA
#print axioms closedB
#print axioms exactA
#print axioms oneWireBlind
#print axioms noOneWireTest
#print axioms staggered
#print axioms tooEarly
end Outlets
