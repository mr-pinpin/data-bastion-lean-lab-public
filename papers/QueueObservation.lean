import QueuedReply

/- Team hypothesis. One generation, one output path. Each observation is
   faithful at its sample point. Only the order of samples is assumed,
   with any finite number of steps before the supervisor acts. -/
namespace QueueObservation
open QueuedReply

variable {r : Bool} {x y z : State} {es fs : List Event} {e : Event}

def Safe (r : Bool) (x : State) : Prop :=
  Blocks r x .emit ∧ Blocks r x .cross

theorem persists (path : Path r x es y) (block : Blocks r x e) :
    Blocks r y e := by
  induction path with
  | done => exact block
  | next step _ ih =>
    apply ih
    intro ev finish suffix mem
    exact block (.next step suffix) (.tail _ mem)

/-- Reading the sealed source first rules out replenishing the second queue. -/
theorem ordered (data : x.dataSealed = true) (first : r = true ∨ x.prepared = 0)
    (between : Path r x es y) (second : y.networkSealed = true ∨ y.queued = 0)
    (delay : Path r y fs z) : Safe r z := by
  have b : Blocks r y .emit := persists between (handoff data first)
  have c : Blocks r y .cross := by
    rcases second with net | empty
    · exact boundary net
    · exact queued b empty
  exact ⟨persists delay b, persists delay c⟩

/-- The supervisor sees only these two reports, with no edge seal attested. -/
def edgeRead (x : State) := (x.dataSealed, x.queued)
def sourceRead (x : State) := x.prepared

def ReverseSuffices (r : Bool) : Prop :=
  ∀ {a b c : State} {events later : List Event},
    edgeRead a = (true,0) → Path r a events b → sourceRead b = 0 →
    Path r b later c → Safe r c

def start : State := ⟨false,false,0,0⟩
def ready : State := ⟨true,false,1,0⟩
def empty : State := ⟨true,false,0,0⟩
def pending : State := ⟨true,false,0,1⟩

/-- Identical reports and one intervening step in each history. -/
theorem indistinguishable :
    Path false start [.prepare,.sealData] ready ∧
    edgeRead ready = (true,0) ∧
    Path false ready [.discard] empty ∧ sourceRead empty = 0 ∧ Safe false empty ∧
    Path false ready [.emit] pending ∧ sourceRead pending = 0 ∧
    Step false pending .cross empty :=
  ⟨.next .prepare (.next .sealData .done), rfl,
   .next .discard .done, rfl, (exactOutput rfl).mpr ⟨.inr rfl,.inr rfl⟩,
   .next (.emit (.inl rfl)) .done, rfl, .cross⟩

theorem reverseExact : ReverseSuffices r ↔ r = true := by
  constructor
  · intro sufficesRev
    cases r with
    | true => rfl
    | false =>
      obtain ⟨_,first,_,_,_,path,last,cross⟩ := indistinguishable
      exact False.elim ((sufficesRev first path last .done).2
        (.next cross .done) (.head []))
  · intro guard a b c events later first between _ delay
    have data : a.dataSealed = true := congrArg Prod.fst first
    have zero : a.queued = 0 := congrArg Prod.snd first
    have h : Safe r b := ordered data (.inl guard) .done (.inr zero) between
    exact ⟨persists delay h.1, persists delay h.2⟩

/-- The first zero cannot predate the data seal in the unguarded case. -/
theorem tooEarly :
    sourceRead start = 0 ∧ Path false start [.prepare,.sealData] ready ∧
    edgeRead ready = (true,0) ∧ Step false ready .emit pending ∧
    Step false pending .cross empty :=
  ⟨rfl, indistinguishable.1, rfl, .emit (.inl rfl), .cross⟩

#print axioms persists
#print axioms ordered
#print axioms indistinguishable
#print axioms reverseExact
#print axioms tooEarly
end QueueObservation
