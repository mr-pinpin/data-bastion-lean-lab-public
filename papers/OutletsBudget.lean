import Outlets

/- Team hypothesis. Counts the replies that cross each external boundary
   along a run of `Outlets`: one retired generation, one buffer nobody can
   read, two wires A and B. Adds no state and no step. -/
namespace OutletsBudget
open Outlets

def crossedA : List Event → Nat
  | [] => 0
  | .crossA :: es => crossedA es + 1
  | _ :: es => crossedA es

def crossedB : List Event → Nat
  | [] => 0
  | .crossB :: es => crossedB es + 1
  | _ :: es => crossedB es

/-- Replies past the control and not yet outside, on either wire. -/
def inside (x : State) : Nat := x.buffered + x.wireA + x.wireB

/-- Replies that can still reach wire A's boundary. -/
def sideA (x : State) : Nat := x.buffered + x.wireA

variable {x y : State} {es : List Event}

theorem succAdd3 (a b c : Nat) : (a + 1) + b + c = (a + b + c) + 1 :=
  (congrArg (· + c) (succAdd a b)).trans (succAdd (a + b) c)

theorem addSucc3 (a b c : Nat) : a + (b + 1) + c = (a + b + c) + 1 :=
  succAdd (a + b) c

theorem moveA (q u v : Nat) : q + (u + 1) + v = (q + 1) + u + v :=
  congrArg (· + v) (succAdd q u).symm

theorem moveB (q u v : Nat) : q + u + (v + 1) = (q + 1) + u + v :=
  (succAdd3 q u v).symm

theorem swapR (a b c : Nat) : a + b + c = a + c + b :=
  (Nat.add_assoc a b c).trans
    ((congrArg (a + ·) (Nat.add_comm b c)).trans (Nat.add_assoc a c b).symm)

/-- After the data seal nothing is added: what crosses either boundary
    later plus what is still inside equals what was inside at the seal. -/
theorem conserved (path : Path x es y) (data : x.dataSealed = true) :
    crossedA es + crossedB es + inside y = inside x := by
  induction path with
  | done => exact zeroAdd _
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flushA => exact (ih data).trans (moveA _ _ _)
    | flushB => exact (ih data).trans (moveB _ _ _)
    | crossA =>
      exact (succAdd3 _ _ _).trans
        ((congrArg Nat.succ (ih data)).trans (succAdd _ _).symm)
    | crossB => exact (addSucc3 _ _ _).trans (congrArg Nat.succ (ih data))
    | sealData => exact ih rfl
    | drop | sealA | sealB | wait => exact ih data

/-- One budget for the whole outlet. -/
theorem budget (path : Path x es y) (data : x.dataSealed = true) :
    crossedA es + crossedB es ≤ inside x :=
  Nat.le.intro (conserved path data)

theorem insideTotals (inv : Inv x) :
    inside x + (x.flushedA + x.flushedB) = x.sent + (x.wireA + x.wireB) :=
  calc x.buffered + x.wireA + x.wireB + (x.flushedA + x.flushedB)
      = x.buffered + (x.wireA + x.wireB) + (x.flushedA + x.flushedB) :=
        congrArg (· + (x.flushedA + x.flushedB)) (Nat.add_assoc ..)
    _ = x.buffered + ((x.wireA + x.wireB) + (x.flushedA + x.flushedB)) :=
        Nat.add_assoc ..
    _ = x.buffered + ((x.flushedA + x.flushedB) + (x.wireA + x.wireB)) :=
        congrArg (x.buffered + ·) (Nat.add_comm ..)
    _ = x.buffered + (x.flushedA + x.flushedB) + (x.wireA + x.wireB) :=
        (Nat.add_assoc ..).symm
    _ = x.buffered + x.flushedA + x.flushedB + (x.wireA + x.wireB) :=
        congrArg (· + (x.wireA + x.wireB)) (Nat.add_assoc ..).symm
    _ = x.sent + (x.wireA + x.wireB) :=
        congrArg (· + (x.wireA + x.wireB)) inv.symm

/-- The whole-outlet budget from what can be read, all five readings at
    one moment after the data seal. -/
theorem fromTotals (path : Path x es y) (data : x.dataSealed = true)
    (inv : Inv x) :
    crossedA es + crossedB es + inside y + (x.flushedA + x.flushedB)
      = x.sent + (x.wireA + x.wireB) :=
  (congrArg (· + (x.flushedA + x.flushedB)) (conserved path data)).trans
    (insideTotals inv)

theorem drainB (v : Nat) : ∀ (sa : Bool) (p s f g : Nat), ∃ es y,
    Path ⟨true,sa,false,p,0,0,v,s,f,g⟩ es y ∧
      crossedA es = 0 ∧ crossedB es = v := by
  induction v with
  | zero => intro sa p s f g; exact ⟨[], _, .done, rfl, rfl⟩
  | succ v ih =>
    intro sa p s f g
    obtain ⟨es, y, path, ha, hb⟩ := ih sa p s f g
    exact ⟨.crossB :: es, y, .next .crossB path, ha, congrArg Nat.succ hb⟩

/-- The whole-outlet budget is reached with both boundaries open. In this
    run the whole buffer leaves by A. -/
theorem reached (q : Nat) : ∀ (u v p s f g : Nat), ∃ es y,
    Path ⟨true,false,false,p,q,u,v,s,f,g⟩ es y ∧
      crossedA es = q + u ∧ crossedB es = v := by
  induction q with
  | zero =>
    intro u
    induction u with
    | zero =>
      intro v p s f g
      obtain ⟨es, y, path, ha, hb⟩ := drainB v false p s f g
      exact ⟨es, y, path, ha, hb⟩
    | succ u ih =>
      intro v p s f g
      obtain ⟨es, y, path, ha, hb⟩ := ih v p s f g
      exact ⟨.crossA :: es, y, .next .crossA path, congrArg Nat.succ ha, hb⟩
  | succ q ihq =>
    intro u
    induction u with
    | zero =>
      intro v p s f g
      obtain ⟨es, y, path, ha, hb⟩ := ihq 0 v p s (f+1) g
      exact ⟨.flushA :: .crossA :: es, y, .next .flushA (.next .crossA path),
        (congrArg Nat.succ ha).trans (succAdd q 0).symm, hb⟩
    | succ u ih =>
      intro v p s f g
      obtain ⟨es, y, path, ha, hb⟩ := ih v p s f g
      exact ⟨.crossA :: es, y, .next .crossA path, congrArg Nat.succ ha, hb⟩

/-- A ceiling for wire A alone: the buffer plus wire A at the seal. -/
theorem ceilingA (path : Path x es y) (data : x.dataSealed = true) :
    crossedA es + sideA y ≤ sideA x := by
  induction path with
  | done => exact Nat.le_of_eq (zeroAdd _)
  | next step _ ih =>
    cases step with
    | prepare => cases data
    | emit => cases data
    | flushA => exact Nat.le_trans (ih data) (Nat.le_of_eq (succAdd _ _).symm)
    | flushB =>
      exact Nat.le_trans (ih data)
        (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (succAdd _ _).symm))
    | crossA =>
      exact Nat.le_trans (Nat.le_of_eq (succAdd _ _))
        (Nat.succ_le_succ (ih data))
    | sealData => exact ih rfl
    | drop | crossB | sealA | sealB | wait => exact ih data

/-- What A's own readings and the inlet total give is that ceiling plus
    everything that already went to B. -/
theorem slackA (inv : Inv x) :
    sideA x + x.flushedA + x.flushedB = x.sent + x.wireA :=
  ((congrArg (· + x.flushedB) (swapR x.buffered x.wireA x.flushedA)).trans
    (swapR (x.buffered + x.flushedA) x.wireA x.flushedB)).trans
    (congrArg (· + x.wireA) inv.symm)

/-- So A's own readings and the inlet total, read at one moment after the
    data seal, bound what crosses A. They need nothing from B. -/
theorem fromA (path : Path x es y) (data : x.dataSealed = true)
    (inv : Inv x) :
    crossedA es + sideA y + x.flushedA ≤ x.sent + x.wireA :=
  Nat.le_trans (Nat.add_le_add_right (ceilingA path data) x.flushedA)
    (Nat.le_trans (Nat.le_add_right _ x.flushedB) (Nat.le_of_eq (slackA inv)))

/-- The hidden buffer is shared exposure. With one reply in the buffer and
    both wires empty, it can cross A, it can cross B, and in no run do two
    replies cross. The two ceilings do not add up. -/
theorem shared :
    (∃ es y, Path Outlets.held es y ∧ crossedA es = 1) ∧
    (∃ es y, Path Outlets.held es y ∧ crossedB es = 1) ∧
    (∀ {es y}, Path Outlets.held es y → crossedA es + crossedB es ≤ 1) :=
  ⟨⟨[.flushA, .crossA], _, .next .flushA (.next .crossA .done), rfl⟩,
   ⟨[.flushB, .crossB], _, .next .flushB (.next .crossB .done), rfl⟩,
   fun path => budget path rfl⟩

#print axioms conserved
#print axioms budget
#print axioms fromTotals
#print axioms reached
#print axioms ceilingA
#print axioms slackA
#print axioms fromA
#print axioms shared
end OutletsBudget
