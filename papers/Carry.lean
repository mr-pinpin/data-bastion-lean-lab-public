import Allowance

namespace Carry
open Allowance

private theorem dropRight {x y z : Nat} (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

/-- Immediately after a renewal and before the next one, previously
    reserved work can still be saved, in addition to the new allowance. -/
theorem interval {B c : Nat} {s t : State}
    (start : s.left = B) (r : Reach B c s t) (same : t.renewals = s.renewals) :
    t.effects ≤ s.effects + s.pending + B := by
  have h := between r
  rw [same, start] at h
  have h' := dropRight h
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h'

/-- One slot. The first allowance is fully reserved before the second
    renewal. Both saves occur strictly between the second and third. -/
theorem twoSaves :
    ∃ s t u : State, Reach 1 1 init s ∧ s.renewals = 2 ∧ s.left = 1 ∧
      s.pending = 1 ∧ s.effects = 0 ∧ Reach 1 1 s t ∧ t.renewals = s.renewals ∧
      t.effects = 2 ∧ Step 1 1 t u ∧ u.renewals = 3 := by
  let first : State := ⟨1,0,1,0,false,0⟩
  let held : State := ⟨0,1,1,0,false,0⟩
  let s : State := ⟨1,1,2,0,false,0⟩
  let one : State := ⟨1,0,2,1,false,0⟩
  let next : State := ⟨0,1,2,1,false,0⟩
  let t : State := ⟨0,0,2,2,false,0⟩
  let u : State := ⟨1,0,3,2,false,0⟩
  have r1 : Reach 1 1 init first := .step .refl (.renew rfl)
  have r2 : Reach 1 1 init held := .step r1 (.reserve (l := 0) rfl rfl (Nat.lt_succ_self 0))
  have r3 : Reach 1 1 init s := .step r2 (.renew rfl)
  have r4 : Reach 1 1 s one := .step .refl (.persistEarly (p := 0) rfl rfl)
  have r5 : Reach 1 1 s next := .step r4 (.reserve (l := 0) rfl rfl (Nat.lt_succ_self 0))
  have r6 : Reach 1 1 s t := .step r5 (.persistEarly (p := 0) rfl rfl)
  exact ⟨s,t,u,r3,rfl,rfl,rfl,rfl,r6,rfl,rfl,.renew rfl,rfl⟩

end Carry
