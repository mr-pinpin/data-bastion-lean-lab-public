/- A serial history for one stable action key. Each Boolean says whether
   this attempt was allowed. A successful first effect atomically records
   its receipt. Losing a reply cannot reset that record. -/
namespace Receipts

def effects (recorded : Bool) : List Bool → Nat
  | [] => 0
  | allowed :: rest =>
    if recorded then effects true rest
    else if allowed then (effects true rest).succ
    else effects false rest

theorem atMostOnce :
    ∀ (attempts : List Bool) (recorded : Bool),
      effects recorded attempts ≤ (if recorded then 0 else 1) := by
  intro attempts
  induction attempts with
  | nil => exact fun _ => Nat.zero_le _
  | cons allowed rest ih =>
    intro recorded
    cases recorded with
    | true => exact ih true
    | false =>
      cases allowed with
      | false => exact ih false
      | true => exact Nat.succ_le_succ (ih true)

end Receipts
