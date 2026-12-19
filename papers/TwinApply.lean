import Twin
import DelayedApply

/- A message may stage a call. Only VersionedApply.commit is definitive here.
   A stable interpretation maps each original call to one Twin permission.
   The authenticated channel peer is the author, never an implicit relay. -/
namespace TwinApply
open VersionedApply

variable {R P : Type} [DecidableEq R] [DecidableEq P]

def view (base : Snapshot) (D : Twin.Decision Nat R P) (cfg : Twin.Config R P)
    (state : Twin.State Nat R P) (perm : Call → P) : Snapshot :=
  {base with policy := fun q => D cfg.rules state.member ⟨q.node, perm q⟩}

variable {D : Twin.Decision Nat R P} {cfg : Twin.Config R P}
    {s t : Snapshot} {now : Twin.State Nat R P} {perm : Call → P}
    {pending : DelayedApply.Scope} {q : Call} {peer : Nat} {a : Answer}

/-- Every accepted call has a current permit role and no current forbid.
    No statement that the destination has obtained the current state. -/
theorem currentRole (c : Twin.CedarLike D)
    (keep : DelayedApply.Preserves pending s (view t D cfg now perm))
    (m : pending q) (h : commit s (view t D cfg now perm) peer q a = true) :
    peer = q.node ∧
    (∃ x, x ∈ cfg.rules ∧ x.effect = .permit ∧
       now.member q.node x.role = true ∧ x.perm = perm q) ∧
    (∀ y, y ∈ cfg.rules → y.effect = .forbid →
       Twin.sat now.member ⟨q.node, perm q⟩ y = false) := by
  obtain ⟨ident, yes⟩ := DelayedApply.atEffect
    (final := fun b => D cfg.rules now.member ⟨b.node, perm b⟩ = true)
    keep (fun _ _ e => e.2.2.2.2) m h
  exact ⟨ident, Twin.byRole c yes, Twin.notForbidden c yes⟩

private def write : Call := ⟨0, 1, 7, 8, 4, 9, 5, 3⟩
private def base : Snapshot := ⟨10, 3, fun _ => true, fun _ => true, fun _ => false⟩
private def rules : Twin.Config Nat Nat := {Twin.openOnly 1 7 with check := .perMessage}
private def checked : Twin.State Nat Nat Nat :=
  Twin.run Twin.ref rules (Twin.init Twin.none0) [.assign 0 1, .open 0, .send 7]
private def removed := Twin.step Twin.ref rules checked (.revoke 0 1)
private def start := view base Twin.ref rules checked Call.method
private def finish := view base Twin.ref rules removed Call.method

/-- A genuinely fresh message stages an operation which a stale revision
    still accepts after role loss. Changing the revision prevents this. -/
theorem staged :
    checked.log = [⟨0,7,false⟩] ∧
    start.policy write = true ∧ finish.policy write = false ∧
    commit start start 0 write (expected start write) = true ∧
    commit start finish 0 write (expected start write) = true ∧
    commit start {finish with rev := 11} 0 write (expected start write) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end TwinApply
