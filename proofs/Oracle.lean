import Worker
import DomainLoss

/- Three designs: no observer, one oracle, three observers. One sensitive decision for a fixed scope. The gate authenticates
   callers, binds reports to this scope and supplies one slot per distinct
   pinned party. Its clock and exclusion record are trusted. No assumption
   that reports are correct or that failures are independent. -/
namespace Oracle
open Worker

inductive Variant where
  | A | B | C

inductive Report where
  | silent | suspect | good (issued : Nat) -- effective timestamp, including the transport charge

def Fresh (now : Nat) : Report → Prop
  | .good t => t ≤ now ∧ now < t + 2000
  | _ => False

structure Reports where
  oracle : Report
  first : Report
  second : Report
  third : Report

def Pair (t : Nat) (r : Reports) : Prop :=
  (Fresh t r.first ∧ Fresh t r.second) ∨
  (Fresh t r.first ∧ Fresh t r.third) ∨
  (Fresh t r.second ∧ Fresh t r.third)

def Veto (r : Reports) : Prop :=
  r.first = .suspect ∨ r.second = .suspect ∨ r.third = .suspect

def Required (v : Variant) (now : Nat) (r : Reports) : Prop :=
  match v with
  | .A => True
  | .B => Fresh now r.oracle
  | .C => Pair now r ∧ ¬ Veto r

/-- A temporary missing report blocks this decision. An exclusion recorded
    by the trusted control persists independently of subsequent reports. -/
structure Request where
  gate : Gate
  lease : Lease
  job : String
  item : Nat
  excluded : Bool
  signals : Signals

def baseline (x : Request) : Bool :=
  if x.excluded then false else
    allow x.gate x.lease ⟨x.job, x.item, .apply_item⟩ x.signals

def Permitted (v : Variant) (x : Request) (r : Reports) : Prop :=
  baseline x = true ∧ Required v x.gate.now r

variable {v : Variant} {x : Request} {r : Reports}

/-- Even a false clear, arbitrary heartbeat and arbitrary votes cannot
    exceed the design with no observer under the same independent gate inputs. -/
theorem ceiling (h : Permitted v x r) (other : Signals) (reports : Reports) :
    Permitted .A {x with signals := other} reports := ⟨h.1, trivial⟩

theorem visible_cut (cut : x.excluded = true) : ¬ Permitted v x r := by
  intro h
  have b := h.1
  unfold baseline at b
  rw [cut] at b
  contradiction

theorem fresh_authority (h : Permitted v x r) :
    x.gate.online = true ∧ revoked x.gate x.lease x.gate.now = false ∧
    x.gate.verified x.lease = true ∧ x.lease.worker = x.gate.caller ∧ x.lease.job = x.job ∧
    x.lease.notBefore ≤ x.gate.now ∧ x.gate.now < x.lease.expires := by
  have b := h.1
  unfold baseline at b
  split at b
  · contradiction
  · obtain ⟨online, standing⟩ := sensitive_fresh b (.inl rfl)
    obtain ⟨verified, bound, job, _, start, stop, _⟩ := action_scoped b
    exact ⟨online, standing, verified, bound, job, start, stop⟩

theorem authority_outage (offline : x.gate.online = false) : ¬ Permitted v x r := by
  intro h
  exact Bool.false_ne_true (offline.symm.trans (fresh_authority h).1)

theorem oracle_missing_or_stale (missing : ¬ Fresh x.gate.now r.oracle) :
    ¬ Permitted .B x r := fun h => missing h.2

theorem observers_insufficient (few : ¬ Pair x.gate.now r) :
    ¬ Permitted .C x r := fun h => few h.2.1

theorem suspect_veto (alert : Veto r) :
    ¬ Permitted .C x r := fun h => h.2.2 alert

theorem clear_exactly_baseline (ok : Required v x.gate.now r) :
    Permitted v x r ↔ baseline x = true := ⟨And.left, fun b => ⟨b, ok⟩⟩

/-- Only the trusted authority supplies a verified grant, policy change
    or readmission. A caller's own claim to approval is not an input. -/
inductive Caller where
  | worker | signal | oracle | observer | authority

inductive Command where
  | issue | changePolicy | readmit | exclude

def Accepted (who : Caller) (cmd : Command) (approved : Bool) : Prop :=
  (who = .authority ∧ approved = true) ∨ (cmd = .exclude ∧ who = .signal)

theorem admin_separation {who : Caller} {cmd : Command} {approved : Bool}
    (loosen : cmd ≠ .exclude) (ok : Accepted who cmd approved) :
    who = .authority ∧ approved = true :=
  ok.elim id (fun tight => False.elim (loosen tight.1))

/-- Reports can set a persistent veto. An absent or stale clear alone
    does not write such a veto. -/
def Alert (v : Variant) (r : Reports) : Prop :=
  match v with
  | .A => False
  | .B => r.oracle = .suspect
  | .C => Veto r

inductive Event where
  | observe (variant : Variant) (reports : Reports)
  | command (who : Caller) (cmd : Command) (approved : Bool)

inductive Step : Bool → Event → Bool → Prop where
  | observe {cut v r} : Alert v r → Step cut (.observe v r) true
  | quiet {cut v r} : ¬ Alert v r → Step cut (.observe v r) cut
  | command {cut who cmd approved} : Accepted who cmd approved →
      Step cut (.command who cmd approved) (match cmd with
        | .exclude => true
        | .readmit => false
        | _ => cut)

theorem veto_recorded {before after : Bool} (alert : Alert v r)
    (step : Step before (.observe v r) after) : after = true := by
  cases step with
  | observe => rfl
  | quiet h => exact False.elim (h alert)

/-- Every trace that leaves exclusion must cross this edge. -/
theorem readmission {event : Event} (step : Step true event false) :
    event = .command .authority .readmit true := by
  generalize eq : false = after at step
  cases step with
  | observe => contradiction
  | quiet => contradiction
  | @command who cmd approved ok =>
    cases cmd <;> try contradiction
    obtain ⟨caller, approval⟩ := admin_separation (by intro h; contradiction) ok
    rw [caller, approval]

/-- A faithful store makes the baseline a necessary condition for effects. -/
theorem effect_safe {V : Type} (report : V) (committed : Bool)
    (enforced : committed = true → Permitted v x r) :
    DomainLoss.Safe ⟨baseline x, committed, report⟩ :=
  DomainLoss.trusted_boundary _ (baseline x) (fun h => (enforced h).1) id

theorem examples :
    Fresh 2999 (.good 1000) ∧ ¬ Fresh 3000 (.good 1000) ∧
    ¬ Fresh 999 (.good 1000) ∧ ¬ Fresh 3000 .silent ∧
    Required .C 2999 ⟨.silent, .good 1000, .silent, .good 2999⟩ ∧
    ¬ Required .C 2999 ⟨.silent, .good 1000, .suspect, .good 2999⟩ := by
  exact ⟨⟨by decide, by decide⟩, fun h => (by decide : ¬ 3000 < 1000 + 2000) h.2,
    fun h => (by decide : ¬ 1000 ≤ 999) h.1, id,
    ⟨.inr (.inl ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩),
      by intro alert; rcases alert with a | a | a <;> contradiction⟩,
    fun h => h.2 (.inr (.inl rfl))⟩

#print axioms ceiling
#print axioms visible_cut
#print axioms fresh_authority
#print axioms authority_outage
#print axioms oracle_missing_or_stale
#print axioms observers_insufficient
#print axioms suspect_veto
#print axioms clear_exactly_baseline
#print axioms admin_separation
#print axioms veto_recorded
#print axioms readmission
#print axioms effect_safe
#print axioms examples
end Oracle
