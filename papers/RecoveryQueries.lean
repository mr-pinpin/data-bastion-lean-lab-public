import ClosureView

/- The report says wait, or names a decision tree. A tree may stop early
   or branch on one receipt. The state is fixed until the plan is returned. -/
namespace RecoveryQueries
open ClosureView

variable {n q k : Nat}

inductive Key : Nat → Type
  | first {n} : Key (n+1)
  | next {n} : Key n → Key (n+1)

private def hd (bs : Bits (n+1)) : Bool :=
  Row.casesOn (motive := fun _ _ => Bool) bs false (fun b _ => b)

private def tl (bs : Bits (n+1)) : Bits n :=
  Row.casesOn (motive := fun m _ => Bits m.pred) bs .nil (fun _ t => t)

def read : {n : Nat} → Key n → Bits n → Bool
  | _, .first, bs => hd bs
  | _, .next i, bs => read i (tl bs)

inductive Tree (n : Nat) : Nat → Type
  | stop {q} : Bits n → Tree n q
  | ask {q} : Key n → Tree n q → Tree n q → Tree n (q+1)

def run : {q : Nat} → Tree n q → Bits n → Bits n
  | _, .stop bs, _ => bs
  | _, .ask i yes no, bs =>
    match read i bs with
    | true => run yes bs
    | false => run no bs

/-- Each distinct close report selects one deterministic decoder.
    A separate wait result cannot select a decoder. We allow duplicate
    trees in the list, which can only make a lower bound harder to attain. -/
def Exact (codes : List (Tree n q)) : Prop :=
  ∀ s : State n, Seen s [] → ∀ bs, plan s = some bs →
    ∃ t, t ∈ codes ∧ run t (receipt s) = bs

theorem mustWait (m : Nat) :
    ∃ s : State (m+1), Seen s [] ∧ plan s = none :=
  ⟨exampleFor none, allPlans none⟩

private theorem appendLen {α : Type} (a b : List α) :
    (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih =>
    exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private def leaves : {q : Nat} → Tree n q → List (Bits n)
  | _, .stop bs => [bs]
  | _, .ask _ a b => leaves a ++ leaves b

private theorem leafBound (t : Tree n q) : (leaves t).length ≤ 2^q := by
  induction t with
  | stop _ => exact Nat.two_pow_pos _
  | @ask m _ a b ha hb =>
    change (leaves a ++ leaves b).length ≤ 2^(m+1)
    rw [appendLen, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add ha hb

private theorem outputLeaf (t : Tree n q) (bs : Bits n) :
    run t bs ∈ leaves t := by
  induction t with
  | stop _ => exact .head _
  | ask i a b ha hb =>
    change (match read i bs with
      | true => run a bs
      | false => run b bs) ∈ leaves a ++ leaves b
    cases read i bs with
    | true => exact List.mem_append_left _ ha
    | false => exact List.mem_append_right _ hb

private def outputs : List (Tree n q) → List (Bits n)
  | [] => []
  | t :: ts => leaves t ++ outputs ts

private theorem outputBound (ts : List (Tree n q)) :
    (outputs ts).length ≤ 2^q * ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change (leaves t ++ outputs ts).length ≤ 2^q * (ts.length + 1)
    rw [appendLen, Nat.mul_succ, Nat.add_comm (2^q * ts.length)]
    exact Nat.add_le_add (leafBound t) ih

private theorem listed {t : Tree n q} {ts : List (Tree n q)} (h : t ∈ ts)
    (bs : Bits n) : run t bs ∈ outputs ts := by
  induction h with
  | head => exact List.mem_append_left _ (outputLeaf _ _)
  | tail _ _ ih => exact List.mem_append_right _ ih

private def tails (b : Bool) : List (Bits (n+1)) → List (Bits n)
  | [] => []
  | x :: xs => if hd x = b then tl x :: tails b xs else tails b xs

private theorem foundTail {b : Bool} {bs : Bits n} {xs : List (Bits (n+1))}
    (h : Row.cons b bs ∈ xs) : bs ∈ tails b xs := by
  induction h with
  | head => cases b <;> exact .head _
  | tail x _ ih =>
    change _ ∈ (if hd x = b then tl x :: _ else _)
    split
    · exact .tail _ ih
    · exact ih

private theorem splitLen (xs : List (Bits (n+1))) :
    (tails true xs).length + (tails false xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if hd x = true then tl x :: tails true xs else tails true xs).length +
      (if hd x = false then tl x :: tails false xs else tails false xs).length = _
    cases hd x
    · exact congrArg Nat.succ ih
    · exact (Nat.succ_add _ _).trans (congrArg Nat.succ ih)

private theorem allRows (xs : List (Bits n)) (cover : ∀ bs, bs ∈ xs) :
    2^n ≤ xs.length := by
  induction n with
  | zero =>
    cases xs with
    | nil => cases cover .nil
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← splitLen xs]
    exact Nat.add_le_add (ih _ fun bs => foundTail (cover (.cons true bs)))
      (ih _ fun bs => foundTail (cover (.cons false bs)))

theorem capacity {ts : List (Tree (n+1) q)} (h : Exact ts) :
    2^(n+1) ≤ 2^q * ts.length := by
  apply Nat.le_trans _ (outputBound ts)
  apply allRows
  intro bs
  obtain ⟨seen, result⟩ := allPlans (some bs)
  obtain ⟨_, i, eq⟩ := h _ seen _ result
  rw [← eq]
  exact listed i _

private theorem doubleMul (x y : Nat) : x * (y+y) = x*y + x*y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [Nat.succ_add, Nat.add_succ, Nat.mul_succ, Nat.mul_succ, ih,
      Nat.mul_succ, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm x]

private theorem powSplit (q k : Nat) : 2^(q+k) = 2^q * 2^k := by
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    change 2^(q+k+1) = 2^q * 2^(k+1)
    rw [Nat.pow_succ 2 (q+k), ih, Nat.pow_succ 2 k, Nat.mul_two, Nat.mul_two,
      doubleMul]

theorem lower (positive : 0 < q+k) {ts : List (Tree (q+k) q)} (h : Exact ts) :
    2^k + 1 ≤ ts.length + 1 := by
  have bound : 2^(q+k) ≤ 2^q * ts.length := by
    generalize q+k = m at positive ts
    cases m with
    | zero => contradiction
    | succ _ => exact capacity h
  rw [powSplit] at bound
  exact Nat.succ_le_succ (Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos q))

private def prepend (b : Bool) : {q : Nat} → Tree n q → Tree (n+1) q
  | _, .stop bs => .stop (.cons b bs)
  | _, .ask i y z => .ask (.next i) (prepend b y) (prepend b z)

private theorem runPrepend (b : Bool) (t : Tree n q) (s : Bits (n+1)) :
    run (prepend b t) s = .cons b (run t (tl s)) := by
  induction t with
  | stop _ => rfl
  | ask i y z hy hz =>
    change (match read i (tl s) with
      | true => run (prepend b y) s
      | false => run (prepend b z) s) = Row.cons b (match read i (tl s) with
      | true => run y (tl s)
      | false => run z (tl s))
    cases read i (tl s)
    · exact hz
    · exact hy

private theorem eta (s : Bits (n+1)) : Row.cons (hd s) (tl s) = s := by
  let P : (m : Nat) → Bits m → Prop
    | 0, _ => True
    | _+1, bs => Row.cons (hd bs) (tl bs) = bs
  exact Row.casesOn (motive := P) s True.intro (fun _ _ => rfl)

private def scan : (q : Nat) → Tree q q
  | 0 => .stop .nil
  | q+1 => .ask .first (prepend true (scan q)) (prepend false (scan q))

private theorem scanCorrect (bs : Bits q) : run (scan q) bs = bs := by
  induction bs with
  | nil => rfl
  | @cons m b bs ih =>
    cases b with
    | true => exact (runPrepend true (scan m) (.cons true bs)).trans (congrArg (Row.cons true) ih)
    | false => exact (runPrepend false (scan m) (.cons false bs)).trans (congrArg (Row.cons false) ih)

/-- k known leading bits select a tree. It reads the last q receipts. -/
def fixed (q : Nat) : (k : Nat) → List (Tree (q+k) q)
  | 0 => [scan q]
  | j+1 => (fixed q j).map (prepend false) ++ (fixed q j).map (prepend true)

private theorem mapped {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem size (q k : Nat) : (fixed q k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    change ((fixed q j).map (prepend false) ++ (fixed q j).map (prepend true)).length = _
    rw [appendLen, mapped, mapped, ih, Nat.pow_succ, Nat.mul_two]

private theorem mappedMember {α β : Type} {f : α → β} {x : α} {xs : List α}
    (h : x ∈ xs) : f x ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem fixedCovers (q k : Nat) (s : Bits (q+k)) :
    ∃ t, t ∈ fixed q k ∧ run t s = s := by
  induction k with
  | zero => exact ⟨scan q, .head _, scanCorrect s⟩
  | succ j ih =>
    obtain ⟨t, h, ok⟩ := ih (tl s)
    refine ⟨prepend (hd s) t, ?_, (runPrepend _ _ _).trans
      ((congrArg (Row.cons (hd s)) ok).trans (eta s))⟩
    change _ ∈ (fixed q j).map (prepend false) ++ (fixed q j).map (prepend true)
    cases hd s
    · exact List.mem_append_left _ (mappedMember h)
    · exact List.mem_append_right _ (mappedMember h)

theorem upper (q k : Nat) : Exact (fixed q k) := by
  intro s _ bs success
  unfold plan at success
  split at success
  · cases success
    exact fixedCovers q k (receipt s)
  · contradiction

theorem minimum (positive : 0 < q+k) :
    (∃ ts : List (Tree (q+k) q), Exact ts ∧ ts.length + 1 = 2^k + 1) ∧
    (∀ ts : List (Tree (q+k) q), Exact ts → 2^k + 1 ≤ ts.length + 1) :=
  ⟨⟨fixed q k, upper q k, congrArg Nat.succ (size q k)⟩, fun _ => lower positive⟩

end RecoveryQueries
