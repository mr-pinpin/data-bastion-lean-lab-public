/- A fixed batch before the cut. Edge (i,j) is a pending attempt.
   x i and y j say the corresponding admission and scope have held
   continuously. Any combination may occur, even if all are allowed now.
   One simultaneous message per source, exact answer, no side information.
   Predicates describe sets extensionally. No computational cost model. -/
namespace Survivors

variable {L R A B : Type} (g : L → R → Prop)

def keep (x : L → Prop) (y : R → Prop) (i : L) (j : R) :=
  g i j ∧ x i ∧ y j

def anyLive (x : L → Prop) (y : R → Prop) :=
  ∃ i j, keep g x y i j

def rightNeighbors (x : L → Prop) (j : R) := ∃ i, x i ∧ g i j
def leftNeighbors (y : R → Prop) (i : L) := ∃ j, y j ∧ g i j

/-- Decode only from the two unions of neighborhoods. Checking for
    any edge between those unions instead would be unsound. -/
def decode (u : R → Prop) (v : L → Prop) :=
  ∃ i, v i ∧ ∀ j, g i j → u j

theorem summary (x : L → Prop) (y : R → Prop) :
    decode g (rightNeighbors g x) (leftNeighbors g y) ↔ anyLive g x y := by
  constructor
  · rintro ⟨i, ⟨j, hj, e⟩, all⟩
    obtain ⟨k, hk, ek⟩ := all j e
    exact ⟨k, j, ek, hk, hj⟩
  · rintro ⟨i, j, e, hi, hj⟩
    exact ⟨i, ⟨j, hj, e⟩, fun _ h => ⟨i, hi, h⟩⟩

theorem singletonRight (x : L → Prop) (j : R) :
    anyLive g x (fun k => k = j) ↔ rightNeighbors g x j := by
  constructor
  · rintro ⟨i, _, e, hi, rfl⟩
    exact ⟨i, hi, e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, j, e, hi, rfl⟩

theorem singletonLeft (i : L) (y : R → Prop) :
    anyLive g (fun k => k = i) y ↔ leftNeighbors g y i := by
  constructor
  · rintro ⟨_, j, e, rfl, hj⟩
    exact ⟨j, hj, e⟩
  · rintro ⟨j, hj, e⟩
    exact ⟨i, j, e, rfl, hj⟩

variable (a : (L → Prop) → A) (b : (R → Prop) → B)

/-- Every exact independent encoding must recover each neighbor bit.
    Both messages suffice by summary. -/
theorem necessary (d : A → B → Prop)
    (ok : ∀ x y, d (a x) (b y) ↔ anyLive g x y) :
    (∀ x x', a x = a x' → ∀ j, rightNeighbors g x j ↔ rightNeighbors g x' j) ∧
    (∀ y y', b y = b y' → ∀ i, leftNeighbors g y i ↔ leftNeighbors g y' i) := by
  constructor
  · intro x x' h j
    have test (w : L → Prop) := (ok w (fun k => k = j)).trans (singletonRight g w j)
    apply (test x).symm.trans
    rw [h]
    exact test x'
  · intro y y' h i
    have test (w : R → Prop) := (ok (fun k => k = i) w).trans (singletonLeft g i w)
    apply (test y).symm.trans
    rw [h]
    exact test y'

/-- For all decisions, with no isolated endpoints, distinguish every bit. -/
theorem full (left : ∀ i, ∃ j, g i j) (right : ∀ j, ∃ i, g i j)
    (d : A → B → L → R → Prop)
    (ok : ∀ x y i j, d (a x) (b y) i j ↔ keep g x y i j) :
    (∀ x x', a x = a x' → ∀ i, x i ↔ x' i) ∧
    (∀ y y', b y = b y' → ∀ j, y j ↔ y' j) := by
  constructor
  · intro x x' h i
    obtain ⟨j, e⟩ := left i
    have bit (w : L → Prop) : d (a w) (b (fun _ => True)) i j ↔ w i :=
      (ok w _ i j).trans ⟨fun v => v.2.1, fun p => ⟨e, p, trivial⟩⟩
    exact (bit x).symm.trans (h.symm ▸ bit x' : d (a x) (b (fun _ => True)) i j ↔ x' i)
  · intro y y' h j
    obtain ⟨i, e⟩ := right j
    have bit (w : R → Prop) : d (a (fun _ => True)) (b w) i j ↔ w j :=
      (ok _ w i j).trans ⟨fun v => v.2.2, fun p => ⟨e, trivial, p⟩⟩
    exact (bit y).symm.trans (h.symm ▸ bit y' : d (a (fun _ => True)) (b y) i j ↔ y' j)

/-- With all pairings, two nonemptiness flags decide existence. -/
theorem complete (x : L → Prop) (y : R → Prop) :
    anyLive (fun _ _ => True) x y ↔ (∃ i, x i) ∧ (∃ j, y j) := by
  constructor
  · rintro ⟨i, j, _, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, trivial, hi, hj⟩

variable {I : Type} (p : (I → Prop) → A) (q : (I → Prop) → B)

/-- With disjoint pairs even the yes/no question costs every bit. -/
theorem disjoint (d : A → B → Prop)
    (ok : ∀ x y, d (p x) (q y) ↔ anyLive Eq x y) :
    (∀ x x', p x = p x' → ∀ i, x i ↔ x' i) ∧
    (∀ y y', q y = q y' → ∀ i, y i ↔ y' i) := by
  obtain ⟨u, v⟩ := necessary Eq p q d ok
  have l (x : I → Prop) (i : I) : rightNeighbors Eq x i ↔ x i := by
    constructor
    · rintro ⟨_, h, rfl⟩
      exact h
    · exact fun h => ⟨i, h, rfl⟩
  have r (y : I → Prop) (i : I) : leftNeighbors Eq y i ↔ y i := by
    constructor
    · rintro ⟨_, h, rfl⟩
      exact h
    · exact fun h => ⟨i, h, rfl⟩
  exact ⟨fun x z h i => (l x i).symm.trans ((u x z h i).trans (l z i)),
         fun y z h i => (r y i).symm.trans ((v y z h i).trans (r z i))⟩

theorem jointPlan (encode : (I → Prop) → (I → Prop) → A)
    (d : A → I → Prop)
    (ok : ∀ x y i, d (encode x y) i ↔ keep Eq x y i i)
    (x z : I → Prop) (same : encode x x = encode z z) (i : I) : x i ↔ z i := by
  have bit (w : I → Prop) : d (encode w w) i ↔ w i :=
    (ok w w i).trans ⟨fun v => v.2.1, fun h => ⟨rfl, h, h⟩⟩
  apply (bit x).symm.trans
  rw [same]
  exact bit z

/-- Seeing any edge between the two neighborhoods can be a false
    positive. Only the pair (false,false) is absent from this batch. -/
theorem falseBridge :
    ∃ (e : Bool → Bool → Prop) (x y : Bool → Prop) (i j : Bool),
      leftNeighbors e y i ∧ rightNeighbors e x j ∧ e i j ∧ ¬ anyLive e x y := by
  refine ⟨fun i j => i = true ∨ j = true, fun i => i = false,
    fun j => j = false, true, true, ⟨false, rfl, .inl rfl⟩,
    ⟨false, rfl, .inr rfl⟩, .inl rfl, ?_⟩
  rintro ⟨_, _, h, rfl, rfl⟩
  cases h <;> contradiction

/-- A single observer who sees both inputs can send just a Boolean
    for nonemptiness when that predicate is decidable. -/
theorem jointFlag (x : L → Prop) (y : R → Prop) [Decidable (anyLive g x y)] :
    decide (anyLive g x y) = true ↔ anyLive g x y :=
  ⟨of_decide_eq_true, decide_eq_true⟩

end Survivors
