import OutletEnds

/- Independent review of OutletEnds. How many replies could remain at
   the second read, as opposed to which certificates imply silence? -/
namespace EndConditions
open HiddenStage OutletBudget OutletEnds

variable {x y : State} {es fs : List Event}

theorem inletFirstExact (p : Path start es x) (q : Path x fs y)
    (data : x.dataSealed = true) (net : y.networkSealed = false) :
    Blocks y .cross ↔ crossings (es ++ fs) = x.sent := by
  have f := frozen q data
  exact (exactEnds (pathAppend p q) f.1 net).trans
    ⟨fun eq => eq.trans f.2, fun eq => eq.trans f.2.symm⟩

/-- If crossings are read first, the apparent deficit includes
    crossings *between* the two observations. -/
theorem boundaryFirst (p : Path start es x) (q : Path x fs y) :
    crossings es + crossings fs + held y = y.sent := by
  rw [← crossingsAppend]
  exact ends (pathAppend p q)

def Possible (c s r : Nat) : Prop :=
  ∃ es fs x y, Path start es x ∧ Path x fs y ∧
    y.dataSealed = true ∧ y.networkSealed = false ∧
    crossings es = c ∧ y.sent = s ∧ held y = r

private theorem fill (n : Nat) : ∃ es,
    Path start es ⟨false,false,0,n,0,n,0⟩ ∧ crossings es = 0 := by
  induction n with
  | zero => exact ⟨[], .done, rfl⟩
  | succ n ih =>
    obtain ⟨es, p, cnt⟩ := ih
    refine ⟨_, pathAppend p (.next .prepare (.next .emit .done)), ?_⟩
    rw [crossingsAppend, cnt]
    rfl

private theorem drain (m : Nat) : ∀ r s f : Nat, ∃ es g,
    Path ⟨true,false,0,r+m,0,s,f⟩ es ⟨true,false,0,r,0,s,g⟩ ∧ crossings es = m := by
  induction m with
  | zero => intro r s f; exact ⟨[], f, .done, rfl⟩
  | succ m ih =>
    intro r s f
    obtain ⟨es,g,p,cnt⟩ := ih r s (f+1)
    exact ⟨_, g, .next .flush (.next .cross p), congrArg Nat.succ cnt⟩

/-- Every residual count in the interval is attained. Even the first
    read can be taken after the seal, with the boundary open throughout. -/
theorem spectrum (c s r : Nat) : Possible c s r ↔ c + r ≤ s := by
  constructor
  · rintro ⟨es,fs,x,y,p,q,_,_,rfl,rfl,rfl⟩
    rw [← boundaryFirst p q]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · intro h
    obtain ⟨m, eq⟩ := Nat.le.dest h
    let n := r + m + c
    have ns : n = s := by
      unfold n
      rw [Nat.add_comm (r+m) c, ← Nat.add_assoc]
      exact eq
    obtain ⟨es,p,z⟩ := fill n
    obtain ⟨a,f,pa,ca⟩ := drain c (r+m) n 0
    obtain ⟨b,g,pb,_⟩ := drain m r n f
    refine ⟨_,_,_,_, pathAppend p (.next .sealData pa), pb, rfl, rfl, ?_, ns, rfl⟩
    rw [crossingsAppend, z, zeroAdd]
    exact ca

/-- Same pair of readings, one closed execution, one still open. -/
theorem ambiguous (c d : Nat) :
    Possible c (c + (d+1)) 0 ∧ Possible c (c + (d+1)) (d+1) :=
  ⟨(spectrum _ _ _).mpr (Nat.le_add_right _ _),
   (spectrum _ _ _).mpr (Nat.le_refl _)⟩

/-- Classification of the actual state after the readings, used with
    spectrum. A positive residual always admits a later crossing. -/
theorem atSecond (data : y.dataSealed = true) (net : y.networkSealed = false) :
    Blocks y .cross ↔ held y = 0 := by
  constructor
  · intro block
    rcases (exactRoute data).mp block with sealedNet | ⟨buf, wire⟩
    · cases net.symm.trans sealedNet
    · unfold held
      rw [buf, wire]
  · intro zero
    exact @closed y data (heldZero zero).1 (heldZero zero).2

/- Alternative model after a seal with s emitted replies initially
   in transit and none yet crossed. Loss is irreversible. Copy creates
   a second physical copy of a reply of the *same* generation. -/
inductive Transit (copy : Bool) (s : Nat) : Nat → Nat → Prop where
  | initial : Transit copy s 0 s
  | cross : Transit copy s c (r+1) → Transit copy s (c+1) r
  | loss : Transit copy s c (r+1) → Transit copy s c r
  | duplicate : copy = true → Transit copy s c (r+1) → Transit copy s c (r+2)

theorem lossyBound {s c r : Nat} (t : Transit false s c r) : c + r ≤ s := by
  induction t with
  | initial => exact Nat.le_of_eq (zeroAdd _)
  | cross _ ih => rw [succAdd]; exact ih
  | loss _ ih => exact Nat.le_trans (Nat.le_succ _) ih
  | duplicate h _ _ => cases h

theorem lossyEqual {s r : Nat} (t : Transit false s s r) : r = 0 :=
  leCancel (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (lossyBound t))

theorem lossAmbiguous : Transit false 1 0 0 ∧ Transit false 1 0 1 :=
  ⟨.loss .initial, .initial⟩

theorem duplicateOpen : Transit true 1 1 1 :=
  .cross (.duplicate rfl .initial)

#print axioms inletFirstExact
#print axioms boundaryFirst
#print axioms fill
#print axioms drain
#print axioms spectrum
#print axioms ambiguous
#print axioms atSecond
#print axioms lossyBound
#print axioms lossyEqual
#print axioms lossAmbiguous
#print axioms duplicateOpen
end EndConditions
