/- Team hypothesis, one retired generation. "emit" hands an already
   prepared reply to an internal queue, "cross" moves it past the external
   boundary. Counts forget payload and order. Each seal is effective and
   permanent for this generation. No receipt, acknowledgement or clock. -/
namespace QueuedReply

structure State where
  dataSealed : Bool
  networkSealed : Bool
  prepared : Nat
  queued : Nat

inductive Event where
  | prepare | emit | cross | sealData | sealNetwork | discard | wait

/-- Rechecking means that the data seal and the handoff share one order. -/
inductive Step (recheck : Bool) : State → Event → State → Prop where
  | prepare : Step recheck ⟨false,n,p,q⟩ .prepare ⟨false,n,p+1,q⟩
  | emit : (recheck = false ∨ d = false) →
      Step recheck ⟨d,n,p+1,q⟩ .emit ⟨d,n,p,q+1⟩
  | cross : Step recheck ⟨d,false,p,q+1⟩ .cross ⟨d,false,p,q⟩
  | sealData : Step recheck ⟨d,n,p,q⟩ .sealData ⟨true,n,p,q⟩
  | sealNetwork : Step recheck ⟨d,n,p,q⟩ .sealNetwork ⟨d,true,p,q⟩
  | discard : Step recheck ⟨d,n,p,q⟩ .discard ⟨d,n,0,0⟩
  | wait : Step recheck x .wait x

inductive Path (recheck : Bool) : State → List Event → State → Prop where
  | done : Path recheck x [] x
  | next : Step recheck x e y → Path recheck y es z → Path recheck x (e :: es) z

variable {r : Bool} {x : State}

def Blocks (r : Bool) (x : State) (e : Event) : Prop :=
  ∀ {events finish}, Path r x events finish → e ∉ events

theorem boundary (sealedNet : x.networkSealed = true) :
    Blocks r x .cross := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    intro mem
    cases mem with
    | head => cases step; cases sealedNet
    | tail _ rest =>
      apply ih _ rest
      cases step <;> first | exact sealedNet | rfl

theorem handoff (sealedData : x.dataSealed = true)
    (guarded : r = true ∨ x.prepared = 0) : Blocks r x .emit := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step _ ih =>
    cases step with
    | prepare => cases sealedData
    | emit ok =>
      rcases ok with off | openData
      · rcases guarded with on | zero
        · cases off.symm.trans on
        · cases zero
      · cases openData.symm.trans sealedData
    | discard =>
      intro m
      cases m with
      | tail _ t => exact ih sealedData (.inr rfl) t
    | sealData =>
      intro m
      cases m with
      | tail _ t => exact ih rfl guarded t
    | cross | sealNetwork | wait =>
      intro m
      cases m with
      | tail _ t => exact ih sealedData guarded t

/-- For this one direction only, if future emissions are impossible,
    already queued output must either be blocked at the edge or absent. -/
theorem queued (blocked : Blocks r x .emit) (empty : x.queued = 0) :
    Blocks r x .cross := by
  intro events finish path
  induction path with
  | done => exact List.not_mem_nil
  | next step suffix ih =>
    rename_i a e b l z
    have tailBlock : Blocks r b .emit := by
      intro ev z path
      exact fun mem => blocked (.next step path) (.tail _ mem)
    cases step with
    | cross => cases empty
    | emit => exact False.elim (blocked (.next (.emit (by assumption)) suffix) (.head _))
    | prepare | sealData | sealNetwork | discard | wait =>
      intro m
      cases m with
      | tail _ t =>
        apply ih tailBlock _ t
        first | exact empty | rfl

theorem exactOutput (data : x.dataSealed = true) :
    (Blocks r x .emit ∧ Blocks r x .cross) ↔
    (r = true ∨ x.prepared = 0) ∧ (x.networkSealed = true ∨ x.queued = 0) := by
  constructor
  · intro h
    obtain ⟨d,n,p,q⟩ := x
    constructor
    · cases r with
      | true => exact .inl rfl
      | false =>
        cases p with
        | zero => exact .inr rfl
        | succ p =>
          exact False.elim (h.1 (.next (.emit (.inl rfl)) .done) (.head []))
    · cases n with
      | true => exact .inl rfl
      | false =>
        cases q with
        | zero => exact .inr rfl
        | succ q =>
          exact False.elim (h.2 (.next .cross .done) (.head []))
  · rintro ⟨guard, net⟩
    have blocked : Blocks r x .emit := handoff data guard
    refine ⟨blocked, ?_⟩
    rcases net with sealedNet | empty
    · exact boundary sealedNet
    · exact queued blocked empty

/-- After both seals, checking at emission and having no prepared replies
    left are alternative sufficient conditions. If neither holds, a late
    handoff remains possible even though no crossing is possible. -/
theorem exactClosure (data : x.dataSealed = true) (net : x.networkSealed = true) :
    (Blocks r x .emit ∧ Blocks r x .cross) ↔ r = true ∨ x.prepared = 0 := by
  constructor
  · intro h
    exact ((exactOutput data).mp h).1
  · intro guard
    exact (exactOutput data).mpr ⟨guard, .inl net⟩

theorem lateEmission :
    Path false ⟨false,false,0,0⟩ [.prepare,.sealData,.sealNetwork] ⟨true,true,1,0⟩ ∧
    Path false ⟨true,true,1,0⟩ [.emit,.discard] ⟨true,true,0,0⟩ ∧
    Blocks false ⟨true,true,1,0⟩ .cross :=
  ⟨.next .prepare (.next .sealData (.next .sealNetwork .done)),
   .next (.emit (.inl rfl)) (.next .discard .done), boundary rfl⟩

theorem lateCrossing :
    Path true ⟨false,false,0,0⟩ [.prepare,.emit,.sealData] ⟨true,false,0,1⟩ ∧
    Step true ⟨true,false,0,1⟩ .cross ⟨true,false,0,0⟩ ∧
    Blocks true ⟨true,false,0,1⟩ .emit :=
  ⟨.next .prepare (.next (.emit (.inr rfl)) (.next .sealData .done)),
   .cross, handoff rfl (.inl rfl)⟩

#print axioms boundary
#print axioms handoff
#print axioms exactClosure
#print axioms queued
#print axioms exactOutput
#print axioms lateEmission
#print axioms lateCrossing
end QueuedReply
