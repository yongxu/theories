import FindRoutes

/-!
# An executable plan, its earliest deadline, and the last missing answer
-/
set_option autoImplicit false
namespace PlanAssay

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply LastRead EarlierRead ShortScript FindRoutes

def allSigns (z : Ordering → Bool) := z .lt && z .eq && z .gt

theorem allSignsIff (z : Ordering → Bool) : allSigns z = true ↔ ∀ u, z u = true := by
  simp only [allSigns,Bool.and_eq_true]
  exact ⟨fun ⟨⟨l,e⟩,g⟩ a => by cases a <;> assumption,
    fun h => ⟨⟨h _,h _⟩,h _⟩⟩

def beforeLast : {j b : Nat} → Trial R j b → Bool
  | _,_,.done _ => true
  | _,_,.see _ k => allSigns fun z => beforeLast (k z)
  | n+1,_,.count _ _ k => decide (0 < n) &&
    allSigns fun z => beforeLast (k z false) && beforeLast (k z true)

omit [DecidableEq S] in
theorem lastIff (T : Trial R j b) : beforeLast T = true ↔ early T := by
  induction T with
  | done => exact iff_true_intro rfl
  | see _ k ih => simp only [beforeLast,allSignsIff,ih,early]
  | count _ _ k ih =>
    simp only [beforeLast,Bool.and_eq_true,decide_eq_true_eq,allSignsIff,ih,early]
    exact and_congr_right fun _ =>
      ⟨fun h z a => by obtain ⟨hf,ht⟩ := h z; cases a <;> assumption,
        fun h z => ⟨h z false,h z true⟩⟩

inductive Report (R : Round edge x y → Prop) where
  | outside
  | blocked
  | use (rounds : Nat) (script : Trial R rounds 1)

variable {qs : List (Round edge x y)}

def prepare (N lag : Nat) (o : S) (life w : Nat) (s : State S) (qs : List (Round edge x y)) :
    Report (· ∈ qs) :=
  if w = 0 then .outside
  else match FindRoutes.select qs o life with
    | none => .outside
    | some p =>
      match TrialBudget.compute N lag o life w s qs with
      | none => .blocked
      | some j => .use j (FeedbackBudget.reader p N lag o w j s)

def matchesReport (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) : Report R → Prop
  | .outside => w = 0 ∨ ¬ supplied R o life
  | .blocked => 0 < w ∧ supplied R o life ∧ ¬ EventualTest.eventually R N lag o life w s
  | .use j T => 0 < w ∧ supplied R o life ∧ solvesWith N lag o life w s T ∧
      (∀ i, i < j → ¬ within R N lag o life w s i) ∧
      (beforeLast T = true ↔ possible R N lag o life w s j)

theorem verified (N lag : Nat) (o : S) (life w : Nat) (s : State S) (qs : List (Round edge x y)) :
    matchesReport (· ∈ qs) N lag o life w s (prepare N lag o life w s qs) := by
  unfold prepare
  split
  · exact .inl (by assumption)
  · rename_i nz
    have pos := Nat.pos_of_ne_zero nz
    cases e : FindRoutes.select qs o life with
    | none =>
      apply Or.inr
      rw [← FindRoutes.exact,e]
      simp
    | some p =>
      have m := FindRoutes.valid e
      have yes := FindRoutes.exact.mp ⟨p,e⟩
      cases k : TrialBudget.compute N lag o life w s qs with
      | none =>
        have no := (TrialBudget.minimum m.hi m.lo m.both p.i.property p.l.property
          p.c.property pos).1.mp k
        refine ⟨pos,yes,fun eventual => no ⟨lag+2,?_⟩⟩
        exact sound ((FeedbackBudget.sufficient m pos).mp eventual)
      | some i =>
        have answer := (FeedbackBudget.optimum m pos).mp k
        exact ⟨pos,yes,answer.1,answer.2,(lastIff _).trans
          ⟨fun h => covers h answer.1,
            fun h => (TurnTiming.enough m pos ((TurnTiming.exact m pos).mp h)).1⟩⟩

#print axioms allSignsIff
#print axioms lastIff
#print axioms verified

end PlanAssay
