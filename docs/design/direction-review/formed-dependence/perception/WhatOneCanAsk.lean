import WhatRemains

/-! Exact predictive states for two action repertoires. States here are
compared by the entire family of finite future percepts. -/
namespace Composite.Possibility.Four.Echo

abbrev Code := Bool × Bits

def readM : Call G := (U,M)
def inspect (s : Scene) : Code × Scene :=
  let r := pulse s readM
  let z := sense r.2
  ((r.1,z.1),z.2)

def worldOf (x : Code) := marked x.1 x.2
def action : Option Bool → Call G
  | none => readM
  | some a => act a

def predict (x : Code) : Option Bool → Code
  | none => (x.1,x.2.1,xor x.2.2 x.1)
  | some a => (x.1,delta x.2 a)

theorem read_both (x : Code) :
    inspect (worldOf x) = (x,worldOf x) ∧ (sense (worldOf x)).1 = x.2 := by
  obtain ⟨v,i,j⟩ := x
  cases v <;> cases i <;> cases j <;> decide

theorem closed (x : Code) (a : Option Bool) :
    offer (worldOf x) (action a) = worldOf (predict x a) := by
  obtain ⟨v,i,j⟩ := x
  cases a with
  | none => cases v <;> cases i <;> cases j <;> decide
  | some a => cases v <;> cases i <;> cases j <;> cases a <;> decide

def after (s : Scene) : List (Option Bool) → Scene
  | [] => s
  | a::as => after (offer s (action a)) as

def indistinct (x y : Code) (actions : Option Bool → Prop) :=
  ∀ l : List (Option Bool), (∀ a ∈ l, actions a) →
    (sense (after (worldOf x) l)).1 = (sense (after (worldOf y) l)).1

theorem sufficient (x : Code) (l : List (Option Bool)) :
    after (worldOf x) l = worldOf (l.foldl predict (inspect (worldOf x)).1) := by
  rw [(read_both x).1]
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [after,closed,ih]; rfl

/-- Four distinguishable classes. -/
theorem before (x y : Code) : indistinct x y (·.isSome = true) ↔ x.2 = y.2 := by
  constructor
  · intro h
    simpa only [after,(read_both _).2] using h [] (by simp)
  · intro h l hl
    induction l generalizing x y with
    | nil => simpa only [after,(read_both _).2]
    | cons a l ih =>
      rw [after,after,closed,closed]
      apply ih
      · have ha := hl a (List.mem_cons_self ..)
        cases a with
        | none => contradiction
        | some a => exact congrArg (delta · a) h
      · exact fun t ht => hl t (List.mem_cons_of_mem _ ht)

/-- Eight distinguishable classes. Looking at the two old returns now
and after just one extra interaction suffices for separation. -/
theorem with_readM (x y : Code) : indistinct x y (fun _ => True) ↔ x = y := by
  constructor
  · intro h
    have b := (before x y).mp (fun l _ => h l (by simp))
    have c := h [none] (by simp)
    simp only [after,closed,(read_both _).2,predict,b] at c
    apply Prod.ext _ b
    have d := congrArg Prod.snd c
    cases e : y.2.2 <;> simpa [e] using d
  · rintro rfl _ _
    rfl

theorem posterior_of_past (w : Bool → ℕ) (pos : ∀ i, 0 < w i) (truth : Bool) :
    let f := fun v => (sense (step (run (initial v) commonFinish) U M)).1
    ∀ i, 0 < conditionOn w f (f truth) i ↔ i = truth := by
  dsimp only
  rw [resolves w pos,(new_question _).1,(new_question _).1]
  decide

end Composite.Possibility.Four.Echo
