import ChangingEffects

/-!
Iterate the question "Which pairs of procedures still have the same effect?"
The new question at each stage is defined from the previous equivalence.
The experimenter supplies the iteration, not an ability of the system.
-/
namespace EffectLevels

open Dao.Core.Continuation TwoReadings

variable {S A C : Type} (step : S → A → S) (ask : C → S → Prop)

def pattern (R : S → S → Prop) (k : List A × List A) (x : S) : Prop :=
  R (k.1.foldl step x) (k.2.foldl step x)

def level : Nat → S → S → Prop
  | 0 => Same step ask
  | i+1 => fun x y => ∀ k, pattern step (level i) k x ↔ pattern step (level i) k y

theorem first (x y : S) : level step ask 1 x y ↔
    ∀ u v, asRecord step ask x u v ↔ asRecord step ask y u v :=
  ⟨fun h u v => h (u,v), fun h k => h k.1 k.2⟩

/-- The pattern has its own closed dynamics. The effect of a later
comparison is computed by prepending the same history to both words. -/
theorem shift (R : S → S → Prop) (p u v : List A) (x : S) :
    pattern step R (u,v) (p.foldl step x) ↔ pattern step R (p ++ u,p ++ v) x := by
  simp only [pattern, List.foldl_append]

theorem stable (i : Nat) {x y : S} (h : level step ask (i+1) x y) (p : List A) :
    level step ask (i+1) (p.foldl step x) (p.foldl step y) := by
  intro k
  exact (shift step _ p k.1 k.2 x).trans
    ((h (p ++ k.1,p ++ k.2)).trans (shift step _ p k.1 k.2 y).symm)

/-- Consequently each new level is an actual Same for the derived
questions. ChangingEffects.exchange applies with precisely this ask. -/
theorem asSame (i : Nat) (x y : S) :
    level step ask (i+1) x y ↔ Same step (pattern step (level step ask i)) x y := by
  constructor
  · intro h k
    exact stable step ask i h k.1 k.2
  · exact fun h k => sameNow h k

inductive Move where
  | add (a : Int)
  | flip

def walk (x : Int) : Move → Int
  | .add a => x + a
  | .flip => -x

def readMod (m q x : Int) : Prop := x % m = q

private theorem sign (u : List Move) (x y : Int) :
    u.foldl walk x - u.foldl walk y = x - y ∨
    u.foldl walk x - u.foldl walk y = y - x := by
  induction u generalizing x y with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have h := ih (walk x a) (walk y a)
    cases a <;> simp only [walk] at h ⊢ <;> omega

private theorem base (m x y : Int) :
    level walk (readMod m) 0 x y ↔ m ∣ x-y := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · exact fun h => (h ([],y%m)).mpr rfl
  · intro h k
    have e : k.1.foldl walk x % m = k.1.foldl walk y % m := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rcases sign k.1 x y with d | d
      · rw [d]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
      · rw [d]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
    simp only [after, readMod, e]

private theorem transfer {a b c m : Int}
    (d : a-b = 0 ∨ a-b = c ∨ a-b = -c) (h : m ∣ c) :
    m ∣ a ↔ m ∣ b := by
  have diff : m ∣ a - b := by
    rcases d with e | e | e <;> rw [e]
    · exact Int.dvd_zero _
    · exact h
    · exact Int.dvd_neg.mpr h
  exact ⟨fun ha => (show a - (a-b) = b by omega) ▸ Int.dvd_sub ha diff,
    fun hb => (show a-b+b = a by omega) ▸ Int.dvd_add diff hb⟩

/-- No period or order on the right was put in the definition of level.
The 2 comes from opposite signs in a comparison. -/
theorem doubling (m : Int) (i : Nat) (x y : Int) :
    level walk (readMod m) i x y ↔ m ∣ (2:Int)^i * (x-y) := by
  induction i generalizing x y with
  | zero => simpa only [Int.pow_zero, Int.one_mul] using base m x y
  | succ i ih =>
    rw [Int.pow_succ, Int.mul_assoc]
    constructor
    · intro h
      let v : List Move := [.flip, .add (x+x)]
      have hy := (h ([],v)).mp
      change level walk (readMod m) i x (-x + (x+x)) →
        level walk (readMod m) i y (-y + (x+x)) at hy
      rw [ih, ih, show x-(-x+(x+x)) = 0 by omega, Int.mul_zero,
        show y-(-y+(x+x)) = -(2*(x-y)) by omega, Int.mul_neg, Int.dvd_neg] at hy
      exact hy (Int.dvd_zero m)
    · intro h k
      unfold pattern
      rw [ih, ih]
      apply transfer _ h
      rw [← Int.mul_sub, ← Int.mul_neg]
      have h₁ := sign k.1 x y
      have h₂ := sign k.2 x y
      rcases (show (k.1.foldl walk x - k.2.foldl walk x) -
          (k.1.foldl walk y - k.2.foldl walk y) = 0 ∨
          (k.1.foldl walk x - k.2.foldl walk x) -
          (k.1.foldl walk y - k.2.foldl walk y) = 2*(x-y) ∨
          (k.1.foldl walk x - k.2.foldl walk x) -
          (k.1.foldl walk y - k.2.foldl walk y) = -(2*(x-y)) by omega) with e|e|e
      · left; rw [e, Int.mul_zero]
      · exact Or.inr (Or.inl (congrArg _ e))
      · exact Or.inr (Or.inr (congrArg _ e))

/-- The shift 0 to 1 is invertible. It separates one pair, merges
another. The shift 0 to 4 changes the residue yet preserves the whole
first pattern. All statements quantify over arbitrary further words. -/
theorem moduloEight :
    let R := level walk (readMod 8) 0
    let u : List Move := []
    let v : List Move := [.flip]
    let w : List Move := [.flip, .add 2]
    let p : List Move := [.add 1]
    pattern walk R (u,v) 0 ∧ ¬ pattern walk R (u,v) (p.foldl walk 0) ∧
    ¬ pattern walk R (u,w) 0 ∧ pattern walk R (u,w) (p.foldl walk 0) ∧
    ¬ R 0 4 ∧ level walk (readMod 8) 1 0 4 := by
  dsimp only
  simp only [pattern, List.foldl_cons, List.foldl_nil, walk, doubling]
  decide

#print axioms first
#print axioms shift
#print axioms stable
#print axioms asSame
#print axioms doubling
#print axioms moduloEight
end EffectLevels
