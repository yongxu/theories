import Dao.Core.Observation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Recovering a reading for a quadratic rule from contrasts in a learned
coordinate system. The internal evaluator answers arbitrary probes.
The environment need not do so. The recording scheme is a fixed subset
of products. Decoding is unrestricted, and all coordinate inputs count.
-/

namespace Combine

open Dao.Core.Observation.Response
noncomputable section

abbrev Axis (n : ℕ) := Fin n
abbrev Input (n : ℕ) := Axis n → ℝ
abbrev Term (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
variable {n : ℕ}

def value (t : Term n) (x : Input n) : ℝ := x t.val.1 * x t.val.2

def eval (c : Term n → ℝ) (x : Input n) : ℝ := ∑ t, c t * value t x

def axis (i : Fin n) : Input n := fun j => if j = i then 1 else 0

def plus (t : Term n) : Input n := fun i => axis t.val.1 i + axis t.val.2 i

def minus (t : Term n) : Input n := fun i => axis t.val.1 i - axis t.val.2 i

def gap (t : Term n) : ℝ := if t.val.1 = t.val.2 then 4 else 2

def fit (f : Input n → ℝ) (t : Term n) : ℝ := (f (plus t) - f (minus t)) / gap t

theorem own (t : Term n) : value t (plus t) - value t (minus t) = gap t := by
  by_cases h : t.val.1 = t.val.2
  · simp [value, plus, minus, axis, h, gap]
    ring
  · simp [value, plus, minus, axis, h, Ne.symm h, gap]
    ring

theorem other (t s : Term n) (ne : s ≠ t) : value s (plus t) = value s (minus t) := by
  have l : axis t.val.1 s.val.1 * axis t.val.2 s.val.2 = 0 := by
    by_cases h : s.val.1 = t.val.1
    · have k : s.val.2 ≠ t.val.2 := fun k => ne (Subtype.ext (Prod.ext h k))
      simp [axis,k]
    · simp [axis,h]
  have r : axis t.val.2 s.val.1 * axis t.val.1 s.val.2 = 0 := by
    by_cases h : s.val.1 = t.val.2
    · have k : s.val.2 ≠ t.val.1 := by
        intro k
        have eq : t.val.2 = t.val.1 :=
          le_antisymm (by rw [← h, ← k]; exact s.property) t.property
        exact ne (Subtype.ext (Prod.ext (h.trans eq) (k.trans eq.symm)))
      simp [axis,k]
    · simp [axis,h]
  unfold value plus minus
  calc
    _ = (axis t.val.1 s.val.1 - axis t.val.2 s.val.1) *
        (axis t.val.1 s.val.2 - axis t.val.2 s.val.2) +
        2 * (axis t.val.1 s.val.1 * axis t.val.2 s.val.2 +
             axis t.val.2 s.val.1 * axis t.val.1 s.val.2) := by ring
    _ = _ := by rw [l,r]; ring

theorem recover (c : Term n → ℝ) : fit (eval c) = c := by
  funext t
  unfold fit eval
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
  · rw [← mul_sub, own, mul_div_cancel_right₀ _ (by unfold gap; split <;> norm_num)]
  · intro s _ ne
    simp [other t s ne]
  · intro h
    simp at h

def record (s : Term n → Prop) (x : Input n) : Subtype s → ℝ :=
  fun t => value t.val x

def sufficesFor (s : Term n → Prop) (f : Input n → ℝ) :=
  Shared (fun _ => True) (record s) (fun x z => z = f x)

def decode (weights : Term n → ℝ) (s : Term n → Prop) (r : Subtype s → ℝ) : ℝ := by
  classical
  exact ∑ t, if h : s t then weights t * r ⟨t,h⟩ else 0

theorem sound (f : Input n → ℝ) (quad : ∃ c, f = eval c)
    (s : Term n → Prop) (has : ∀ t, fit f t ≠ 0 → s t) (x : Input n) :
    decode (fit f) s (record s x) = f x := by
  classical
  obtain ⟨c,rfl⟩ := quad
  unfold decode
  rw [recover]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : s t
  · rw [dif_pos h]; rfl
  · have z : c t = 0 := by
      by_contra ne
      exact h (has t (by rwa [recover]))
    rw [dif_neg h, z, zero_mul]

/-- An old reading cannot be salvaged even by a nonlinear decoder. -/
theorem indispensable (f : Input n → ℝ) (s : Term n → Prop) (t : Term n)
    (changed : fit f t ≠ 0) (absent : ¬ s t) : ¬ sufficesFor s f := by
  have same : record s (plus t) = record s (minus t) := by
    funext i
    exact other _ _ fun eq => absent (eq ▸ i.property)
  exact conflict (s := plus t) (t := minus t) trivial trivial same (by
    intro _ a b
    apply changed
    rw [fit, a.symm.trans b, sub_self, zero_div])

def repair (old : Term n → Prop) (f : Input n → ℝ) (t : Term n) :=
  old t ∨ fit f t ≠ 0

/-- Every rival that retains the old readings must include the very
    distinctions found by the learner. The decoder runs on new inputs. -/
theorem leastRepair (old : Term n → Prop) (f : Input n → ℝ) (quad : ∃ c, f = eval c)
    (s : Term n → Prop) (keep : ∀ t, old t → s t) :
    sufficesFor s f ↔ ∀ t, repair old f t → s t := by
  constructor
  · intro ok t h
    rcases h with h|h
    · exact keep t h
    · by_contra missing
      exact indispensable f s t h missing ok
  · intro has
    exact ⟨decode (fit f) s, fun x _ => sound f quad s (fun t h => has t (.inr h)) x⟩

theorem installed (old : Term n → Prop) (f : Input n → ℝ) (quad : ∃ c, f = eval c)
    (x : Input n) : decode (fit f) (repair old f) (record (repair old f) x) = f x :=
  sound f quad _ (fun _ h => Or.inr h) x

/-- A witness survives lifting to physical inputs. The old scores may
be arbitrarily rescaled or encoded after computing the recorded products. -/
theorem physicalBlock {V O : Type} (lift : Input n → V) (q : V → O) (f : V → ℝ)
    (s : Term n → Prop) (encode : (Subtype s → ℝ) → O)
    (same : ∀ z, q (lift z) = encode (record s z))
    (t : Term n) (changed : fit (f ∘ lift) t ≠ 0) (absent : ¬ s t) :
    ¬ Shared (fun _ => True) q (fun x z => z = f x) := by
  rintro ⟨g,works⟩
  apply indispensable _ s t changed absent
  exact ⟨g ∘ encode, fun z _ => by
    change g (encode (record s z)) = f (lift z)
    rw [← same]; exact works _ trivial⟩

/-- The lower bound for a fixed selection is not an adaptive lower bound.
A pivot found on this input can make previously missing products readable. -/
theorem pivot (x : Input n) {k : Fin n} (live : x k ≠ 0) (t : Term n) :
    (x k * x t.val.1) * (x k * x t.val.2) / (x k * x k) = value t x := by
  rw [div_eq_iff (mul_ne_zero live live)]
  unfold value
  ring

/-- A call at an old input plus a translation reveals a linear reading.
    s, t are the two original projections and a, b the projections of
    the translation. No output from the environment is used. -/
theorem reask (c s t a b : ℝ) :
    c/2 * ((s+a)^2 - (t+b)^2) - c/2 * (s^2 - t^2) - c/2 * (a^2 - b^2) =
      c * (s*a - t*b) := by ring

def polar (c a b s t : ℝ) : ℝ := c * (a*s - b*t)

def throughTwo (aa ab bb u v : ℝ) : ℝ :=
  (bb*u^2 - 2*ab*u*v + aa*v^2)/(2*(aa*bb-ab^2))

/-- Every argument of throughTwo can be obtained by reask. Once the two
    rows are learned, evaluating the program needs no hidden direction. -/
theorem calibration (c a b d e s t : ℝ)
    (ok : polar c a b a b * polar c d e d e - (polar c a b d e)^2 ≠ 0) :
    throughTwo (polar c a b a b) (polar c a b d e) (polar c d e d e)
      (polar c a b s t) (polar c d e s t) = c/2*(s^2-t^2) := by
  unfold throughTwo
  apply (div_eq_iff (mul_ne_zero (by norm_num) ok)).2
  unfold polar
  ring

/-- At a nonzero diagonal, the second row is needed precisely when the
    first row alone misses that diagonal. -/
theorem secondProbe (aa ab bb : ℝ) (active : aa ≠ 0) :
    aa*bb - ab^2 ≠ 0 ↔ bb ≠ ab^2 / aa := by
  rw [ne_eq, sub_eq_zero, ne_eq, eq_div_iff active, mul_comm aa]

/-- y and z are a whole batch of errors and the unit response of an axis
    pair. yy = y·y, yz = y·z, zz = z·z. Any real coefficient is allowed. -/
theorem gainFloor (yy yz zz c : ℝ) :
    yy*zz - yz^2 ≤ zz * (yy - 2*c*yz + c^2*zz) := by
  rw [← sub_nonneg]
  calc
    0 ≤ (c*zz - yz)^2 := sq_nonneg _
    _ = zz * (yy - 2*c*yz + c^2*zz) - (yy*zz - yz^2) := by ring

section TwoSources

variable {X Y U W : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup U] [AddCommGroup W]

/-- The two old even estimates are still available at no further cost.
    The rest of the record consists of linear readings from fixed translations. -/
def view (p : X → ℝ) (q : Y → ℝ) (l : X →+ U) (r : Y →+ W) (xy : X × Y) :=
  (p xy.1, q xy.2, l xy.1, r xy.2)

/-- Flipping an unobserved direction preserves its old score but reverses
    its interaction with the other source. -/
theorem bothNeeded (p aux : X → ℝ) (q rest : Y → ℝ)
    (evenP : ∀ x, p (-x) = p x) (evenQ : ∀ y, q (-y) = q y)
    (evenX : ∀ x, aux (-x) = aux x) (evenY : ∀ y, rest (-y) = rest y)
    (b : X → Y → ℝ)
    (left : ∀ x, x ≠ 0 → ∃ y, b x y ≠ b (-x) y)
    (right : ∀ y, y ≠ 0 → ∃ x, b x y ≠ b x (-y))
    (l : X →+ U) (r : Y →+ W) :
    Shared (fun _ => True) (view p q l r)
      (fun xy z => z = aux xy.1 + rest xy.2 + b xy.1 xy.2) ↔
      Function.Injective l ∧ Function.Injective r := by
  constructor
  · rintro ⟨select,ok⟩
    have agree (x t : X) (y u : Y) (h : view p q l r (x,y) = view p q l r (t,u)) :
        aux x + rest y + b x y = aux t + rest u + b t u :=
      (ok (x,y) trivial).symm.trans ((congrArg select h).trans (ok (t,u) trivial))
    constructor
    · intro x t h
      by_contra ne
      obtain ⟨y,split⟩ := left (x-t) (sub_ne_zero.mpr ne)
      have zero : l (x-t) = 0 := by rw [map_sub, h, sub_self]
      have eq := agree (x-t) (-(x-t)) y y (by simp only [view, evenP, map_neg, zero, neg_zero])
      rw [evenX] at eq
      exact split (add_left_cancel eq)
    · intro y u h
      by_contra ne
      obtain ⟨x,split⟩ := right (y-u) (sub_ne_zero.mpr ne)
      have zero : r (y-u) = 0 := by rw [map_sub, h, sub_self]
      have hit := agree x x (y-u) (-(y-u)) (by simp only [view, evenQ, map_neg, zero, neg_zero])
      rw [evenY] at hit
      exact split (add_left_cancel hit)
  · rintro ⟨hl,hr⟩
    have a := Function.leftInverse_invFun hl
    have d := Function.leftInverse_invFun hr
    refine ⟨fun z =>
      let x := Function.invFun l z.2.2.1
      let y := Function.invFun r z.2.2.2
      aux x + rest y + b x y, ?_⟩
    rintro ⟨x,y⟩ _
    change aux (Function.invFun l (l x)) + rest (Function.invFun r (r y)) +
        b (Function.invFun l (l x)) (Function.invFun r (r y)) = _
    rw [a x, d y]

end TwoSources

section Choice

variable {E : Type*} [Preorder E]

/-- Once two methods are available, which forced choices can be implemented
    by one policy that favours J as its evidence increases? -/
theorem compatible (needJ needC : E → Prop) :
    (∃ useJ : E → Prop,
      (∀ x y, x ≤ y → useJ x → useJ y) ∧
      (∀ x, needJ x → useJ x) ∧ (∀ x, needC x → ¬useJ x)) ↔
    ∀ x y, needJ x → needC y → ¬x ≤ y := by
  constructor
  · rintro ⟨useJ, rise, keep, reject⟩ x y hx hy le
    exact reject y hy (rise x y le (keep x hx))
  · intro free
    refine ⟨fun y => ∃ x, needJ x ∧ x ≤ y, ?_, ?_, ?_⟩
    · rintro x y le ⟨w, hw, wx⟩
      exact ⟨w, hw, le_trans wx le⟩
    · exact fun x hx => ⟨x, hx, le_rfl⟩
    · rintro y hy ⟨x, hx, xy⟩
      exact free x y hx hy xy

/-- Each disjoint conflict requires a distinct unsuccessful case. The two
    positions can belong to one pair, or to two different pairs. -/
theorem distinctLosses {K S : Type} (useJ : E → Prop)
    (rise : ∀ x y, x ≤ y → useJ x → useJ y)
    (done : S → Prop) [DecidablePred done] (a b : K → S) (low high : K → E)
    (le : ∀ k, low k ≤ high k)
    (needs : ∀ k, done (a k) → useJ (low k))
    (rejects : ∀ k, done (b k) → ¬useJ (high k))
    (disjoint : ∀ i j s, (s = a i ∨ s = b i) → (s = a j ∨ s = b j) → i = j) :
    ∃ miss : K → S, Function.Injective miss ∧ ∀ k, ¬done (miss k) := by
  let miss := fun k => if done (a k) then b k else a k
  have atK : ∀ k, (miss k = a k ∨ miss k = b k) ∧ ¬done (miss k) := by
    intro k
    unfold miss
    by_cases h : done (a k)
    · rw [if_pos h]
      exact ⟨Or.inr rfl, fun right => rejects k right
        (rise _ _ (le k) (needs k h))⟩
    · rw [if_neg h]
      exact ⟨Or.inl rfl, h⟩
  refine ⟨miss, ?_, fun k => (atK k).2⟩
  intro i j eq
  exact disjoint i j (miss i) (atK i).1 (eq.symm ▸ (atK j).1)

end Choice

#print axioms reask
#print axioms compatible
#print axioms distinctLosses
#print axioms calibration
#print axioms secondProbe
#print axioms gainFloor
#print axioms bothNeeded
#print axioms recover
#print axioms indispensable
#print axioms leastRepair
#print axioms installed
#print axioms physicalBlock
#print axioms pivot

end
end Combine
