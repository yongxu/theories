import Collision

set_option autoImplicit false

namespace Concern.Reaction
universe u v
variable {A : Type u} {B : Type v}

abbrev Trace (A : Type u) (B : Type v) := List (A × B)

def Same (h k : Trace A B) :=
  (h.map Prod.fst).Perm (k.map Prod.fst) ∧ (h.map Prod.snd).Perm (k.map Prod.snd)

theorem switch_same (a c : A) (b d : B) (tail : Trace A B) :
    Same ((a,b)::(c,d)::tail) ((a,d)::(c,b)::tail) :=
  ⟨List.Perm.refl _, List.Perm.swap d b _⟩

variable (emit : A → B → Pulses)

def pool : Trace A B → Pulses
  | [] => ⟨0,0⟩
  | (a,b)::h => mix (emit a b) (pool h)

def Separate := ∃ (f : A → Int) (g : B → Int),
    ∀ a b, diff (emit a b) = f a + g b

def Rectangle := ∀ a c b d, diff (emit a b) + diff (emit c d) =
    diff (emit a d) + diff (emit c b)

/-- All allowed re-pairings and all common, non-silent backgrounds. -/
def Stable := ∀ h k : Trace A B, Same h k →
    ∀ z, Both z → ¬ Opposite (test z (pool emit h)) (test z (pool emit k))

theorem rectangle_iff (a₀ : A) (b₀ : B) : Rectangle emit ↔ Separate emit := by
  constructor
  · intro rect
    refine ⟨fun a => diff (emit a b₀), fun b => diff (emit a₀ b) - diff (emit a₀ b₀), ?_⟩
    intro a b
    have h := rect a a₀ b b₀
    change _ = diff (emit a b₀) + (diff (emit a₀ b) - diff (emit a₀ b₀))
    omega
  · rintro ⟨f,g,h⟩ a c b d
    simp only [h]
    omega

theorem perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem total {f : A → Int} {g : B → Int}
    (parts : ∀ a b, diff (emit a b) = f a + g b) (h : Trace A B) :
    diff (pool emit h) = ((h.map Prod.fst).map f).sum + ((h.map Prod.snd).map g).sum := by
  induction h with
  | nil => simp [pool,diff]
  | cons item tail ih =>
    obtain ⟨a,b⟩ := item
    simp only [pool,diff_mix,parts,ih,List.map_cons,List.sum_cons]
    omega

theorem separate_preserves (sep : Separate emit) {h k : Trace A B} (same : Same h k) :
    diff (pool emit h) = diff (pool emit k) := by
  obtain ⟨f,g,parts⟩ := sep
  rw [total emit parts h, total emit parts k, perm_sum (same.1.map f), perm_sum (same.2.map g)]

/-- Exact local test. Neither an empirical preference nor a change of
    opportunity is an input. The common tail cancels out of the criterion. -/
theorem switch_iff (a c : A) (b d : B) (tail : Trace A B) :
    (∃ z, Both z ∧ Opposite
      (test z (pool emit ((a,b)::(c,d)::tail)))
      (test z (pool emit ((a,d)::(c,b)::tail)))) ↔
    diff (emit a b) + diff (emit c d) ≠ diff (emit a d) + diff (emit c b) := by
  refine (distinguish_iff ..).trans ?_
  simp only [pool,diff_mix]
  omega

/-- A global claim on *all* finite histories reduces to single re-pairings.
    Anchor points are arbitrary. No decidable equality on the domains. -/
theorem stable_iff (a₀ : A) (b₀ : B) : Stable emit ↔ Separate emit := by
  constructor
  · intro steady
    apply (rectangle_iff emit a₀ b₀).1
    intro a c b d
    apply Decidable.byContradiction
    intro ne
    obtain ⟨z,both,flip⟩ := (switch_iff emit a c b d []).2 ne
    exact steady _ _ (switch_same a c b d []) z both flip
  · intro sep h k same z active flip
    exact (distinguish_iff ..).1 ⟨z,active,flip⟩ (separate_preserves emit sep same)

end Concern.Reaction
