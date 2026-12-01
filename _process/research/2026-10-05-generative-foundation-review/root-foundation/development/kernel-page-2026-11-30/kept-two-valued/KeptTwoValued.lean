import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched

/-!
# Fit check: keeping at a two-valued scale (scratch, not a module of the package)

Asks how `Modal.Closed` sits in the kernel's ordered-scale notions at a two-valued scale.

What it shows, as corrected after an independent read (30 November 2026):

* **Recognitions (unfoldings; no proof is saved).** For a decidable predicate, kept under `R` is
  the two-valued case of both forms: a map that does not expand distance (`kept_iff_dpi`,
  `kept_iff_dpi_orSame`) and a storage with nothing drawn and nothing supplied (`keptSystem`,
  `keptSystem_sublevel`, `keptSystem_closed`).
* **A law at every scale.** With zero draw and zero supply, sublevels are closed over any
  `OrderedScale`, with no cancellation (`zero_flow_invariant`).
* **Where the law with flows stops.** The two-valued scale cannot cancel
  (`two_valued_not_cancellative`), and the conclusion of `neutral_pair_invariant` fails for one
  system on it (`two_valued_neutral_not_invariant`): `false` absorbs under `&&`, so a draw and a
  supply of `false` make the dissipation inequality hold of every step.

Not shown: that keeping is not a case of accounting. It is its zero-flow case.
-/

namespace Becoming.FitCheck.KeptTwoValued

open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z

/-! ## 1. The two-valued scale -/

theorem and_true_iff' : ∀ a b : Bool, (a && b) = true ↔ a = true ∧ b = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

theorem and_true' : ∀ a : Bool, (a && true) = a
  | true => rfl
  | false => rfl

theorem and_false' : ∀ a : Bool, (a && false) = false
  | true => rfl
  | false => rfl

/-- Truth values as a scale: zero is `true`, adding is "both", and `a ≤ b` when `b` gives `a`
(so `true` is least). -/
def boolScale : OrderedScale Bool where
  zero := true
  add := fun a b => a && b
  le := fun a b => b = true → a = true
  le_refl := fun _ h => h
  le_trans := fun hab hbc h => hab (hbc h)
  zero_add := fun _ => rfl
  add_zero := and_true'
  add_le_add := fun {a b c d} hab hcd h =>
    (and_true_iff' a c).mpr
      ⟨hab ((and_true_iff' b d).mp h).1, hcd ((and_true_iff' b d).mp h).2⟩

/-! ## 2. Keeping as a storage with nothing flowing -/

/-- With nothing drawn and nothing supplied on allowed steps, every sublevel is closed, over any
`OrderedScale` and with no cancellation. -/
theorem zero_flow_invariant {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop} (R : V)
    (hDraw : ∀ x a, Allowed x a → D.draw a (D.out x a) = M.zero)
    (hSupply : ∀ x a, Allowed x a → D.supply a (D.out x a) = M.zero) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  fun x hx x' ⟨a, hA, hStep⟩ => by
    have h := D.dissipative x a x' hStep
    rw [hDraw x a hA, hSupply x a hA, M.add_zero, M.add_zero] at h
    exact M.le_trans h hx

/-- A recognition: kept under `R` exactly when the truth value of `P` does not rise along `R`. -/
theorem kept_iff_nonrising {S : Type u} (R : S → S → Prop) (P : S → Prop) [DecidablePred P] :
    Closed R P ↔ ∀ x x', R x x' → boolScale.le (decide (P x')) (decide (P x)) :=
  ⟨fun h x x' hr e => decide_eq_true (h x (of_decide_eq_true e) x' hr),
   fun h x hx x' hr => of_decide_eq_true (h x x' hr (decide_eq_true hx))⟩

/-- A kept predicate as a dissipative system: its truth value is the storage, nothing is drawn or
supplied. Built from `Closed R P`, so it is a recognition. -/
def keptSystem {S : Type u} (R : S → S → Prop) (P : S → Prop) [DecidablePred P]
    (h : Closed R P) : DiscreteDissipative Bool boolScale S Unit Unit where
  step := fun x _ x' => R x x'
  out := fun _ _ => ()
  storage := fun x => decide (P x)
  draw := fun _ _ => true
  supply := fun _ _ => true
  dissipative := fun x _ x' hr e =>
    (and_true' _).trans
      (decide_eq_true (h x (of_decide_eq_true ((and_true' _).symm.trans e)) x' hr))

/-- Its zero sublevel is the predicate. -/
theorem keptSystem_sublevel {S : Type u} (R : S → S → Prop) (P : S → Prop) [DecidablePred P]
    (h : Closed R P) (x : S) : (keptSystem R P h).sublevel true x ↔ P x :=
  ⟨fun hx => of_decide_eq_true (hx rfl), fun hx _ => decide_eq_true hx⟩

/-- The round trip: the storage route gives closure back through `zero_flow_invariant`, with no
cancellation. -/
theorem keptSystem_closed {S : Type u} (R : S → S → Prop) (P : S → Prop) [DecidablePred P]
    (h : Closed R P) :
    Closed ((keptSystem R P h).allowedStepRel (fun _ _ => True))
      ((keptSystem R P h).sublevel true) :=
  zero_flow_invariant (keptSystem R P h) true (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-! ## 3. Where the law with flows stops -/

/-- The two-valued scale cannot cancel. -/
theorem two_valued_not_cancellative : ¬ RightCancellative boolScale :=
  fun h => Bool.noConfusion (@h false true false (fun e => e) rfl)

/-- A system at the two-valued scale with draw and supply both `false`. Since `false` absorbs under
`&&`, its dissipation inequality holds of every step. -/
def leakSystem : DiscreteDissipative Bool boolScale Bool Unit Unit where
  step := fun _ _ _ => True
  out := fun _ _ => ()
  storage := fun x => x
  draw := fun _ _ => false
  supply := fun _ _ => false
  dissipative := fun x _ _ _ e => Bool.noConfusion ((and_false' x).symm.trans e)

/-- `leakSystem` meets `draw ≤ supply`, the other premise of `neutral_pair_invariant`, and its
sublevel at `true` is not closed: without cancellation that law's conclusion fails for this
system. -/
theorem two_valued_neutral_not_invariant :
    (∀ x u, boolScale.le (leakSystem.draw u (leakSystem.out x u))
        (leakSystem.supply u (leakSystem.out x u))) ∧
      ¬ Closed (leakSystem.allowedStepRel (fun _ _ => True)) (leakSystem.sublevel true) :=
  ⟨fun _ _ e => e,
   fun h => Bool.noConfusion (h true (fun _ => rfl) false ⟨(), trivial, trivial⟩ rfl)⟩

/-! ## 4. Keeping as a map that does not expand -/

theorem imp_true_iff' : ∀ a b : Bool, (!a || b) = true ↔ (a = true → b = true)
  | true, true => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => h rfl⟩
  | false, _ => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

/-- A decidable reflexive transitive relation is a distance at the two-valued scale. -/
def relDist {S : Type u} (R : S → S → Prop) [∀ x y, Decidable (R x y)]
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) : QuasiDist boolScale S where
  d := fun x y => decide (R x y)
  refl := fun x => decide_eq_true (hrefl x)
  tri := fun x y z e =>
    decide_eq_true (htrans x y z
      (of_decide_eq_true ((and_true_iff' _ _).mp e).1)
      (of_decide_eq_true ((and_true_iff' _ _).mp e).2))

/-- Implication as the distance on truth values. -/
def truthDist : QuasiDist boolScale Bool where
  d := fun a b => !a || b
  refl := fun a => by cases a <;> rfl
  tri := fun a b c => by
    cases a <;> cases b <;> cases c <;> first | exact fun _ => rfl | exact fun h => h

/-- A recognition: kept under `R` exactly when `P`, read as a map into truth values, does not
expand distance. Unfolded, the right side is `closed_iff_respects` through `decide`; reflexivity
and transitivity are used only to make `R` a distance. -/
theorem kept_iff_dpi {S : Type u} (R : S → S → Prop) [∀ x y, Decidable (R x y)]
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (P : S → Prop) [DecidablePred P] :
    Closed R P ↔ IsScaleDPI (relDist R hrefl htrans) truthDist ⟨fun x => decide (P x)⟩ :=
  ⟨fun h x y e =>
     (imp_true_iff' _ _).mpr (fun hx =>
       decide_eq_true (h x (of_decide_eq_true hx) y (of_decide_eq_true e))),
   fun h x hx y hr =>
     of_decide_eq_true ((imp_true_iff' _ _).mp (h x y (decide_eq_true hr)) (decide_eq_true hx))⟩

/-- Same or related. -/
def orSame {S : Type u} (R : S → S → Prop) (x y : S) : Prop := x = y ∨ R x y

instance {S : Type u} [DecidableEq S] (R : S → S → Prop) [∀ x y, Decidable (R x y)] :
    ∀ x y, Decidable (orSame R x y) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ R x y))

theorem closed_orSame {S : Type u} {R : S → S → Prop} {P : S → Prop} :
    Closed (orSame R) P ↔ Closed R P :=
  ⟨fun h x hx y r => h x hx y (Or.inr r),
   fun h x hx y r => r.elim (fun e => e ▸ hx) (h x hx y)⟩

theorem orSame_trans {S : Type u} {R : S → S → Prop} (t : ∀ x y z, R x y → R y z → R x z) :
    ∀ x y z, orSame R x y → orSame R y z → orSame R x z
  | _, _, _, Or.inl rfl, b => b
  | _, _, _, Or.inr r, Or.inl rfl => Or.inr r
  | x, y, z, Or.inr r, Or.inr r' => Or.inr (t x y z r r')

/-- The same recognition without reflexivity: on any transitive frame, kept under `R` is
non-expansion for the two-valued distance of "same or related". -/
theorem kept_iff_dpi_orSame {S : Type u} [DecidableEq S] (R : S → S → Prop)
    [∀ x y, Decidable (R x y)] (t : ∀ x y z, R x y → R y z → R x z)
    (P : S → Prop) [DecidablePred P] :
    Closed R P ↔
      IsScaleDPI (relDist (orSame R) (fun _ => Or.inl rfl) (orSame_trans t))
        truthDist ⟨fun x => decide (P x)⟩ :=
  closed_orSame.symm.trans (kept_iff_dpi (orSame R) _ _ P)

end Becoming.FitCheck.KeptTwoValued
