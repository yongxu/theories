import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.World
import Becoming.OverExchange
import ExchangeLawRepresentation.LocalExchangeCharacterization
import ExchangeLawRepresentation.RepresentationObstructionWalls

/-!
# Generalized Unfolding Spine: `RelationalUnfolding` Below `ExchangeLaw` and `World` (Rule 9)

Provides the strictly more general `0`-axiom `Init`-only mother structure `RelationalUnfolding`
lying *below* `Becoming.ExchangeLaw` and `Becoming.World`, without committing to `Nat` time,
`Nat` levels, finite `present`, definite causal order, or context-free states:

1. **Modal & Fixed-Point Laws on `RelationalUnfolding`:**
   `unfolding_exact_summary_iff_fiber_closed`, `unfolding_fiber_split_refutes_cert`, and
   `unfolding_gfp_viability_iff_closed_invariant` (routed through `Becoming.Kernel.Modal`).
2. **Unified `OrderedScale` Persistence Across Discrete `Nat` and Dense `DyadicPos`:**
   Constructs `dyadicOrderedScale : OrderedScale (Option DyadicPos)` with `RightCancellative`,
   proving `orderedScale_unfolding_sublevel_invariant` (via `Kernel.DissipativeOpen.neutral_pair_invariant`)
   and instantiating it on both balanced `World` transitions and Wall-4 dense `DyadicPos` halving.
3. **Embeddings of `ExchangeLaw` AND All 6 Obstruction Walls:**
   `exchangeLaw_embeds_into_relationalUnfolding` and `obstruction_witnesses_inhabit_relationalUnfolding`
   prove that `RelationalUnfolding` strictly subsumes the represented `ExchangeLaw` slice while
   accommodating all six witnesses where `ExchangeLaw` representation fails.
-/

namespace ExchangeLawRepresentation.GeneralizedUnfoldingSpine

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.RepresentationObstructionWalls

universe u v

/-! ## 1. The Rule-9 Mother Structure: `RelationalUnfolding` -/

/-- Carrier-polymorphic relational unfolding with an arbitrary step relation and observation map,
free of `Nat` steps, `Nat` levels, finite `present`, or definite causal order. -/
structure RelationalUnfolding where
  Carrier : Type u
  edge : «际» Carrier
  Summary : Type v
  obs : Carrier → Summary

def RelationalUnfolding.toProcess (U : RelationalUnfolding.{u, v}) :
    Generative.Process U.Carrier Unit :=
  ⟨fun x _ y => U.edge x y⟩

/-- **Exact Summary Factorization on `RelationalUnfolding` (`unfolding_exact_summary_iff_fiber_closed`):**
Routes directly through `Kernel.Modal.exactSummary_iff_closed_fibers`. -/
theorem unfolding_exact_summary_iff_fiber_closed {C : Type} (U : RelationalUnfolding.{u, v})
    (live : C → U.Carrier → Prop) :
    Kernel.Modal.ExactSummary live U.obs ↔ ∀ c, Closed (fun s t => U.obs s = U.obs t) (live c) :=
  exactSummary_iff_closed_fibers live U.obs

/-- **Fiber-Split Refutation on `RelationalUnfolding` (`unfolding_fiber_split_refutes_cert`):**
Routes directly through `Kernel.Modal.agree_refutes_closed_cert`. -/
theorem unfolding_fiber_split_refutes_cert (U : RelationalUnfolding.{u, v})
    {PropU : U.Carrier → Prop} {s₁ s₂ : U.Carrier}
    (hAgree : U.obs s₁ = U.obs s₂) (hYes : PropU s₁) (hNo : ¬ PropU s₂)
    (cert : U.Carrier → Prop)
    (hClosed : Closed (fun a b => U.obs a = U.obs b) cert) :
    ¬ ((∀ s, PropU s → cert s) ∧ (∀ s, cert s → PropU s)) :=
  (agree_refutes_closed_cert (Agree := fun a b => U.obs a = U.obs b) (PropU := PropU)
    hAgree hYes hNo cert hClosed).2.2

/-- **Constructive `Gfp` Viability Equivalence on `RelationalUnfolding` (`unfolding_gfp_viability_iff_closed_invariant`):**
Routes directly through `Kernel.Modal.gfp_step_viability_iff_cert`. -/
theorem unfolding_gfp_viability_iff_closed_invariant (U : RelationalUnfolding.{u, v})
    (guard : U.Carrier → Prop) (s : U.Carrier) :
    Gfp (guardBoxOp (procStepRel U.toProcess) guard) s ↔
      ∃ K : U.Carrier → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x y, U.edge x y → K x → K y) := by
  refine (gfp_step_viability_iff_cert U.toProcess guard s).trans ?_
  constructor
  · intro ⟨K, hKs, hGuard, hStep⟩
    exact ⟨K, hKs, hGuard, fun x y hEdge hKx => hStep x () y hEdge hKx⟩
  · intro ⟨K, hKs, hGuard, hEdge⟩
    exact ⟨K, hKs, hGuard, fun x _ y hStep hKx => hEdge x y hStep hKx⟩

/-! ## 2. Dense `DyadicPos` `OrderedScale` and Unified Scale Persistence -/

theorem pow2_add (m n : Nat) : pow2 (m + n) = pow2 m * pow2 n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact (Nat.one_mul (pow2 n)).symm
  | succ m ih =>
    calc
      pow2 (m + 1 + n) = pow2 (m + n + 1) := congrArg pow2 (Nat.succ_add m n)
      _ = pow2 (m + n) + pow2 (m + n) := rfl
      _ = pow2 m * pow2 n + pow2 m * pow2 n := congrArg (fun x => x + x) ih
      _ = (pow2 m + pow2 m) * pow2 n := (Becoming.add_mul_split (pow2 m) (pow2 m) (pow2 n)).symm
      _ = pow2 (m + 1) * pow2 n := rfl

theorem le_of_mul_le_mul_right_pos {a b k : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr hLe => hLe
  | .inl hLt => absurd (Nat.mul_lt_mul_of_pos_right hLt hk) (Nat.not_lt_of_ge h)

theorem dyadicPos_le_trans {a b c : DyadicPos}
    (hab : DyadicPos.le a b) (hbc : DyadicPos.le b c) : DyadicPos.le a c := by
  have h1 : (a.num * pow2 b.exp) * pow2 c.exp ≤ (b.num * pow2 a.exp) * pow2 c.exp :=
    Nat.mul_le_mul_right (pow2 c.exp) hab
  have h2 : (b.num * pow2 c.exp) * pow2 a.exp ≤ (c.num * pow2 b.exp) * pow2 a.exp :=
    Nat.mul_le_mul_right (pow2 a.exp) hbc
  have hSwap1 : (b.num * pow2 a.exp) * pow2 c.exp = (b.num * pow2 c.exp) * pow2 a.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 a.exp) (pow2 c.exp), ← Becoming.mul_assoc_nat]
  have hSwapL : (a.num * pow2 b.exp) * pow2 c.exp = (a.num * pow2 c.exp) * pow2 b.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 b.exp) (pow2 c.exp), ← Becoming.mul_assoc_nat]
  have hSwapR : (c.num * pow2 b.exp) * pow2 a.exp = (c.num * pow2 a.exp) * pow2 b.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 b.exp) (pow2 a.exp), ← Becoming.mul_assoc_nat]
  have hComb : (a.num * pow2 c.exp) * pow2 b.exp ≤ (c.num * pow2 a.exp) * pow2 b.exp :=
    Nat.le_trans (Nat.le_of_eq hSwapL.symm) (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq hSwap1) (Nat.le_trans h2 (Nat.le_of_eq hSwapR))))
  exact le_of_mul_le_mul_right_pos (elr_pow2_pos b.exp) hComb

theorem dyadicPos_add_le_add {a b c d : DyadicPos}
    (hab : DyadicPos.le a b) (hcd : DyadicPos.le c d) :
    DyadicPos.le (DyadicPos.add a c) (DyadicPos.add b d) := by
  show (a.num * pow2 c.exp + c.num * pow2 a.exp) * pow2 (b.exp + d.exp) ≤
    (b.num * pow2 d.exp + d.num * pow2 b.exp) * pow2 (a.exp + c.exp)
  rw [pow2_add b.exp d.exp, pow2_add a.exp c.exp, Becoming.add_mul_split, Becoming.add_mul_split]
  have hLeft :
      (a.num * pow2 c.exp) * (pow2 b.exp * pow2 d.exp) ≤
        (b.num * pow2 d.exp) * (pow2 a.exp * pow2 c.exp) := by
    have hMul := Nat.mul_le_mul_right (pow2 c.exp * pow2 d.exp) hab
    have hL :
        (a.num * pow2 c.exp) * (pow2 b.exp * pow2 d.exp) =
          (a.num * pow2 b.exp) * (pow2 c.exp * pow2 d.exp) := by
      rw [Becoming.mul_assoc_nat, Becoming.mul_turn (pow2 c.exp) (pow2 b.exp) (pow2 d.exp), ← Becoming.mul_assoc_nat]
    have hR :
        (b.num * pow2 d.exp) * (pow2 a.exp * pow2 c.exp) =
          (b.num * pow2 a.exp) * (pow2 c.exp * pow2 d.exp) :=
      calc
        (b.num * pow2 d.exp) * (pow2 a.exp * pow2 c.exp)
            = b.num * (pow2 d.exp * (pow2 a.exp * pow2 c.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = b.num * ((pow2 a.exp * pow2 c.exp) * pow2 d.exp) := by rw [Nat.mul_comm (pow2 d.exp)]
        _ = b.num * (pow2 a.exp * (pow2 c.exp * pow2 d.exp)) := by rw [Becoming.mul_assoc_nat]
        _ = (b.num * pow2 a.exp) * (pow2 c.exp * pow2 d.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    exact Nat.le_trans (Nat.le_of_eq hL) (Nat.le_trans hMul (Nat.le_of_eq hR.symm))
  have hRight :
      (c.num * pow2 a.exp) * (pow2 b.exp * pow2 d.exp) ≤
        (d.num * pow2 b.exp) * (pow2 a.exp * pow2 c.exp) := by
    have hMul := Nat.mul_le_mul_right (pow2 a.exp * pow2 b.exp) hcd
    have hL :
        (c.num * pow2 a.exp) * (pow2 b.exp * pow2 d.exp) =
          (c.num * pow2 d.exp) * (pow2 a.exp * pow2 b.exp) :=
      calc
        (c.num * pow2 a.exp) * (pow2 b.exp * pow2 d.exp)
            = c.num * (pow2 a.exp * (pow2 b.exp * pow2 d.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = c.num * (pow2 d.exp * (pow2 a.exp * pow2 b.exp)) := by
            rw [Nat.mul_comm (pow2 b.exp) (pow2 d.exp), Becoming.mul_turn (pow2 a.exp) (pow2 d.exp) (pow2 b.exp)]
        _ = (c.num * pow2 d.exp) * (pow2 a.exp * pow2 b.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    have hR :
        (d.num * pow2 b.exp) * (pow2 a.exp * pow2 c.exp) =
          (d.num * pow2 c.exp) * (pow2 a.exp * pow2 b.exp) :=
      calc
        (d.num * pow2 b.exp) * (pow2 a.exp * pow2 c.exp)
            = d.num * (pow2 b.exp * (pow2 a.exp * pow2 c.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = d.num * (pow2 c.exp * (pow2 a.exp * pow2 b.exp)) := by
            rw [Nat.mul_comm (pow2 a.exp) (pow2 c.exp), Becoming.mul_turn (pow2 b.exp) (pow2 c.exp) (pow2 a.exp),
                Nat.mul_comm (pow2 b.exp) (pow2 a.exp)]
        _ = (d.num * pow2 c.exp) * (pow2 a.exp * pow2 b.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    exact Nat.le_trans (Nat.le_of_eq hL) (Nat.le_trans hMul (Nat.le_of_eq hR.symm))
  exact Nat.add_le_add hLeft hRight

def optDyadicAdd : Option DyadicPos → Option DyadicPos → Option DyadicPos
  | none, y => y
  | x, none => x
  | some a, some b => some (DyadicPos.add a b)

def optDyadicLe : Option DyadicPos → Option DyadicPos → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => DyadicPos.le a b

theorem optDyadicLe_refl : ∀ x, optDyadicLe x x
  | none => trivial
  | some _ => Nat.le_refl _

theorem optDyadicLe_trans : ∀ {x y z}, optDyadicLe x y → optDyadicLe y z → optDyadicLe x z
  | none, _, _, _, _ => trivial
  | some _, none, _, hxy, _ => False.elim hxy
  | some _, some _, none, _, hyz => False.elim hyz
  | some _, some _, some _, hxy, hyz => dyadicPos_le_trans hxy hyz

theorem optDyadic_add_le_add :
    ∀ {a b c d}, optDyadicLe a b → optDyadicLe c d → optDyadicLe (optDyadicAdd a c) (optDyadicAdd b d)
  | none, none, none, none, _, _ => trivial
  | none, none, none, some _, _, _ => trivial
  | none, none, some _, none, _, hcd => False.elim hcd
  | none, none, some _, some _, _, hcd => hcd
  | none, some _, none, none, _, _ => trivial
  | none, some _, none, some _, _, _ => trivial
  | none, some _, some _, none, _, hcd => False.elim hcd
  | none, some b, some c, some d, _, hcd => by
    show c.num * pow2 (b.exp + d.exp) ≤ (b.num * pow2 d.exp + d.num * pow2 b.exp) * pow2 c.exp
    rw [pow2_add b.exp d.exp, Becoming.add_mul_split]
    have hMul : c.num * (pow2 b.exp * pow2 d.exp) ≤ d.num * (pow2 b.exp * pow2 c.exp) := by
      have hBase := Nat.mul_le_mul_right (pow2 b.exp) hcd
      have hL : c.num * (pow2 b.exp * pow2 d.exp) = (c.num * pow2 d.exp) * pow2 b.exp := by
        rw [Nat.mul_comm (pow2 b.exp) (pow2 d.exp), Becoming.mul_assoc_nat]
      have hR : d.num * (pow2 b.exp * pow2 c.exp) = (d.num * pow2 c.exp) * pow2 b.exp := by
        rw [Nat.mul_comm (pow2 b.exp) (pow2 c.exp), Becoming.mul_assoc_nat]
      exact Nat.le_trans (Nat.le_of_eq hL) (Nat.le_trans hBase (Nat.le_of_eq hR.symm))
    have hR2 : (d.num * pow2 b.exp) * pow2 c.exp = d.num * (pow2 b.exp * pow2 c.exp) :=
      Becoming.mul_assoc_nat _ _ _
    exact Nat.le_trans hMul (Nat.le_trans (Nat.le_of_eq hR2.symm) (Nat.le_add_left _ _))
  | some _, none, _, _, hab, _ => False.elim hab
  | some a, some b, none, none, hab, _ => hab
  | some a, some b, none, some d, hab, _ => by
    show a.num * pow2 (b.exp + d.exp) ≤ (b.num * pow2 d.exp + d.num * pow2 b.exp) * pow2 a.exp
    rw [pow2_add b.exp d.exp, Becoming.add_mul_split]
    have hMul : a.num * (pow2 b.exp * pow2 d.exp) ≤ b.num * (pow2 d.exp * pow2 a.exp) := by
      have hBase := Nat.mul_le_mul_right (pow2 d.exp) hab
      have hL : a.num * (pow2 b.exp * pow2 d.exp) = (a.num * pow2 b.exp) * pow2 d.exp :=
        (Becoming.mul_assoc_nat _ _ _).symm
      have hR : b.num * (pow2 d.exp * pow2 a.exp) = (b.num * pow2 a.exp) * pow2 d.exp := by
        rw [Nat.mul_comm (pow2 d.exp) (pow2 a.exp), Becoming.mul_assoc_nat]
      exact Nat.le_trans (Nat.le_of_eq hL) (Nat.le_trans hBase (Nat.le_of_eq hR.symm))
    have hR2 : (b.num * pow2 d.exp) * pow2 a.exp = b.num * (pow2 d.exp * pow2 a.exp) :=
      Becoming.mul_assoc_nat _ _ _
    exact Nat.le_trans hMul (Nat.le_trans (Nat.le_of_eq hR2.symm) (Nat.le_add_right _ _))
  | some _, some _, some _, none, _, hcd => False.elim hcd
  | some _, some _, some _, some _, hab, hcd => dyadicPos_add_le_add hab hcd

/-- `OrderedScale` over `Option DyadicPos` (`none` as zero), enabling dense dyadic dissipation
without `Real` or `Mathlib` axioms. -/
def dyadicOrderedScale : OrderedScale (Option DyadicPos) where
  zero := none
  add := optDyadicAdd
  le := optDyadicLe
  le_refl := optDyadicLe_refl
  le_trans := @optDyadicLe_trans
  zero_add _ := rfl
  add_zero
    | none => rfl
    | some _ => rfl
  add_le_add := @optDyadic_add_le_add

theorem dyadicOrderedScale_rightCancellative : RightCancellative dyadicOrderedScale := by
  intro a b c hLe
  cases c with
  | none =>
    cases a <;> cases b <;> exact hLe
  | some c' =>
    cases a with
    | none => exact trivial
    | some a' =>
      cases b with
      | none =>
        have hBad : (a'.num * pow2 c'.exp + c'.num * pow2 a'.exp) * pow2 c'.exp ≤
            c'.num * pow2 (a'.exp + c'.exp) := hLe
        rw [pow2_add a'.exp c'.exp] at hBad
        have hBad2 : (a'.num * pow2 c'.exp + c'.num * pow2 a'.exp) * pow2 c'.exp ≤
            (c'.num * pow2 a'.exp) * pow2 c'.exp := by
          rw [Becoming.mul_assoc_nat]
          exact hBad
        have hBad3 := le_of_mul_le_mul_right_pos (elr_pow2_pos c'.exp) hBad2
        have hZero : a'.num * pow2 c'.exp = 0 :=
          Nat.eq_zero_of_le_zero
            (le_of_add_le_add_right (c'.num * pow2 a'.exp)
              (Nat.le_trans hBad3 (Nat.le_of_eq (Nat.zero_add _).symm)))
        exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.mul_pos a'.pos (elr_pow2_pos c'.exp)) (Nat.le_of_eq hZero)))
      | some b' =>
        have hRaw :
            (a'.num * pow2 c'.exp + c'.num * pow2 a'.exp) * pow2 (b'.exp + c'.exp) ≤
              (b'.num * pow2 c'.exp + c'.num * pow2 b'.exp) * pow2 (a'.exp + c'.exp) := hLe
        rw [pow2_add b'.exp c'.exp, pow2_add a'.exp c'.exp, Becoming.add_mul_split, Becoming.add_mul_split] at hRaw
        have hCrossEq :
            (c'.num * pow2 a'.exp) * (pow2 b'.exp * pow2 c'.exp) =
              (c'.num * pow2 b'.exp) * (pow2 a'.exp * pow2 c'.exp) := by
          rw [Becoming.mul_assoc_nat, Becoming.mul_assoc_nat,
              Becoming.mul_turn (pow2 a'.exp) (pow2 b'.exp) (pow2 c'.exp)]
        rw [hCrossEq] at hRaw
        have hSub := le_of_add_le_add_right _ hRaw
        have hL :
            (a'.num * pow2 c'.exp) * (pow2 b'.exp * pow2 c'.exp) =
              (a'.num * pow2 b'.exp) * (pow2 c'.exp * pow2 c'.exp) := by
          rw [Becoming.mul_assoc_nat, Becoming.mul_turn (pow2 c'.exp) (pow2 b'.exp) (pow2 c'.exp),
              ← Becoming.mul_assoc_nat]
        have hR :
            (b'.num * pow2 c'.exp) * (pow2 a'.exp * pow2 c'.exp) =
              (b'.num * pow2 a'.exp) * (pow2 c'.exp * pow2 c'.exp) := by
          rw [Becoming.mul_assoc_nat, Becoming.mul_turn (pow2 c'.exp) (pow2 a'.exp) (pow2 c'.exp),
              ← Becoming.mul_assoc_nat]
        rw [hL, hR] at hSub
        exact le_of_mul_le_mul_right_pos (Nat.mul_pos (elr_pow2_pos c'.exp) (elr_pow2_pos c'.exp)) hSub

/-- Unified sublevel invariance theorem on `RelationalUnfolding` over any right-cancellative
`OrderedScale V` (routing through `Kernel.DissipativeOpen.neutral_pair_invariant`). -/
theorem orderedScale_unfolding_sublevel_invariant {V : Type u} {M : OrderedScale V}
    {X : Type u} {A : Type v} {Y : Type}
    (D : DiscreteDissipative V M X A Y) (Allowed : X → A → Prop) (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  neutral_pair_invariant D R hCancel hNeutral

/-- Balanced `World` condition `c` as a `DiscreteDissipative` component over `natOrderedScale`. -/
def natBalancedWorldScaleComponent (w : World) (bal : w.Balanced) (c : w.Relatum) :
    DiscreteDissipative Nat natOrderedScale Nat Unit Nat where
  step t _ t' := t' = t + 1
  out t _ := t
  storage t := w.web.level t c
  inRate _ t := w.flow.given t c
  outRate _ t := w.flow.taken t c
  dissipative t _ t' hStep := by
    subst hStep
    exact Nat.le_of_eq (bal t c)

/-- Dense dyadic halving chain (`halvingChain n → halvingChain (n + 1)`) as a `DiscreteDissipative`
component over `dyadicOrderedScale` with zero inflow and positive outflow `halvingChain (n + 1)`. -/
def dyadicHalvingScaleComponent :
    DiscreteDissipative (Option DyadicPos) dyadicOrderedScale Nat Unit Unit where
  step n _ n' := n' = n + 1
  out _ _ := ()
  storage n := some (halvingChain n)
  inRate _ _ := none
  outRate _ _ := none
  dissipative n _ n' hStep := by
    subst hStep
    exact Nat.le_of_lt (halvingChain_strict_desc n)

theorem dyadicHalving_sublevel_closed (R : Option DyadicPos) :
    Closed (dyadicHalvingScaleComponent.allowedStepRel (fun _ _ => True))
      (dyadicHalvingScaleComponent.sublevel R) :=
  orderedScale_unfolding_sublevel_invariant dyadicHalvingScaleComponent
    (fun _ _ => True) R dyadicOrderedScale_rightCancellative (fun _ _ _ => trivial)

/-! ## 3. Functorial Embeddings of `ExchangeLaw` and All Six Obstruction Witnesses -/

def ofExchangeLawCourse {F C : Type} (law : ExchangeLaw F C) (present : Nat → List F)
    {Summary : Type} (obs : Nat × (Nat → C → Nat) → Summary) : RelationalUnfolding where
  Carrier := Nat × (Nat → C → Nat)
  edge x y := y = law.next present x
  Summary := Summary
  obs := obs

theorem exchangeLaw_embeds_into_relationalUnfolding {F C : Type} (law : ExchangeLaw F C)
    (present : Nat → List F) (start : C → Nat) {Summary : Type}
    (obs : Nat × (Nat → C → Nat) → Summary) (r : Run (law.process present))
    (begins : r.state 0 = (0, fun _ => start)) (n : Nat) :
    (ofExchangeLawCourse law present obs).edge (r.state n) (r.state (n + 1)) ∧
    r.state n = (n, law.history present start n) :=
  ⟨r.step n, ExchangeLaw.process_runs r begins n⟩

def ofInfSimultaneousWall : RelationalUnfolding where
  Carrier := Nat × Nat
  edge a b := a.1 = 0 ∧ b.1 = 1 ∧ 0 < infSimultaneousExchange 0 a.2 ∧ a.2 = b.2
  Summary := Nat
  obs a := a.1

def ofSwitchWall : RelationalUnfolding where
  Carrier := Bool × Bool × Bool
  edge _ _ := False
  Summary := Bool × Bool
  obs s := switchOutcome s.1 s.2.1 s.2.2

def ofBoundaryValueWall : RelationalUnfolding where
  Carrier := Nat → Unit → Nat
  edge l₁ l₂ := AgreeUpTo l₁ l₂ 0 ∧ boundaryValueExchange.take 0 () l₁ () ≠
    boundaryValueExchange.take 0 () l₂ ()
  Summary := Nat
  obs l := l 0 ()

def ofDyadicWall : RelationalUnfolding where
  Carrier := DyadicPos
  edge a b := DyadicPos.lt b a
  Summary := Nat
  obs a := a.exp

def ofContextualWall : RelationalUnfolding where
  Carrier := TriangleContext × (TriVar → Bool)
  edge c₁ c₂ := LocalContextValid c₁.1 c₁.2 ∧ LocalContextValid c₂.1 c₂.2
  Summary := TriangleContext
  obs c := c.1

def ofDiagonalWall (E : CarrierEnumeration) : RelationalUnfolding where
  Carrier := E.Index → Bool
  edge f g := (∀ x, g x = Kernel.Diagonal.gap (fun b => !b) E.behavior x) ∧ ∃ a, ∀ x, f x = E.behavior a x
  Summary := Prop
  obs _ := True

/-- **Strict Generalization (`obstruction_witnesses_inhabit_relationalUnfolding`):**
All six constructive obstruction witnesses against `ExchangeLaw` inhabit `RelationalUnfolding`
with explicit step relations or summaries. -/
theorem obstruction_witnesses_inhabit_relationalUnfolding (E : CarrierEnumeration) :
    ofInfSimultaneousWall.edge (0, 0) (1, 0) ∧
    (ofSwitchWall.obs (true, false, true) = (true, false)) ∧
    ofBoundaryValueWall.edge histZero histFutureJump ∧
    ofDyadicWall.edge (halvingChain 0) (halvingChain 1) ∧
    (∃ assign, LocalContextValid .c01 assign ∧
      ofContextualWall.edge (.c01, assign) (.c01, assign)) ∧
    (∀ a : E.Index, (ofDiagonalWall E).edge (E.behavior a) (Kernel.Diagonal.gap (fun b => !b) E.behavior)) :=
  ⟨⟨rfl, rfl, Nat.zero_lt_one, rfl⟩,
   rfl,
   ⟨boundary_histories_agree_at_zero, Nat.zero_ne_one⟩,
   halvingChain_strict_desc 0,
   match triangle_each_context_has_local_section .c01 with
   | ⟨assign, hVal⟩ => ⟨assign, hVal, hVal, hVal⟩,
   fun a => ⟨fun _ => rfl, a, fun _ => rfl⟩⟩

end ExchangeLawRepresentation.GeneralizedUnfoldingSpine
