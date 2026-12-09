import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.World
import Becoming.Reading
import Becoming.OverExchange
import Becoming.Transmission
import Becoming.Counterfactual
import Becoming.Frontier
import Becoming.Optimum
import Becoming.RegimeMargin
import ExchangeLawRepresentation.LocalExchangeCharacterization
import ExchangeLawRepresentation.RepresentationObstructionWalls
import ExchangeLawRepresentation.GeneralizedUnfoldingSpine
import ExchangeLawRepresentation.GrammarLiftingBoundary

/-!
# Ordered-Scale Lifting & Arbitrary-`ExchangeLaw` Closures (`OrderedScaleLifting`)

Two-layer `0`-axiom (`[]`), `Init`-only bridge atop `Becoming.Kernel.DissipativeOpen`
(`OrderedScale`, `Interchange`, `RightCancellative`, `DiscreteDissipative`, `Network`) and
`GeneralizedUnfoldingSpine.RelationalUnfolding`:

1. **Scale-Polymorphic Conservation Margin & Drawdown:**
   - `ScaleExchangeProfile` lifts any `RelationalUnfolding` carrying `OrderedScale V` quantities
     to `DiscreteDissipative V M`, deriving multi-step drawdown balance (`scale_drawdown_margin_le`)
     and positive-excess drain (`scale_excess_draw_margin`) once for all `Interchange` /
     `RightCancellative` scales.
   - Proves `dyadicOrderedScale_interchange` (via `OrderedScale.interchange_of_comm_assoc`),
     putting dense `dyadicOrderedScale` on equal footing with `natOrderedScale`.
2. **Scale-Polymorphic `Optimum` (`ScaleRising`, `ScaleRoom`, `ScaleMutualBest`, Frontier Drain):**
   - Lifts `Optimum.Rising`, `Optimum.Room`, `Optimum.Least`, `Web.optimum_broken_iff`, and
     `Optimum.mutual_beyond` conservation/drain bounds once onto arbitrary `OrderedScale V` with
     strict order `lt`, instantiating both discrete `natOrderedScale` and dense `dyadicOrderedScale`.
3. **Scale-Free Invariance vs. Archimedean Positive-Quantum Exhaustion (`RegimeMargin` Lift):**
   - Lifts `RegimeMargin.falls_at_most` / `not_before` (`scale_falls_at_most`) and
     `falls_or_bound` / `falls_within` (`scale_falls_or_bound`, `scale_falls_within`) once onto
     arbitrary `OrderedScale V`.
   - Cleanly separates **scale-free invariance** (instantiated on dense `dyadicOrderedScale` via
     `dyadicHalving_sublevel_closed` and `dyadic_zeno_scale_free_invariance`) from
     **Archimedean positive-quantum finite-time exhaustion** (instantiated on `natOrderedScale`
     via `nat_archimedean_threshold_drain`), plus concrete witnesses (`zenoLevel`, `halvingChain`)
     showing dense `dyadicOrderedScale` escapes fixed-quantum exhaustion, matching Wall 4.
4. **K3-Closed Arbitrary-`ExchangeLaw` Lifts:**
   - `Flow.no_new_dependence` lifted to `World.withRest` (`withRest_no_new_dependence`),
     `World.ReadOffExchange` (`readOffExchange_no_new_dependence`), and arbitrary feasible
     non-anticipating `ExchangeLaw`s (`exchangeLaw_no_new_dependence`).
   - `Optimum.optimum_beyond`, `Optimum.mutual_beyond`, and `Web.course_lost_iff` lifted to
     `(law.withAct part act).course present start` (`withAct_optimum_beyond`,
     `withAct_mutual_beyond`, `withAct_course_lost_iff`).
5. **Dual Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`):**
   - `scale_prefix_noncertification` (`FinitePrefixFirewall.agree_refutes_exact_classifier`) and
     `scale_dynamics_cannot_entail_normative` (`EvaluativeIndependence.Independent.cannot_entail`).
-/

namespace ExchangeLawRepresentation.OrderedScaleLifting

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.RepresentationObstructionWalls
open ExchangeLawRepresentation.GeneralizedUnfoldingSpine
open ExchangeLawRepresentation.GrammarLiftingBoundary

universe u v w

/-! ## 1. `dyadicOrderedScale` Interchange & Two-Layer `RelationalUnfolding` Bridge -/

theorem dyadicPos_add_comm (a b : DyadicPos) : DyadicPos.add a b = DyadicPos.add b a := by
  cases a with
  | mk na ea pa =>
    cases b with
    | mk nb eb pb =>
      have hNum : na * pow2 eb + nb * pow2 ea = nb * pow2 ea + na * pow2 eb :=
        Nat.add_comm _ _
      have hExp : ea + eb = eb + ea := Nat.add_comm ea eb
      show DyadicPos.mk (na * pow2 eb + nb * pow2 ea) (ea + eb) _ =
        DyadicPos.mk (nb * pow2 ea + na * pow2 eb) (eb + ea) _
      cases hNum
      cases hExp
      rfl

theorem dyadicPos_add_assoc (a b c : DyadicPos) :
    DyadicPos.add (DyadicPos.add a b) c = DyadicPos.add a (DyadicPos.add b c) := by
  cases a with
  | mk na ea pa =>
    cases b with
    | mk nb eb pb =>
      cases c with
      | mk nc ec pc =>
        have hNum :
            (na * pow2 eb + nb * pow2 ea) * pow2 ec + nc * pow2 (ea + eb) =
              na * pow2 (eb + ec) + (nb * pow2 ec + nc * pow2 eb) * pow2 ea := by
          rw [Becoming.add_mul_split, Becoming.add_mul_split, pow2_add eb ec, pow2_add ea eb]
          rw [Becoming.mul_assoc_nat na (pow2 eb) (pow2 ec)]
          rw [Becoming.mul_assoc_nat nb (pow2 ea) (pow2 ec)]
          rw [Becoming.mul_assoc_nat nb (pow2 ec) (pow2 ea)]
          rw [Nat.mul_comm (pow2 ea) (pow2 ec)]
          rw [Becoming.mul_assoc_nat nc (pow2 eb) (pow2 ea)]
          exact Nat.add_assoc _ _ _
        have hExp : ea + eb + ec = ea + (eb + ec) := Nat.add_assoc ea eb ec
        show DyadicPos.mk ((na * pow2 eb + nb * pow2 ea) * pow2 ec + nc * pow2 (ea + eb))
            (ea + eb + ec) _ =
          DyadicPos.mk (na * pow2 (eb + ec) + (nb * pow2 ec + nc * pow2 eb) * pow2 ea)
            (ea + (eb + ec)) _
        cases hNum
        cases hExp
        rfl

theorem dyadicOrderedScale_interchange : Interchange dyadicOrderedScale :=
  dyadicOrderedScale.interchange_of_comm_assoc
    (fun a b => by
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b' => rfl
      | some a' =>
        cases b with
        | none => rfl
        | some b' => exact congrArg some (dyadicPos_add_comm a' b'))
    (fun a b c => by
      cases a with
      | none => rfl
      | some a' =>
        cases b with
        | none => rfl
        | some b' =>
          cases c with
          | none => rfl
          | some c' => exact congrArg some (dyadicPos_add_assoc a' b' c'))

/-- Scale-equipped transition profile attached to a `RelationalUnfolding` `U` over an arbitrary
`OrderedScale V`. -/
structure ScaleExchangeProfile (V : Type u) (M : OrderedScale V) (U : RelationalUnfolding.{v, w}) where
  storage : U.Carrier → V
  inRate : U.Carrier → U.Carrier → V
  outRate : U.Carrier → U.Carrier → V
  dissipative : ∀ x y, U.edge x y →
    M.le (M.add (storage y) (outRate x y)) (M.add (storage x) (inRate x y))

/-- Exact `DiscreteDissipative` carrying step-specific `inRate` and `outRate` over `U.edge`. -/
def ScaleExchangeProfile.toPairedDiscrete {V : Type u} {M : OrderedScale V}
    {U : RelationalUnfolding.{v, w}} (P : ScaleExchangeProfile V M U) :
    DiscreteDissipative V M U.Carrier U.Carrier U.Carrier where
  step x u y := U.edge x y ∧ u = y
  out x _ := x
  storage := P.storage
  inRate u x := P.inRate x u
  outRate u x := P.outRate x u
  dissipative x u y h := by
    cases h.2
    exact P.dissipative x u h.1

/-- **Scale-Polymorphic Conservation Margin / Drawdown Balance (`scale_drawdown_margin_le`):**
Along any trajectory `x : Nat → U.Carrier` of `U.edge`, over ANY interchange `OrderedScale V`,
the end storage plus pooled outflow is at most the start storage plus pooled inflow. -/
theorem scale_drawdown_margin_le {V : Type u} {M : OrderedScale V} (hI : Interchange M)
    {U : RelationalUnfolding.{v, w}} (P : ScaleExchangeProfile V M U)
    (x : Nat → U.Carrier) (hRun : ∀ t, U.edge (x t) (x (t + 1))) (S n : Nat) :
    M.le
      (M.add (P.storage (x (S + n)))
        (M.sum (steps S n) (fun t => P.outRate (x t) (x (t + 1)))))
      (M.add (P.storage (x S))
        (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))) :=
  P.toPairedDiscrete.stretch_paired_le hI x (fun t => x (t + 1))
    (fun t => ⟨hRun t, rfl⟩) n S

/-- **Scale-Polymorphic Excess Drawdown Margin (`scale_excess_draw_margin`):**
Whenever each step's outflow exceeds its inflow by at least margin `δ t` (`inRate + δ ≤ outRate`),
end storage plus pooled margin `δ` is at most start storage (over any right-cancellative
interchange `OrderedScale V`, with zero subtraction). -/
theorem scale_excess_draw_margin {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {U : RelationalUnfolding.{v, w}} (P : ScaleExchangeProfile V M U)
    (x : Nat → U.Carrier) (δ : Nat → V)
    (hRun : ∀ t, U.edge (x t) (x (t + 1)))
    (hExcess : ∀ t, M.le (M.add (P.inRate (x t) (x (t + 1))) (δ t))
      (P.outRate (x t) (x (t + 1))))
    (S n : Nat) :
    M.le (M.add (P.storage (x (S + n))) (M.sum (steps S n) δ)) (P.storage (x S)) := by
  have hStretch := scale_drawdown_margin_le hI P x hRun S n
  have hSumSlack :
      M.le (M.add (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))
              (M.sum (steps S n) δ))
        (M.sum (steps S n) (fun t => P.outRate (x t) (x (t + 1)))) :=
    M.le_trans
      (M.le_of_eq (M.sum_add hI (fun t => P.inRate (x t) (x (t + 1))) δ (steps S n)).symm)
      (M.sum_le _ _ (steps S n) fun t _ => hExcess t)
  have hLeft :
      M.le (M.add (P.storage (x (S + n)))
              (M.add (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))
                (M.sum (steps S n) δ)))
        (M.add (P.storage (x S))
          (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))) :=
    M.le_trans (M.add_le_add (M.le_refl _) hSumSlack) hStretch
  have hAssoc :
      M.add (M.add (P.storage (x (S + n))) (M.sum (steps S n) δ))
          (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1)))) =
        M.add (P.storage (x (S + n)))
          (M.add (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))
            (M.sum (steps S n) δ)) := by
    rw [M.add_assoc_of_interchange hI,
      M.add_comm_of_interchange hI (M.sum (steps S n) δ)
        (M.sum (steps S n) (fun t => P.inRate (x t) (x (t + 1))))]
  exact hCancel (M.le_trans (M.le_of_eq hAssoc) hLeft)

/-- Scale-polymorphic sublevel invariance and `Modal.Gfp` viability on `RelationalUnfolding`. -/
theorem scale_sublevel_closed_gfp {V : Type u} {M : OrderedScale V}
    (hCancel : RightCancellative M) {U : RelationalUnfolding.{v, w}}
    (P : ScaleExchangeProfile V M U)
    (hNeutral : ∀ x y, U.edge x y → M.le (P.inRate x y) (P.outRate x y))
    (R : V) {guard : U.Carrier → Prop}
    (hSound : ∀ x, P.toPairedDiscrete.sublevel R x → guard x)
    {x₀ : U.Carrier} (hx₀ : P.toPairedDiscrete.sublevel R x₀) :
    Closed (P.toPairedDiscrete.allowedStepRel U.edge) (P.toPairedDiscrete.sublevel R) ∧
    Gfp (guardBoxOp (P.toPairedDiscrete.allowedStepRel U.edge) guard) x₀ :=
  ⟨neutral_pair_invariant P.toPairedDiscrete R hCancel hNeutral,
   (neutral_pair_gfp_viability P.toPairedDiscrete R hCancel hNeutral hSound hx₀).1⟩

/-! ## 2. Scale-Polymorphic `Optimum` (`ScaleRising`, `ScaleRoom`, `ScaleMutualBest`) -/

/-- Strict order companion for an `OrderedScale V` supporting total-preorder dichotomy and
order-compatibility without requiring subtraction or `Nat`. -/
structure ScaleStrict {V : Type u} (M : OrderedScale V) (lt : V → V → Prop) where
  le_of_lt : ∀ {a b : V}, lt a b → M.le a b
  not_lt_of_le : ∀ {a b : V}, M.le a b → ¬ lt b a
  le_or_lt : ∀ a b : V, M.le a b ∨ lt b a
  lt_of_le_of_lt : ∀ {a b c : V}, M.le a b → lt b c → lt a c

def natScaleStrict : ScaleStrict natOrderedScale Nat.lt where
  le_of_lt := Nat.le_of_lt
  not_lt_of_le := Nat.not_lt_of_ge
  le_or_lt := Nat.le_or_gt
  lt_of_le_of_lt := Nat.lt_of_le_of_lt

def optDyadicLt : Option DyadicPos → Option DyadicPos → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some a, some b => DyadicPos.lt a b

theorem dyadicPos_lt_of_le_of_lt {a b c : DyadicPos}
    (hab : DyadicPos.le a b) (hbc : DyadicPos.lt b c) : DyadicPos.lt a c := by
  have h1 : (a.num * pow2 b.exp) * pow2 c.exp ≤ (b.num * pow2 a.exp) * pow2 c.exp :=
    Nat.mul_le_mul_right (pow2 c.exp) hab
  have h2 : (b.num * pow2 c.exp) * pow2 a.exp < (c.num * pow2 b.exp) * pow2 a.exp :=
    Nat.mul_lt_mul_of_pos_right hbc (elr_pow2_pos a.exp)
  have hSwap1 : (b.num * pow2 a.exp) * pow2 c.exp = (b.num * pow2 c.exp) * pow2 a.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 a.exp) (pow2 c.exp), ← Becoming.mul_assoc_nat]
  have hSwapL : (a.num * pow2 b.exp) * pow2 c.exp = (a.num * pow2 c.exp) * pow2 b.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 b.exp) (pow2 c.exp), ← Becoming.mul_assoc_nat]
  have hSwapR : (c.num * pow2 b.exp) * pow2 a.exp = (c.num * pow2 a.exp) * pow2 b.exp := by
    rw [Becoming.mul_assoc_nat, Nat.mul_comm (pow2 b.exp) (pow2 a.exp), ← Becoming.mul_assoc_nat]
  have hComb : (a.num * pow2 c.exp) * pow2 b.exp < (c.num * pow2 a.exp) * pow2 b.exp :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq hSwapL.symm)
      (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.le_of_eq hSwap1)
        (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq hSwapR))))
  cases Nat.lt_or_ge (a.num * pow2 c.exp) (c.num * pow2 a.exp) with
  | inl hLt => exact hLt
  | inr hGe => exact absurd (Nat.mul_le_mul_right (pow2 b.exp) hGe) (Nat.not_le_of_gt hComb)

def dyadicScaleStrict : ScaleStrict dyadicOrderedScale optDyadicLt where
  le_of_lt {a b} hLt := by
    cases a with
    | none => exact trivial
    | some a' =>
      cases b with
      | none => exact False.elim hLt
      | some b' => exact Nat.le_of_lt hLt
  not_lt_of_le {a b} hLe hLt := by
    cases a with
    | none =>
      cases b with
      | none => exact hLt
      | some _ => exact hLt
    | some a' =>
      cases b with
      | none => exact False.elim hLe
      | some b' => exact Nat.not_lt_of_ge hLe hLt
  le_or_lt a b := by
    cases a with
    | none => exact .inl trivial
    | some a' =>
      cases b with
      | none => exact .inr trivial
      | some b' =>
        cases Nat.lt_or_ge (b'.num * pow2 a'.exp) (a'.num * pow2 b'.exp) with
        | inl hLt => exact .inr hLt
        | inr hGe => exact .inl hGe
  lt_of_le_of_lt {a b c} hab hbc := by
    cases a with
    | none =>
      cases b with
      | none => exact hbc
      | some _ =>
        cases c with
        | none => exact False.elim hbc
        | some _ => trivial
    | some a' =>
      cases b with
      | none => exact False.elim hab
      | some b' =>
        cases c with
        | none => exact False.elim hbc
        | some c' => exact dyadicPos_lt_of_le_of_lt hab hbc

def ScaleExceeds {V : Type u} {C : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (ds : List C) (o' o : C → V) : Prop :=
  (∀ c, c ∈ ds → M.le (o c) (o' c)) ∧ ∃ c, c ∈ ds ∧ lt (o c) (o' c)

def ScaleRising {V : Type u} {C : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (ds : List C) (better : (C → V) → (C → V) → Prop) : Prop :=
  ∀ o o', ScaleExceeds M lt ds o' o → better o' o

def ScaleRoom {V : Type u} {C : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (ds rest : List C) (eligible : (C → V) → Prop) : Prop :=
  ∀ o o', eligible o → eligible o' → ∀ c, c ∈ rest → lt (o' c) (o c) →
    ∃ o'', eligible o'' ∧ ScaleExceeds M lt ds o'' o

def ScaleLeast {V : Type u} {C : Type} (M : OrderedScale V) (rest : List C)
    (eligible : (C → V) → Prop) (o : C → V) : Prop :=
  ∀ c, c ∈ rest → ∀ o', eligible o' → M.le (o c) (o' c)

/-- **Scale-Polymorphic `Optimum.least_of_room` (`scale_optimum_least_of_room`):**
Over ANY `OrderedScale V` with `ScaleStrict`, every `Requirement.Frontier` optimum of a
`ScaleRising` order with `ScaleRoom` stands at the least level on every condition in `rest`. -/
theorem scale_optimum_least_of_room {V : Type u} {C : Type} {M : OrderedScale V} {lt : V → V → Prop}
    (S : ScaleStrict M lt) {ds rest : List C} {eligible : (C → V) → Prop}
    {better : (C → V) → (C → V) → Prop}
    (hRising : ScaleRising M lt ds better) (hRoom : ScaleRoom M lt ds rest eligible)
    {o : C → V} (hOpt : Requirement.Frontier eligible better o) :
    ScaleLeast M rest eligible o :=
  fun c mem o' hElig' =>
    match S.le_or_lt (o c) (o' c) with
    | .inl hLe => hLe
    | .inr hLt =>
      match hRoom o o' hOpt.1 hElig' c mem hLt with
      | ⟨o'', hElig'', hExc⟩ => absurd (hRising o o'' hExc) (hOpt.2 o'' hElig'')

/-- **Scale-Polymorphic `Web.optimum_broken_iff` (`scale_optimum_broken_iff`):**
Over ANY `OrderedScale V` with `ScaleStrict`, a beyond-condition breaks below `need c` at a
`ScaleRising` optimum with `ScaleRoom` iff some eligible outcome falls below `need c`. -/
theorem scale_optimum_broken_iff {V : Type u} {C : Type} {M : OrderedScale V} {lt : V → V → Prop}
    (S : ScaleStrict M lt) {ds rest : List C} {eligible : (C → V) → Prop}
    {better : (C → V) → (C → V) → Prop}
    (hRising : ScaleRising M lt ds better) (hRoom : ScaleRoom M lt ds rest eligible)
    {o : C → V} (hOpt : Requirement.Frontier eligible better o)
    (need : C → V) {c : C} (mem : c ∈ rest) :
    lt (o c) (need c) ↔ ∃ o', eligible o' ∧ lt (o' c) (need c) :=
  ⟨fun hLt => ⟨o, hOpt.1, hLt⟩,
   fun ⟨o', hElig', hLt⟩ =>
     S.lt_of_le_of_lt (scale_optimum_least_of_room S hRising hRoom hOpt c mem o' hElig') hLt⟩

/-- Helper splitting a scale pool `M.sum` along a boolean filter `part : F → Bool` over any
`Interchange` scale `M`. -/
theorem scale_sum_split {V : Type u} {F : Type} (M : OrderedScale V) (hI : Interchange M)
    (part : F → Bool) (q : F → V) :
    ∀ fs : List F,
      M.sum fs q = M.add (M.sum fs fun h => bif part h then q h else M.zero)
        (M.sum fs fun h => bif part h then M.zero else q h)
  | [] => (M.zero_add M.zero).symm
  | h :: fs => by
    have ih := scale_sum_split M hI part q fs
    have hTerm :
        q h = M.add (bif part h then q h else M.zero) (bif part h then M.zero else q h) := by
      cases part h
      · exact (M.zero_add (q h)).symm
      · exact (M.add_zero (q h)).symm
    show M.add (q h) (M.sum fs q) =
      M.add (M.add (bif part h then q h else M.zero)
          (M.sum fs fun k => bif part k then q k else M.zero))
        (M.add (bif part h then M.zero else q h)
          (M.sum fs fun k => bif part k then M.zero else q k))
    rw [ih]
    conv_lhs => rw [hTerm]
    exact hI _ _ _ _

/-- Scale-polymorphic mutual-best conservation/capacity profile over an `OrderedScale V`. -/
structure ScaleMutualProfile {V : Type u} {F C : Type} (M : OrderedScale V)
    (present : List F) (optimizer : F → Bool) (cap : F → C → V)
    (before next : C → V) (take give : F → C → V) : Prop where
  balances : ∀ c,
    M.add (next c) (M.sum present (fun h => take h c)) =
      M.add (before c) (M.sum present (fun h => give h c))
  within_cap : ∀ h, h ∈ present → optimizer h = true → ∀ c, M.le (take h c) (cap h c)
  beyond_zero_give : ∀ h, h ∈ present → optimizer h = true → ∀ c, give h c = M.zero

/-- **Scale-Polymorphic `Optimum.mutual_beyond` Drain Bound (`scale_mutual_beyond_drain_le`):**
Over ANY interchange `OrderedScale V` (discrete `Nat` or dense `dyadicOrderedScale`), when every
optimizer acts within `cap` and gives `M.zero` to `c` beyond its family, `before c + restGiven c`
is bounded above by `next c + (restTaken c + jointCap c)`. -/
theorem scale_mutual_beyond_drain_le {V : Type u} {F C : Type} {M : OrderedScale V}
    (hI : Interchange M) {present : List F} {optimizer : F → Bool} {cap : F → C → V}
    {before next : C → V} {take give : F → C → V}
    (hProf : ScaleMutualProfile M present optimizer cap before next take give) (c : C) :
    M.le
      (M.add (before c) (M.sum present fun h => bif optimizer h then M.zero else give h c))
      (M.add (next c)
        (M.add
          (M.sum present fun h => bif optimizer h then M.zero else take h c)
          (M.sum present fun h => bif optimizer h then cap h c else M.zero))) := by
  have hTakeSplit := scale_sum_split M hI optimizer (fun h => take h c) present
  have hGiveSplit := scale_sum_split M hI optimizer (fun h => give h c) present
  have hOptGiveZero :
      (M.sum present fun h => bif optimizer h then give h c else M.zero) = M.zero := by
    clear hTakeSplit hGiveSplit
    induction present with
    | nil => rfl
    | cons a l ih =>
      have hHead : (bif optimizer a then give a c else M.zero) = M.zero := by
        cases hOptA : optimizer a
        · rfl
        · exact hProf.beyond_zero_give a (.head l) hOptA c
      have hTail := ih
        ⟨fun x => hProf.balances x,
         fun h mem hO x => hProf.within_cap h (.tail a mem) hO x,
         fun h mem hO x => hProf.beyond_zero_give h (.tail a mem) hO x⟩
      show M.add (bif optimizer a then give a c else M.zero)
          (M.sum l fun h => bif optimizer h then give h c else M.zero) = M.zero
      rw [hHead, hTail, M.zero_add]
  have hOptTakeCap :
      M.le (M.sum present fun h => bif optimizer h then take h c else M.zero)
        (M.sum present fun h => bif optimizer h then cap h c else M.zero) :=
    M.sum_le _ _ present fun h mem => by
      cases hOpt : optimizer h
      · exact M.le_refl M.zero
      · exact hProf.within_cap h mem hOpt c
  have hBalEq := (hProf.balances c).symm
  rw [hGiveSplit, hOptGiveZero, M.zero_add, hTakeSplit] at hBalEq
  have hLhs := M.le_of_eq hBalEq
  have hSwap :
      M.add (next c)
          (M.add (M.sum present fun h => bif optimizer h then take h c else M.zero)
            (M.sum present fun h => bif optimizer h then M.zero else take h c)) =
        M.add (next c)
          (M.add (M.sum present fun h => bif optimizer h then M.zero else take h c)
            (M.sum present fun h => bif optimizer h then take h c else M.zero)) :=
    congrArg (M.add (next c)) (M.add_comm_of_interchange hI _ _)
  exact M.le_trans hLhs
    (M.le_trans (M.le_of_eq hSwap)
      (M.add_le_add (M.le_refl _) (M.add_le_add (M.le_refl _) hOptTakeCap)))

/-! ## 3. `RegimeMargin` Lift: Scale-Free Invariance vs. Archimedean Exhaustion -/

/-- **Scale-Polymorphic `RegimeMargin.falls_at_most` (`scale_falls_at_most`):**
Over ANY right-cancellative interchange `OrderedScale V`, if each step above `b` falls by at most
`d` (`M.le M.zero d`), then while `b + n·d ≤ x` the orbit stays at or above `b` and falls by at
most `n·d`. -/
theorem scale_falls_at_most {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {f : V → V} {b d x : V} (hZeroLe : M.le M.zero d)
    (hSlow : ∀ y, M.le b y → M.le y (M.add (f y) d)) :
    ∀ n : Nat, M.le (M.add b (M.times n d)) x →
      M.le b (Law.orbit f x n) ∧ M.le x (M.add (Law.orbit f x n) (M.times n d))
  | 0, hEarly =>
    ⟨M.le_trans (M.le_of_eq (M.add_zero b).symm) hEarly,
     M.le_of_eq (M.add_zero x).symm⟩
  | n + 1, hEarly => by
    have hTimesMono : M.le (M.times n d) (M.times (n + 1) d) :=
      M.le_trans (M.le_of_eq (M.add_zero (M.times n d)).symm)
        (M.add_le_add (M.le_refl _) hZeroLe)
    have hEarlier : M.le (M.add b (M.times n d)) x :=
      M.le_trans (M.add_le_add (M.le_refl b) hTimesMono) hEarly
    match scale_falls_at_most hI hCancel hZeroLe hSlow n hEarlier with
    | ⟨hAbove, hFell⟩ =>
      have hStep := hSlow (Law.orbit f x n) hAbove
      have hTotal : M.le x (M.add (Law.orbit f x (n + 1)) (M.times (n + 1) d)) := by
        have h1 : M.le x (M.add (M.add (Law.orbit f x (n + 1)) d) (M.times n d)) :=
          M.le_trans hFell (M.add_le_add hStep (M.le_refl _))
        have hEq :
            M.add (M.add (Law.orbit f x (n + 1)) d) (M.times n d) =
              M.add (Law.orbit f x (n + 1)) (M.times (n + 1) d) := by
          show M.add (M.add (Law.orbit f x (n + 1)) d) (M.times n d) =
            M.add (Law.orbit f x (n + 1)) (M.add (M.times n d) d)
          rw [M.add_assoc_of_interchange hI,
            M.add_comm_of_interchange hI d (M.times n d)]
        exact M.le_trans h1 (M.le_of_eq hEq)
      have hComb : M.le (M.add b (M.times (n + 1) d))
          (M.add (Law.orbit f x (n + 1)) (M.times (n + 1) d)) :=
        M.le_trans hEarly hTotal
      exact ⟨hCancel hComb, hTotal⟩

/-- **Scale-Polymorphic `RegimeMargin.falls_or_bound` (`scale_falls_or_bound`):**
Over ANY interchange `OrderedScale V` with `ScaleStrict`, if every step from `b` or above drops by
at least `d`, then at every step `n` either the orbit has already dropped below `b`, or it stays
at or above `b` having dropped by at least `n·d`. -/
theorem scale_falls_or_bound {V : Type u} {M : OrderedScale V} {lt : V → V → Prop}
    (hI : Interchange M) (S : ScaleStrict M lt)
    {f : V → V} {b d x : V}
    (hDrop : ∀ y, M.le b y → M.le (M.add (f y) d) y) :
    ∀ n : Nat,
      (∃ k, k ≤ n ∧ lt (Law.orbit f x k) b) ∨
        (M.le (M.add (Law.orbit f x n) (M.times n d)) x ∧ M.le b (Law.orbit f x n))
  | 0 =>
    match S.le_or_lt b x with
    | .inl hGe => .inr ⟨M.le_of_eq (M.add_zero x), hGe⟩
    | .inr hLt => .inl ⟨0, Nat.le_refl 0, hLt⟩
  | n + 1 =>
    match scale_falls_or_bound hI S hDrop n with
    | .inl ⟨k, kle, hLt⟩ => .inl ⟨k, Nat.le_succ_of_le kle, hLt⟩
    | .inr ⟨hBound, hAbove⟩ =>
      match S.le_or_lt b (Law.orbit f x (n + 1)) with
      | .inr hLt => .inl ⟨n + 1, Nat.le_refl (n + 1), hLt⟩
      | .inl hGe => by
        have hStep := hDrop (Law.orbit f x n) hAbove
        have hEq :
            M.add (Law.orbit f x (n + 1)) (M.times (n + 1) d) =
              M.add (M.add (Law.orbit f x (n + 1)) d) (M.times n d) := by
          show M.add (Law.orbit f x (n + 1)) (M.add (M.times n d) d) =
            M.add (M.add (Law.orbit f x (n + 1)) d) (M.times n d)
          rw [M.add_assoc_of_interchange hI,
            M.add_comm_of_interchange hI (M.times n d) d]
        have hNextBound : M.le (M.add (Law.orbit f x (n + 1)) (M.times (n + 1) d)) x :=
          M.le_trans (M.le_of_eq hEq)
            (M.le_trans (M.add_le_add hStep (M.le_refl (M.times n d))) hBound)
        exact .inr ⟨hNextBound, hGe⟩

/-- **Scale-Polymorphic `RegimeMargin.falls_within` (`scale_falls_within`):**
Whenever `x < b + n·d` under `hDrop`, the orbit drops below `b` within `n` steps. -/
theorem scale_falls_within {V : Type u} {M : OrderedScale V} {lt : V → V → Prop}
    (hI : Interchange M) (S : ScaleStrict M lt)
    {f : V → V} {b d x : V}
    (hDrop : ∀ y, M.le b y → M.le (M.add (f y) d) y)
    (hLate : lt x (M.add b (M.times n d))) :
    ∃ k, k ≤ n ∧ lt (Law.orbit f x k) b :=
  match scale_falls_or_bound hI S hDrop n with
  | .inl hHit => hHit
  | .inr ⟨hBound, hAbove⟩ =>
    False.elim (S.not_lt_of_le (M.le_trans (M.add_le_add hAbove (M.le_refl (M.times n d))) hBound) hLate)

/-- Archimedean positive-quantum exhaustion property on an ordered scale. -/
def ArchimedeanScale {V : Type u} (M : OrderedScale V) (lt : V → V → Prop) : Prop :=
  ∀ x b d : V, lt M.zero d → ∃ n : Nat, lt x (M.add b (M.times n d))

theorem nat_times_eq_mul (n d : Nat) : natOrderedScale.times n d = n * d := by
  induction n with
  | zero => exact (Nat.zero_mul d).symm
  | succ n ih =>
    show natOrderedScale.times n d + d = (n + 1) * d
    rw [ih, Nat.succ_mul]

/-- `natOrderedScale` is Archimedean (`0`-axiom witness at `n = x + 1`). -/
theorem natOrderedScale_archimedean : ArchimedeanScale natOrderedScale Nat.lt := by
  intro x b d hd
  refine ⟨x + 1, ?_⟩
  rw [nat_times_eq_mul]
  have hMul : x + 1 ≤ (x + 1) * d := by
    have h1 := Nat.mul_le_mul_left (x + 1) hd
    rw [Nat.mul_one] at h1
    exact h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left x b))
    (Nat.add_le_add_left hMul b)

/-- **Archimedean Finite-Time Threshold Drain on `Nat` (`nat_archimedean_threshold_drain`):**
Every `Nat` step law dropping by at least a positive quantum `0 < d` above `b` exhausts below `b`
in at most `x + 1` steps. -/
theorem nat_archimedean_threshold_drain {f : Nat → Nat} {b d x : Nat} (hd : 0 < d)
    (hDrop : ∀ y, b ≤ y → f y + d ≤ y) :
    ∃ k, k ≤ x + 1 ∧ Law.orbit f x k < b := by
  have hMul : x + 1 ≤ (x + 1) * d := by
    have h1 := Nat.mul_le_mul_left (x + 1) hd
    rw [Nat.mul_one] at h1
    exact h1
  have hLate : x < b + natOrderedScale.times (x + 1) d := by
    rw [nat_times_eq_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left x b))
      (Nat.add_le_add_left hMul b)
  exact scale_falls_within natOrderedScale_interchange natScaleStrict hDrop hLate

/-- Dense dyadic Zeno level `(2^n + 1) / 2^(n + 1) = 1/2 + 1/2^(n + 1)`. -/
def zenoLevel (n : Nat) : DyadicPos where
  num := pow2 n + 1
  exp := n + 1
  pos := Nat.succ_pos (pow2 n)

theorem zenoLevel_strict_desc (n : Nat) : DyadicPos.lt (zenoLevel (n + 1)) (zenoLevel n) := by
  show (pow2 (n + 1) + 1) * pow2 (n + 1) < (pow2 n + 1) * pow2 (n + 2)
  have hExp : pow2 (n + 2) = pow2 (n + 1) + pow2 (n + 1) := rfl
  have hPow : pow2 (n + 1) = pow2 n + pow2 n := rfl
  rw [Becoming.add_mul_split (pow2 (n + 1)) 1 (pow2 (n + 1)), Nat.one_mul]
  rw [Becoming.add_mul_split (pow2 n) 1 (pow2 (n + 2)), Nat.one_mul]
  have hEq : pow2 (n + 1) * pow2 (n + 1) = pow2 n * pow2 (n + 2) := by
    rw [← pow2_add (n + 1) (n + 1), ← pow2_add n (n + 2)]
    exact congrArg pow2 (by
      calc n + 1 + (n + 1) = (n + 1 + n) + 1 := (Nat.add_assoc (n + 1) n 1).symm
        _ = (n + n + 1) + 1 := congrArg (· + 1) (Nat.add_right_comm n 1 n)
        _ = n + (n + 2) := Nat.add_assoc n n 2)
  rw [hEq]
  exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right (elr_pow2_pos (n + 1))) _

theorem zenoLevel_above_half (n : Nat) : DyadicPos.lt (halvingChain 1) (zenoLevel n) := by
  show 1 * pow2 (n + 1) < (pow2 n + 1) * pow2 1
  rw [Nat.one_mul]
  have hTwo : pow2 1 = 2 := rfl
  have hSucc : pow2 (n + 1) = pow2 n + pow2 n := rfl
  rw [hTwo, Becoming.add_mul_split, Nat.one_mul]
  have hMul2 : pow2 n * 2 = pow2 n + pow2 n := Nat.mul_two (pow2 n)
  rw [hSucc, hMul2]
  exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)

def dyadicZenoComponent :
    DiscreteDissipative (Option DyadicPos) dyadicOrderedScale Nat Unit Unit where
  step n _ n' := n' = n + 1
  out _ _ := ()
  storage n := some (zenoLevel n)
  inRate _ _ := none
  outRate _ _ := none
  dissipative n _ n' hStep := by
    subst hStep
    exact Nat.le_of_lt (zenoLevel_strict_desc n)

/-- **Scale-Free Invariance vs. Dense Non-Exhaustion Witness (`dyadic_zeno_scale_free_invariance`):**
Over `dyadicOrderedScale`, (1) `dyadicZenoComponent` sublevel invariance (`Modal.Closed`) holds
universally (scale-free), (2) `zenoLevel` descends strictly at every step, yet (3) `zenoLevel n`
stays strictly above `1/2` (`halvingChain 1`) for EVERY finite `n : Nat`, escaping finite-time
exhaustion below `1/2`. -/
theorem dyadic_zeno_scale_free_invariance (R : Option DyadicPos) :
    Closed (dyadicZenoComponent.allowedStepRel (fun _ _ => True)) (dyadicZenoComponent.sublevel R) ∧
    (∀ n : Nat, DyadicPos.lt (zenoLevel (n + 1)) (zenoLevel n)) ∧
    (∀ n : Nat, ¬ optDyadicLe (some (zenoLevel n)) (some (halvingChain 1))) :=
  ⟨neutral_pair_invariant dyadicZenoComponent R dyadicOrderedScale_rightCancellative
      (fun _ _ _ => trivial),
   zenoLevel_strict_desc,
   fun n hLe => dyadicScaleStrict.not_lt_of_le hLe (zenoLevel_above_half n)⟩

/-- **Dense `dyadicOrderedScale` Escapes Any Uniform Positive Quantum (`dyadic_halving_escapes_fixed_quantum`):**
Matching Wall 4, for every positive dyadic quantum `q : DyadicPos`, `halvingChain` eventually drops
strictly below `q` (`q.exp + 1`), so no fixed positive quantum bounds its step decrements. -/
theorem dyadic_halving_escapes_fixed_quantum (q : DyadicPos) :
    ∃ n : Nat, DyadicPos.lt (halvingChain n) q := by
  refine ⟨q.exp + 1, ?_⟩
  show 1 * pow2 q.exp < q.num * pow2 (q.exp + 1)
  have hSucc : pow2 (q.exp + 1) = pow2 q.exp + pow2 q.exp := rfl
  rw [Nat.one_mul, hSucc]
  have hDouble : pow2 q.exp < pow2 q.exp + pow2 q.exp := Nat.lt_add_of_pos_right (elr_pow2_pos q.exp)
  have hNum : pow2 q.exp + pow2 q.exp ≤ q.num * (pow2 q.exp + pow2 q.exp) := by
    have h1 := Nat.mul_le_mul_right (pow2 q.exp + pow2 q.exp) q.pos
    rw [Nat.one_mul] at h1
    exact h1
  exact Nat.lt_of_lt_of_le hDouble hNum

/-! ## 4. K3-Closed Arbitrary-`ExchangeLaw` Lifts -/

/-- **K3 Lift 1a (`withRest_no_new_dependence`):** `Flow.no_new_dependence` lifted to `w.withRest`
for EVERY `w : World`, with `World.withRest_balanced` discharging the balance premise automatically. -/
theorem withRest_no_new_dependence (w : World) {t : Nat} {x c : w.withRest.Relatum}
    (inherits : ∀ g, w.withRest.flow.DescendsAt w.withRest.web t x g →
      w.withRest.web.InheritsAt t x g c)
    (none : ∀ g, g ∈ w.withRest.flow.present t → ¬ w.withRest.web.requires t g c)
    (comes : w.withRest.web.ComesToStand t x) :
    ¬ w.withRest.web.requires (t + 1) x c :=
  Flow.no_new_dependence (World.withRest_balanced t x) inherits none comes

/-- **K3 Lift 1b (`readOffExchange_no_new_dependence`):** `Flow.no_new_dependence` lifted to every
world `read : w.ReadOffExchange` read off a relation of exchange, pairing `read.dependent` with
no-new-dependence. -/
theorem readOffExchange_no_new_dependence {w : World} (read : w.ReadOffExchange)
    {t : Nat} {x c : w.withRest.Relatum}
    (inherits : ∀ g, w.withRest.flow.DescendsAt w.withRest.web t x g →
      w.withRest.web.InheritsAt t x g c)
    (none : ∀ g, g ∈ w.withRest.flow.present t → ¬ w.withRest.web.requires t g c)
    (comes : w.withRest.web.ComesToStand t x) :
    w.withRest.Dependent ∧ ¬ w.withRest.web.requires (t + 1) x c :=
  ⟨read.dependent, withRest_no_new_dependence w inherits none comes⟩

/-- **K3 Lift 1c (`exchangeLaw_no_new_dependence`):** `Flow.no_new_dependence` lifted directly to
ANY feasible non-anticipating `ExchangeLaw R R` course. -/
theorem exchangeLaw_no_new_dependence {R : Type} (law : ExchangeLaw R R) (W : Web R R)
    (present : Nat → List R) (start : R → Nat)
    (na : law.Nonanticipating) (feasible : law.Feasible present start)
    {t : Nat} {x c : R}
    (inherits : ∀ g, (law.course present start).DescendsAt (W.withLevel (law.levels present start)) t x g →
      (W.withLevel (law.levels present start)).InheritsAt t x g c)
    (none : ∀ g, g ∈ present t → ¬ W.requires t g c)
    (comes : (W.withLevel (law.levels present start)).ComesToStand t x) :
    ¬ W.requires (t + 1) x c :=
  Flow.no_new_dependence
    ((ExchangeLaw.course_balances_iff na W).mpr feasible t x)
    inherits none comes

theorem withAct_restGiven_eq {F C : Type} (law act : ExchangeLaw F C)
    (part : F → Bool) (present : Nat → List F) (start : C → Nat) (t : Nat) (c : C) :
    ((law.withAct part act).course present start).restGiven part t c =
      total (present t) fun h =>
        bif part h then 0 else law.give t h ((law.withAct part act).levels present start) c :=
  total_congr (fun h => by
    show (bif part h then 0 else bif part h then act.give _ _ _ _ else law.give _ _ _ _) =
      (bif part h then 0 else law.give _ _ _ _)
    cases part h <;> rfl) (present t)

theorem withAct_restTaken_eq {F C : Type} (law act : ExchangeLaw F C)
    (part : F → Bool) (present : Nat → List F) (start : C → Nat) (t : Nat) (c : C) :
    ((law.withAct part act).course present start).restTaken part t c =
      total (present t) fun h =>
        bif part h then 0 else law.take t h ((law.withAct part act).levels present start) c :=
  total_congr (fun h => by
    show (bif part h then 0 else bif part h then act.take _ _ _ _ else law.take _ _ _ _) =
      (bif part h then 0 else law.take _ _ _ _)
    cases part h <;> rfl) (present t)

/-- **K3 Lift 2a (`withAct_optimum_beyond`):** `Optimum.optimum_beyond` lifted directly to
`(law.withAct part act).course present start`, showing `act` cancels out of `restGiven`/`restTaken`. -/
theorem withAct_optimum_beyond {F C : Type} [DecidableEq F] [DecidableEq C]
    (law act : ExchangeLaw F C) (part : F → Bool) (present : Nat → List F) (start : C → Nat)
    (cap : F → C → Nat) (ds rest : List C) (better : (C → Nat) → (C → Nat) → Prop) {t : Nat}
    (distinct : Distinct (present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (rising : Optimum.Rising ds better)
    (optimum : Requirement.Frontier
      (((law.withAct part act).course present start).Outcome part
        ((law.withAct part act).levels present start t) cap (ds ++ rest) t)
      better ((law.withAct part act).levels present start (t + 1)))
    {c : C} (mem : c ∈ rest) :
    (law.withAct part act).levels present start (t + 1) c =
      (law.withAct part act).levels present start t c +
        (total (present t) fun h =>
          bif part h then 0 else law.give t h ((law.withAct part act).levels present start) c) -
        (total (present t) fun h =>
          bif part h then 0 else law.take t h ((law.withAct part act).levels present start) c) -
        ((law.withAct part act).course present start).capacity part cap t c := by
  have hBase := Optimum.optimum_beyond (L := (law.withAct part act).course present start)
    distinct cdistinct apart inside rising optimum mem
  rw [withAct_restGiven_eq, withAct_restTaken_eq] at hBase
  exact hBase

/-- **K3 Lift 2b (`withAct_mutual_beyond`):** `Optimum.mutual_beyond` lifted directly to a feasible
non-anticipating `(law.withAct optimizer act).course present start`, deriving balance via
`ExchangeLaw.course_balances_iff`. -/
theorem withAct_mutual_beyond {F C : Type} [DecidableEq F] [DecidableEq C]
    (law act : ExchangeLaw F C) (optimizer : F → Bool) (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (cap : F → C → Nat) (ds rest : F → List C)
    (better : F → (C → Nat) → (C → Nat) → Prop) {t : Nat}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct optimizer act).Feasible present start)
    (distinct : Distinct (present t))
    (cdistinct : ∀ h, optimizer h = true → Distinct (ds h ++ rest h))
    (apart : ∀ h, optimizer h = true → ∀ c, c ∈ rest h → ¬ c ∈ ds h)
    (inside : ∀ h, optimizer h = true → ∃ d, d ∈ ds h)
    (rising : ∀ h, optimizer h = true → Optimum.Rising (ds h) (better h))
    (best : Optimum.MutualBest ((law.withAct optimizer act).course present start)
      optimizer ((law.withAct optimizer act).levels present start t) cap ds rest better t
      ((law.withAct optimizer act).levels present start (t + 1)))
    {c : C} (beyond : ∀ h, h ∈ present t → optimizer h = true → c ∈ rest h) :
    (law.withAct optimizer act).levels present start (t + 1) c =
      (law.withAct optimizer act).levels present start t c +
        (total (present t) fun h =>
          bif optimizer h then 0 else law.give t h ((law.withAct optimizer act).levels present start) c) -
        (total (present t) fun h =>
          bif optimizer h then 0 else law.take t h ((law.withAct optimizer act).levels present start) c) -
        ((law.withAct optimizer act).course present start).capacity optimizer cap t c := by
  have hBal := ((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible) t
  have hBase := Optimum.mutual_beyond (L := (law.withAct optimizer act).course present start)
    distinct cdistinct apart inside rising best hBal beyond
  rw [withAct_restGiven_eq, withAct_restTaken_eq] at hBase
  exact hBase

/-- **K3 Lift 2c (`withAct_course_lost_iff`):** `Web.course_lost_iff` lifted directly to
`(law.withAct part act).course present start`. -/
theorem withAct_course_lost_iff {F C : Type} [DecidableEq F] [DecidableEq C]
    (law act : ExchangeLaw F C) (part : F → Bool) (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (cap : F → C → Nat) (ds rest : List C)
    (better : (C → Nat) → (C → Nat) → Prop)
    (distinct : ∀ t, Distinct (present t)) (cdistinct : Distinct (ds ++ rest))
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {e : C} (inside : e ∈ ds)
    (rising : Optimum.Rising ds better)
    (course : Optimum.Reoptimizes ((law.withAct part act).course present start)
      (W0.withLevel ((law.withAct part act).levels present start)) part cap ds rest better)
    {c : C} (mem : c ∈ rest) {f : F} {r m k : Nat}
    (renewing : ∀ t, m ≤ (law.withAct part act).levels present start t c →
      ((law.withAct part act).course present start).restGiven part t c = r)
    (renews : ∀ t, ((law.withAct part act).course present start).restGiven part t c ≤ r)
    (draws : ∀ t, ((law.withAct part act).course present start).restTaken part t c +
      ((law.withAct part act).course present start).capacity part cap t c = k)
    (needs : 0 < m) (depends : ∀ t, W0.requires t f c) (need : ∀ t, W0.need t f c = m)
    (hStart : m ≤ (law.withAct part act).levels present start 0 c) :
    (W0.withLevel ((law.withAct part act).levels present start)).Lost c ↔ r < k :=
  Web.course_lost_iff (W := W0.withLevel ((law.withAct part act).levels present start))
    distinct cdistinct apart inside rising course mem renewing renews draws needs depends need hStart

/-! ## 5. Dual Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- **Model–World Boundary (`验 ⊭`, `scale_prefix_noncertification`):**
No classifier closed under `PrefixAgree T` can be both sound and complete for eternal ordered-scale
threshold persistence (`∀ t, tr t = 0`), via `FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem scale_prefix_noncertification (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ((∀ tr, cert tr → (∀ t, tr t = 0)) → ¬ cert traceZero) ∧
    ((∀ tr, (∀ t, tr t = 0) → cert tr) → cert (traceDelayedJump T)) ∧
    ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → (∀ t, tr t = 0))) :=
  agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := fun tr => ∀ t, tr t = 0)
    (delayed_jump_prefix_agree T)
    (fun _ => rfl)
    (fun hAll => Nat.zero_ne_one ((hAll (T + 1)).symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed

/-- Domain packaging a `RelationalUnfolding` with a right-cancellative `OrderedScale` profile. -/
structure ScaleDomain where
  Carrier : Type
  unfolding : RelationalUnfolding.{0, 0}
  scaleVal : Type
  scale : OrderedScale scaleVal
  profile : ScaleExchangeProfile scaleVal scale unfolding

def scaleDomainHolds (d : ScaleDomain) (_ : NormativeStance) : Prop :=
  ∃ x y : d.unfolding.Carrier, d.unfolding.edge x y

def natUnitScaleDomain : ScaleDomain where
  Carrier := Unit
  unfolding := trivialUnfoldingDomain
  scaleVal := Nat
  scale := natOrderedScale
  profile :=
    { storage := fun _ => 1
      inRate := fun _ _ => 0
      outRate := fun _ _ => 0
      dissipative := fun _ _ _ => Nat.le_refl 1 }

/-- **Evaluative Boundary (`独 ⊭`, `scale_dynamics_cannot_entail_normative`):**
No scale-equipped `RelationalUnfolding` law independent of `NormativeStance` can entail
`v.countsExternal = true`, via `EvaluativeIndependence.Independent.cannot_entail`. -/
theorem scale_dynamics_cannot_entail_normative :
    ¬ (∀ (d : ScaleDomain) (v : NormativeStance),
      scaleDomainHolds d v → v.countsExternal = true) :=
  Independent.cannot_entail
    (D := ScaleDomain) (V := NormativeStance)
    (law := scaleDomainHolds)
    (Target := fun v => v.countsExternal = true)
    (fun _ _ _ h => h)
    (d := natUnitScaleDomain)
    (v := ⟨true⟩)
    ⟨(), (), trivial⟩
    (v₀ := ⟨false⟩)
    Bool.noConfusion

end ExchangeLawRepresentation.OrderedScaleLifting
