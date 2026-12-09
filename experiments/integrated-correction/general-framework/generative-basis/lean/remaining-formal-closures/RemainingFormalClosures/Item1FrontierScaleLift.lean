import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Optimum
import Becoming.OverExchange
import Becoming.Locality
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# RemainingFormalClosures.Item1FrontierScaleLift (`Row RFC2`)

Strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`) `L1` closure for `08-METHOD.md` Item 1
completing the central mother-structure lifting across arbitrary `ExchangeLaw` and arbitrary
`(Interchange + RightCancellative)` `OrderedScale`:

1. **Part 1 — Arbitrary `ExchangeLaw` (`law.withAct`) Lifts of the Remaining `Web.frontier_*` & `Locality` Laws:**
   - Lifts all six horizon-frontier theorems left unlifted by `Becoming.OverExchange`
     (`Web.frontier_broken`, `Web.frontier_breaks_below`, `Web.frontier_keeps_stepwise`,
     `Web.frontier_exhausts`, `Web.frontier_rebuilds`, and `Web.Next.frontier_ends_drawn_first`)
     directly to `W0.withLevel ((law.withAct part act).levels present start)` with balance
     discharged by `ExchangeLaw.course_balances_iff` (`withAct_nonanticipating`).
   - Lifts `Flow.change_recurs_iff` (`Becoming.Locality`) to `w.withRest` (`withRest_change_recurs_iff`)
     and arbitrary feasible non-anticipating `ExchangeLaw R R` (`exchangeLaw_change_recurs_iff`).
2. **Part 2 — Scale-Polymorphic Horizon-Frontier Mother Layer over Arbitrary `OrderedScale V`:**
   - Formulates `RfcScaleStrict`, `RfcScaleCourse`, and `RfcScaleFrontier` cleanly over any
     `M : OrderedScale V` satisfying `Interchange M` and `RightCancellative M` without any `Nat`
     subtraction.
   - Proves scale-free horizon-frontier theorems (`scale_frontier_keeps_stepwise`,
     `scale_frontier_broken_of_peak_below`, `scale_frontier_rebuilds_monotone`) once for every
     ordered scale.
   - Cleanly separates **Archimedean positive-quantum exhaustion** (`RfcArchimedeanScale`,
     `rfc_fsl_natOrderedScale_archimedean`, `scale_frontier_archimedean_exhausts`) from **dense
     scale-free Zeno survival** via an explicit constructive dyadic witness `RfcDensePos` /
     `rfcDenseScale` (`dense_scale_frontier_escapes_fixed_quantum_wall`).
3. **Part 3 — Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`):**
   - `item1_frontier_prefix_noncertification` via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`.
   - `item1_frontier_cannot_entail_normative` via `Becoming.EvaluativeIndependence.Independent.cannot_entail`.
-/

namespace RemainingFormalClosures

namespace Item1FrontierScaleLift

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open Becoming.Requirement
open Becoming.Optimum

/-! ## Part 1: Arbitrary `ExchangeLaw` (`law.withAct`) Lifts of `Web.frontier_*` & `Locality` -/

/-- **K3 Lift — `Web.frontier_broken` over arbitrary `law.withAct` (`withAct_frontier_broken`):**
Under any feasible non-anticipating `law.withAct part act`, the generated flow balances on
`W0.withLevel ((law.withAct part act).levels present start)` and every optimum of an order rising
with `drawnOver R` breaks dependence `f` on `c` and stays strictly below `m` through `n + 1`. -/
theorem withAct_frontier_broken {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (R : Nat → Nat) {k r s y m n : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {c : C} {f : F}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = r)
    (hStartEq : (W0.withLevel ((law.withAct part act).levels present start)).level 0 c = s)
    (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k ((W0.withLevel ((law.withAct part act).levels present start)).level 0 c))
      better fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c)
    (above : ∀ z, R z = r → z < m)
    (depends : (W0.withLevel ((law.withAct part act).levels present start)).requires 0 f c)
    (need : (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c = m)
    (hMet : m ≤ (W0.withLevel ((law.withAct part act).levels present start)).level 0 c) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      (W0.withLevel ((law.withAct part act).levels present start)).Broken 0 f c ∧
      ∀ t, t < n + 1 → (W0.withLevel ((law.withAct part act).levels present start)).level (t + 1) c < m := by
  have hBal := ((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible)
  have hReach : y ≤ (W0.withLevel ((law.withAct part act).levels present start)).level 0 c +
      R ((W0.withLevel ((law.withAct part act).levels present start)).level 0 c) := by
    rw [hStartEq]; exact reach
  have hDraws : (W0.withLevel ((law.withAct part act).levels present start)).level 0 c +
      R ((W0.withLevel ((law.withAct part act).levels present start)).level 0 c) ≤ y + k := by
    rw [hStartEq]; exact drawsDown
  have hRes := Web.frontier_broken renews rising greatest hReach hDraws holds long front above depends need hMet
  exact ⟨hBal, hRes.1, hRes.2⟩

/-- **K3 Lift — `Web.frontier_breaks_below` over arbitrary `law.withAct` (`withAct_frontier_breaks_below`):**
Any `law.withAct` frontier course whose extra coupling `w` fails `w + q * n + e < r * n + m`
breaks dependence `(f, c)` at some step `t ≤ n`. -/
theorem withAct_frontier_breaks_below {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (R : Nat → Nat) {k q r s y m n w e : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {worth : (Nat → Nat) → Nat}
    {c : C} {f : F}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (rising : ∀ a b, worth a < worth b → better b a)
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + w)
    (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n + e < r * n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better
      fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c)
    (depends : ∀ t, (W0.withLevel ((law.withAct part act).levels present start)).requires t f c)
    (need : ∀ t, (W0.withLevel ((law.withAct part act).levels present start)).need t f c = m)
    (hStart : m ≤ s) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      ∃ t, t ≤ n ∧ (W0.withLevel ((law.withAct part act).levels present start)).Broken t f c :=
  ⟨((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible),
   Web.frontier_breaks_below rising draws coupled above below greatest reach settles drawsDown holds
     long front depends need hStart⟩

/-- **K3 Lift — `Web.frontier_keeps_stepwise` over arbitrary `law.withAct` (`withAct_frontier_keeps_stepwise`):**
Stepwise coupling bonus `w` satisfying `r ≤ q + w` and `e < w` keeps the need `m` met across every
step `t ≤ n + 1` of the `law.withAct` frontier course. -/
theorem withAct_frontier_keeps_stepwise {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (R : Nat → Nat) {k q r s y m n w e : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {worth : (Nat → Nat) → Nat}
    {c : C} {f : F}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a →
      drawnOver R a (n + 1) + w * (n + 1) ≤ worth a)
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + w * j)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + w) (exceeds : e < w)
    (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better
      fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c)
    (need : ∀ t, (W0.withLevel ((law.withAct part act).levels present start)).need t f c = m) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      ∀ t, t ≤ n + 1 →
        (W0.withLevel ((law.withAct part act).levels present start)).need t f c ≤
          (W0.withLevel ((law.withAct part act).levels present start)).level t c :=
  ⟨((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible),
   Web.frontier_keeps_stepwise rising coupled coupledAt renews above rate exceeds greatest meets ends
     reach settles drawsDown holds long front need⟩

/-- **K3 Lift — `Web.frontier_exhausts` over arbitrary `law.withAct` (`withAct_frontier_exhausts`):**
Where weighting decay outpaces renewal (`w (t + 1) * (z + R z) < w t * z`), every feasible
`law.withAct` frontier course empties at every positive step `t < n` and breaks `(f, c)`. -/
theorem withAct_frontier_exhausts {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (w R : Nat → Nat) {k s n : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {c : C} {f : F}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (strictly : ∀ t, t < n → ∀ z, 0 < z → w (t + 1) * (z + R z) < w t * z)
    (drawsDown : s + R s ≤ k) (rests : R 0 ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better
      fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c)
    (depends : (W0.withLevel ((law.withAct part act).levels present start)).requires 0 f c)
    (hMet : (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c ≤
      (W0.withLevel ((law.withAct part act).levels present start)).level 0 c)
    (needs : 0 < (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      (W0.withLevel ((law.withAct part act).levels present start)).Broken 0 f c ∧
      ∀ t, t < n → (W0.withLevel ((law.withAct part act).levels present start)).level (t + 1) c = 0 :=
  have hEx := Web.frontier_exhausts rising strictly drawsDown rests long front depends hMet needs
  ⟨((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible),
   hEx.1, hEx.2⟩

/-- **K3 Lift — `Web.frontier_rebuilds` over arbitrary `law.withAct` (`withAct_frontier_rebuilds`):**
Every feasible `law.withAct` frontier course under weighted-draw dominance rebuilds along `rise R y s`
and restores every met dependence within `j + 1` steps. -/
theorem withAct_frontier_rebuilds {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (w R : Nat → Nat) {k s y n : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {c : C}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (rising : ∀ a b, weightedOver w R a (n + 1) < weightedOver w R b (n + 1) → better b a)
    (low : s ≤ y) (grows : ∀ z z', z ≤ z' → z' ≤ y → z + R z ≤ z' + R z')
    (rises : ∀ t, t < n → ∀ z z', z ≤ z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' ≤ w (t + 1) * (z' + R z') + w t * z)
    (strictly : ∀ t, t < n → ∀ z z', z < z' → z' ≤ y →
      w (t + 1) * (z + R z) + w t * z' < w (t + 1) * (z' + R z') + w t * z)
    (top : ∀ t, t < n → ∀ z, w (t + 1) * (z + R z) + w t * y ≤ w (t + 1) * (y + R y) + w t * z)
    (holds : y + R y ≤ k) (rests : R 0 ≤ k)
    (front : Frontier (OpenCourse R k s) better
      fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      (∀ t, t < n → rise R y s (t + 1) < y →
        (W0.withLevel ((law.withAct part act).levels present start)).level (t + 1) c = rise R y s (t + 1) ∧
          (W0.withLevel ((law.withAct part act).levels present start)).level (t + 1) c =
            (W0.withLevel ((law.withAct part act).levels present start)).level t c +
              R ((W0.withLevel ((law.withAct part act).levels present start)).level t c)) ∧
      ∀ f j, j < n → rise R y s (j + 1) < y →
        (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c ≤ rise R y s (j + 1) →
          (W0.withLevel ((law.withAct part act).levels present start)).RestoredWithin (j + 1) 0 f c :=
  have hReb := Web.frontier_rebuilds rising low grows rises strictly top holds rests front
  ⟨((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible),
   hReb.1, hReb.2⟩

/-- **K3 Lift — `Web.Next.frontier_ends_drawn_first` over arbitrary `law.withAct` (`withAct_frontier_ends_drawn_first`):**
Others drawing first at least `K + R ∘ K` break every dependence on the condition under any
descending weighting over a feasible `law.withAct` course. -/
theorem withAct_frontier_ends_drawn_first {F C : Type}
    (law act : ExchangeLaw F C) (part : F → Bool)
    (present : Nat → List F) (start : C → Nat)
    (W0 : Web F C) (w R : Nat → Nat) (K : Nat → Nat → Nat) {k s n : Nat}
    {better : (Nat → Nat) → (Nat → Nat) → Prop} {c : C} {f : F}
    (na : law.Nonanticipating) (naAct : act.Nonanticipating)
    (feasible : (law.withAct part act).Feasible present start)
    (rising : ∀ a b, Next.weighted w (Next.leftBy R K) a (n + 1) <
      Next.weighted w (Next.leftBy R K) b (n + 1) → better b a)
    (draws : ∀ t, t < n → ∀ z, K (t + 1) z + R (K (t + 1) z) ≤ z)
    (falls : ∀ t, t < n → w (t + 1) < w t)
    (drawsDown : Next.leftBy R K 0 s ≤ k) (rests : ∀ t, Next.leftBy R K t 0 ≤ k) (long : 0 < n)
    (front : Frontier (Next.Open (Next.leftBy R K) k s) better
      fun t => (W0.withLevel ((law.withAct part act).levels present start)).level t c)
    (depends : (W0.withLevel ((law.withAct part act).levels present start)).requires 0 f c)
    (hMet : (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c ≤
      (W0.withLevel ((law.withAct part act).levels present start)).level 0 c)
    (needs : 0 < (W0.withLevel ((law.withAct part act).levels present start)).need 0 f c) :
    ((law.withAct part act).course present start).Balances
        (W0.withLevel ((law.withAct part act).levels present start)) ∧
      (W0.withLevel ((law.withAct part act).levels present start)).Broken 0 f c ∧
      ∀ t, t < n → (W0.withLevel ((law.withAct part act).levels present start)).level (t + 1) c = 0 :=
  have hEnd := Web.Next.frontier_ends_drawn_first rising draws falls drawsDown rests long front depends hMet needs
  ⟨((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W0).mpr feasible),
   hEnd.1, hEnd.2⟩

/-- **K3 Lift — `Flow.change_recurs_iff` on `w.withRest` (`withRest_change_recurs_iff`):**
In every world with its rest counted and under a `StandingCensus`, standings change arbitrarily late
iff they change arbitrarily late across steps where `w.withRest.flow` does not run down. -/
theorem withRest_change_recurs_iff (w : World) {stand : Nat → List w.withRest.Relatum}
    (census : w.withRest.web.StandingCensus stand) :
    (∀ N, ∃ t, N ≤ t ∧ ∃ c, w.withRest.web.Rises t c ∨ w.withRest.web.Falls t c) ↔
      ∀ N, ∃ t, N ≤ t ∧ ¬ w.withRest.flow.RunsDown w.withRest.web t ∧
        ∃ c, w.withRest.web.Rises t c ∨ w.withRest.web.Falls t c :=
  w.withRest.flow.change_recurs_iff census

set_option genInjectivity false in
/-- Named `Prop` witness pairing `ExchangeLaw` course balance with `Flow.change_recurs_iff`. -/
structure ExchangeLawRecursResult {R : Type} (law : ExchangeLaw R R) (W0 : Web R R)
    (present : Nat → List R) (start : R → Nat) : Prop where
  balances : (law.course present start).Balances (W0.withLevel (law.levels present start))
  recursIff :
    (∀ N, ∃ t, N ≤ t ∧ ∃ c, (W0.withLevel (law.levels present start)).Rises t c ∨
        (W0.withLevel (law.levels present start)).Falls t c) ↔
      ∀ N, ∃ t, N ≤ t ∧ ¬ (law.course present start).RunsDown (W0.withLevel (law.levels present start)) t ∧
        ∃ c, (W0.withLevel (law.levels present start)).Rises t c ∨
          (W0.withLevel (law.levels present start)).Falls t c

/-- **K3 Lift — `Flow.change_recurs_iff` over arbitrary `ExchangeLaw R R` (`exchangeLaw_change_recurs_iff`):**
Over every feasible non-anticipating `ExchangeLaw R R` and `StandingCensus`, standings recur iff they
recur across steps where the generated course does not run down (paired with automatic balance). -/
theorem exchangeLaw_change_recurs_iff {R : Type} (law : ExchangeLaw R R) (W0 : Web R R)
    (present : Nat → List R) (start : R → Nat)
    (na : law.Nonanticipating) (feasible : law.Feasible present start)
    {stand : Nat → List R} (census : (W0.withLevel (law.levels present start)).StandingCensus stand) :
    ExchangeLawRecursResult law W0 present start where
  balances := (ExchangeLaw.course_balances_iff na W0).mpr feasible
  recursIff := Flow.change_recurs_iff (L := law.course present start)
    (W := W0.withLevel (law.levels present start)) census

/-! ## Part 2: Scale-Polymorphic Horizon-Frontier Mother Layer over Arbitrary `OrderedScale V` -/

section OrderedScaleFrontiers

/-- Strict order interface compatible with an `OrderedScale V` (no subtraction required). -/
structure RfcScaleStrict {V : Type} (M : OrderedScale V) (lt : V → V → Prop) where
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → M.le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c}, M.le a b → lt b c → lt a c
  le_of_lt : ∀ {a b}, lt a b → M.le a b
  add_lt_add_left : ∀ {a b} (c : V), lt a b → lt (M.add c a) (M.add c b)
  add_lt_add_right : ∀ {a b} (c : V), lt a b → lt (M.add a c) (M.add b c)

theorem rfc_fsl_not_lt_of_le {V : Type} {M : OrderedScale V} {lt : V → V → Prop}
    (st : RfcScaleStrict M lt) {a b : V} (hLe : M.le b a) (hLt : lt a b) : False :=
  st.lt_irrefl a (st.lt_of_lt_of_le hLt hLe)

theorem rfc_fsl_lt_of_add_lt_left {V : Type} {M : OrderedScale V} {lt : V → V → Prop}
    (st : RfcScaleStrict M lt) (hLin : ∀ a b : V, M.le a b ∨ lt b a)
    {e a b : V} (hAdd : lt (M.add e a) (M.add e b)) : lt a b :=
  match hLin b a with
  | .inl hBa => False.elim (rfc_fsl_not_lt_of_le st (M.add_le_add (M.le_refl e) hBa) hAdd)
  | .inr hLt => hLt

/-- Finite-step sum over an arbitrary `OrderedScale V`. -/
def rfcScaleSum {V : Type} (M : OrderedScale V) (f : Nat → V) : Nat → V
  | 0 => M.zero
  | n + 1 => M.add (rfcScaleSum M f n) (f n)

theorem rfc_fsl_scaleSum_le {V : Type} (M : OrderedScale V) (f g : Nat → V)
    (n : Nat) (h : ∀ t, t < n → M.le (f t) (g t)) :
    M.le (rfcScaleSum M f n) (rfcScaleSum M g n) := by
  induction n with
  | zero => exact M.le_refl M.zero
  | succ k ih =>
    exact M.add_le_add
      (ih (fun t ht => h t (Nat.lt_succ_of_lt ht)))
      (h k (Nat.lt_succ_self k))

theorem rfc_fsl_scaleSum_split {V : Type} (M : OrderedScale V) (hI : Interchange M)
    (f : Nat → V) :
    ∀ n, rfcScaleSum M f (n + 1) = M.add (f 0) (rfcScaleSum M (fun t => f (t + 1)) n)
  | 0 => (M.zero_add (f 0)).trans (M.add_zero (f 0)).symm
  | k + 1 => by
    have ih := rfc_fsl_scaleSum_split M hI f k
    change M.add (rfcScaleSum M f (k + 1)) (f (k + 1)) =
      M.add (f 0) (M.add (rfcScaleSum M (fun t => f (t + 1)) k) (f (k + 1)))
    rw [ih, M.add_assoc_of_interchange hI (f 0) (rfcScaleSum M (fun t => f (t + 1)) k) (f (k + 1))]

theorem rfc_fsl_scaleSum_const_eq_times {V : Type} (M : OrderedScale V) (v : V) :
    ∀ n, rfcScaleSum M (fun _ => v) n = M.times n v
  | 0 => rfl
  | k + 1 => by
    change M.add (rfcScaleSum M (fun _ => v) k) v = M.add (M.times k v) v
    rw [rfc_fsl_scaleSum_const_eq_times M v k]

theorem rfc_fsl_times_add {V : Type} (M : OrderedScale V) (hI : Interchange M) (v : V)
    (a : Nat) : ∀ b, M.times (a + b) v = M.add (M.times a v) (M.times b v)
  | 0 => (congrArg (fun n => M.times n v) (Nat.add_zero a)).trans (M.add_zero (M.times a v)).symm
  | k + 1 => by
    have ih := rfc_fsl_times_add M hI v a k
    change M.add (M.times (a + k) v) v = M.add (M.times a v) (M.add (M.times k v) v)
    rw [ih, M.add_assoc_of_interchange hI]

theorem rfc_fsl_times_le_of_le {V : Type} (M : OrderedScale V)
    {a b : V} (hLe : M.le a b) : ∀ n, M.le (M.times n a) (M.times n b)
  | 0 => M.le_refl M.zero
  | k + 1 => M.add_le_add (rfc_fsl_times_le_of_le M hLe k) hLe

/-- Open course ledger on an arbitrary `OrderedScale V`: each step pairs next state `x (t + 1)`
with drawn step `d t` against prior `x t + R (x t)`, bounded by step draw cap `k`. -/
structure RfcScaleCourse {V : Type} (M : OrderedScale V) (R : V → V) (k s : V)
    (x d : Nat → V) : Prop where
  start : x 0 = s
  stepLe : ∀ t, M.le (M.add (x (t + 1)) (d t)) (M.add (x t) (R (x t)))
  capLe : ∀ t, M.le (d t) k

/-- Multi-step paired telescoping ledger over arbitrary `(Interchange + RightCancellative)` scales:
`x n + ∑_{t < n} d t ≤ x 0 + ∑_{t < n} R (x t)`. -/
theorem rfc_fsl_course_telescoping_le {V : Type} {M : OrderedScale V}
    (hI : Interchange M) (hRC : RightCancellative M) {R : V → V} {k s : V}
    {x d : Nat → V} (hc : RfcScaleCourse M R k s x d) :
    ∀ n, M.le (M.add (x n) (rfcScaleSum M d n)) (M.add s (rfcScaleSum M (fun t => R (x t)) n))
  | 0 => by
    change M.le (M.add (x 0) M.zero) (M.add s M.zero)
    rw [M.add_zero, M.add_zero, hc.start]
    exact M.le_refl s
  | n + 1 => by
    have ih := rfc_fsl_course_telescoping_le hI hRC hc n
    have hStep := hc.stepLe n
    have hComb := M.add_le_add ih hStep
    have hL : M.add (M.add (x n) (rfcScaleSum M d n)) (M.add (x (n + 1)) (d n)) =
        M.add (M.add (x (n + 1)) (rfcScaleSum M d (n + 1))) (x n) := by
      calc M.add (M.add (x n) (rfcScaleSum M d n)) (M.add (x (n + 1)) (d n))
          = M.add (M.add (x n) (x (n + 1))) (M.add (rfcScaleSum M d n) (d n)) :=
            hI (x n) (rfcScaleSum M d n) (x (n + 1)) (d n)
        _ = M.add (M.add (x (n + 1)) (x n)) (rfcScaleSum M d (n + 1)) := by
            rw [M.add_comm_of_interchange hI (x n) (x (n + 1))]
            rfl
        _ = M.add (x (n + 1)) (M.add (x n) (rfcScaleSum M d (n + 1))) :=
            M.add_assoc_of_interchange hI _ _ _
        _ = M.add (x (n + 1)) (M.add (rfcScaleSum M d (n + 1)) (x n)) := by
            rw [M.add_comm_of_interchange hI (x n) (rfcScaleSum M d (n + 1))]
        _ = M.add (M.add (x (n + 1)) (rfcScaleSum M d (n + 1))) (x n) :=
            (M.add_assoc_of_interchange hI _ _ _).symm
    have hR : M.add (M.add s (rfcScaleSum M (fun t => R (x t)) n)) (M.add (x n) (R (x n))) =
        M.add (M.add s (rfcScaleSum M (fun t => R (x t)) (n + 1))) (x n) := by
      calc M.add (M.add s (rfcScaleSum M (fun t => R (x t)) n)) (M.add (x n) (R (x n)))
          = M.add (M.add s (x n)) (M.add (rfcScaleSum M (fun t => R (x t)) n) (R (x n))) :=
            hI s (rfcScaleSum M (fun t => R (x t)) n) (x n) (R (x n))
        _ = M.add (M.add s (x n)) (rfcScaleSum M (fun t => R (x t)) (n + 1)) := rfl
        _ = M.add s (M.add (x n) (rfcScaleSum M (fun t => R (x t)) (n + 1))) :=
            M.add_assoc_of_interchange hI _ _ _
        _ = M.add s (M.add (rfcScaleSum M (fun t => R (x t)) (n + 1)) (x n)) := by
            rw [M.add_comm_of_interchange hI (x n) (rfcScaleSum M (fun t => R (x t)) (n + 1))]
        _ = M.add (M.add s (rfcScaleSum M (fun t => R (x t)) (n + 1))) (x n) :=
            (M.add_assoc_of_interchange hI _ _ _).symm
    rw [hL, hR] at hComb
    exact hRC hComb

/-- Course optimality over an admissible course family on `(Nat → V) × (Nat → V)`. -/
def RfcScaleFrontier {V : Type} (Admissible : (Nat → V) → (Nat → V) → Prop)
    (better : ((Nat → V) × (Nat → V)) → ((Nat → V) × (Nat → V)) → Prop)
    (x d : Nat → V) : Prop :=
  Admissible x d ∧ ∀ x' d', Admissible x' d' → ¬ better (x', d') (x, d)

/-- Subtraction-free holding course trajectory and draw schedule with explicit endpoints `(d₀, dEnd)`. -/
def rfcScaleHoldX {V : Type} (s y e : V) (n : Nat) : Nat → V
  | 0 => s
  | t + 1 => if t < n then y else e

def rfcScaleHoldD {V : Type} (M : OrderedScale V) (d₀ q dEnd : V) (n : Nat) : Nat → V
  | 0 => d₀
  | t + 1 => if t + 1 < n then q else if t + 1 = n then dEnd else M.zero

theorem rfc_fsl_hold_keeps {V : Type} (M : OrderedScale V) {m s y e : V} {n : Nat}
    (hms : M.le m s) (hmy : M.le m y) (hme : M.le m e) :
    ∀ t, t ≤ n + 1 → M.le m (rfcScaleHoldX s y e n t)
  | 0, _ => hms
  | t + 1, _ => by
    change M.le m (if t < n then y else e)
    cases Nat.lt_or_ge t n with
    | inl hLt => rw [if_pos hLt]; exact hmy
    | inr hGe => rw [if_neg (Nat.not_lt_of_ge hGe)]; exact hme

theorem rfc_fsl_hold_course_valid {V : Type} (M : OrderedScale V) {R : V → V}
    {k s y e d₀ q dEnd : V} {n : Nat}
    (hZeroLe : ∀ a : V, M.le M.zero a)
    (hd₀ : M.add y d₀ = M.add s (R s)) (hd₀Le : M.le d₀ k)
    (hdEnd : M.add e dEnd = M.add y q) (hdEndLe : M.le dEnd k)
    (hqEq : R y = q) (hqLe : M.le q k)
    (hEndR : M.le e (M.add e (R e))) (hnPos : 0 < n) :
    RfcScaleCourse M R k s (rfcScaleHoldX s y e n) (rfcScaleHoldD M d₀ q dEnd n) where
  start := rfl
  stepLe t := by
    cases t with
    | zero =>
      change M.le (M.add (if 0 < n then y else e) d₀) (M.add s (R s))
      rw [if_pos hnPos]
      exact M.le_of_eq hd₀
    | succ t1 =>
      cases Nat.lt_or_ge (t1 + 1) n with
      | inl hLt =>
        have hT1 : t1 < n := Nat.lt_trans (Nat.lt_succ_self t1) hLt
        change M.le (M.add (if t1 + 1 < n then y else e)
            (if t1 + 1 < n then q else if t1 + 1 = n then dEnd else M.zero))
          (M.add (if t1 < n then y else e) (R (if t1 < n then y else e)))
        rw [if_pos hLt, if_pos hLt, if_pos hT1, hqEq]
        exact M.le_refl (M.add y q)
      | inr hGe =>
        cases Nat.lt_or_eq_of_le hGe with
        | inl hGt =>
          have hNotLt : ¬ (t1 + 1 < n) := Nat.not_lt_of_ge hGe
          have hNotEq : t1 + 1 ≠ n := Nat.ne_of_gt hGt
          cases Nat.lt_or_ge t1 n with
          | inl ht1Lt =>
            have hGe' : t1 + 1 = n := Nat.le_antisymm ht1Lt hGe
            exact False.elim (hNotEq hGe')
          | inr ht1Ge =>
            have hNotT1 : ¬ (t1 < n) := Nat.not_lt_of_ge ht1Ge
            change M.le (M.add (if t1 + 1 < n then y else e)
                (if t1 + 1 < n then q else if t1 + 1 = n then dEnd else M.zero))
              (M.add (if t1 < n then y else e) (R (if t1 < n then y else e)))
            rw [if_neg hNotLt, if_neg hNotLt, if_neg hNotEq, if_neg hNotT1, M.add_zero]
            exact hEndR
        | inr hEq =>
          subst hEq
          have hNotLt : ¬ (t1 + 1 < t1 + 1) := Nat.lt_irrefl (t1 + 1)
          have ht1Lt : t1 < t1 + 1 := Nat.lt_succ_self t1
          change M.le (M.add (if t1 + 1 < t1 + 1 then y else e)
              (if t1 + 1 < t1 + 1 then q else if t1 + 1 = t1 + 1 then dEnd else M.zero))
            (M.add (if t1 < t1 + 1 then y else e) (R (if t1 < t1 + 1 then y else e)))
          rw [if_neg hNotLt, if_neg hNotLt, if_pos rfl, if_pos ht1Lt, hqEq]
          exact M.le_of_eq hdEnd
  capLe t := by
    cases t with
    | zero => exact hd₀Le
    | succ t1 =>
      change M.le (if t1 + 1 < n then q else if t1 + 1 = n then dEnd else M.zero) k
      cases Nat.lt_or_ge (t1 + 1) n with
      | inl hLt => rw [if_pos hLt]; exact hqLe
      | inr hGe =>
        rw [if_neg (Nat.not_lt_of_ge hGe)]
        cases Nat.lt_or_eq_of_le hGe with
        | inl hGt => rw [if_neg (Nat.ne_of_gt hGt)]; exact hZeroLe k
        | inr hEq => subst hEq; rw [if_pos rfl]; exact hdEndLe

theorem rfc_fsl_hold_sum_prefix {V : Type} (M : OrderedScale V) (q dEnd : V) (m : Nat) :
    ∀ j, j ≤ m →
      rfcScaleSum M (fun t => if t + 1 < m + 1 then q else if t + 1 = m + 1 then dEnd else M.zero) j =
        M.times j q
  | 0, _ => rfl
  | j + 1, hj => by
    have hjLe : j ≤ m := Nat.le_trans (Nat.le_succ j) hj
    have ih := rfc_fsl_hold_sum_prefix M q dEnd m j hjLe
    have hLt : j + 1 < m + 1 := Nat.succ_lt_succ (Nat.lt_of_succ_le hj)
    change M.add (rfcScaleSum M (fun t => if t + 1 < m + 1 then q else if t + 1 = m + 1 then dEnd else M.zero) j)
        (if j + 1 < m + 1 then q else if j + 1 = m + 1 then dEnd else M.zero) =
      M.add (M.times j q) q
    rw [ih, if_pos hLt]

theorem rfc_fsl_hold_add_sum_eq {V : Type} (M : OrderedScale V) (hI : Interchange M)
    {R : V → V} {s y e d₀ q dEnd : V} (hd₀ : M.add y d₀ = M.add s (R s))
    (hdEnd : M.add e dEnd = M.add y q) (m : Nat) :
    M.add e (rfcScaleSum M (rfcScaleHoldD M d₀ q dEnd (m + 1)) (m + 2)) =
      M.add (M.add s (R s)) (M.times (m + 1) q) := by
  have hSplit := rfc_fsl_scaleSum_split M hI (rfcScaleHoldD M d₀ q dEnd (m + 1)) (m + 1)
  have hTail : rfcScaleSum M (fun t => rfcScaleHoldD M d₀ q dEnd (m + 1) (t + 1)) (m + 1) =
      M.add (M.times m q) dEnd := by
    have hPref := rfc_fsl_hold_sum_prefix M q dEnd m m (Nat.le_refl m)
    have hNotLt : ¬ (m + 1 < m + 1) := Nat.lt_irrefl (m + 1)
    change M.add (rfcScaleSum M (fun t => if t + 1 < m + 1 then q else if t + 1 = m + 1 then dEnd else M.zero) m)
        (if m + 1 < m + 1 then q else if m + 1 = m + 1 then dEnd else M.zero) =
      M.add (M.times m q) dEnd
    rw [hPref, if_neg hNotLt, if_pos rfl]
  rw [hSplit, hTail]
  calc M.add e (M.add d₀ (M.add (M.times m q) dEnd))
      = M.add (M.add d₀ (M.add (M.times m q) dEnd)) e := M.add_comm_of_interchange hI _ _
    _ = M.add d₀ (M.add (M.add (M.times m q) dEnd) e) := M.add_assoc_of_interchange hI _ _ _
    _ = M.add d₀ (M.add (M.times m q) (M.add dEnd e)) := by
        rw [M.add_assoc_of_interchange hI (M.times m q) dEnd e]
    _ = M.add d₀ (M.add (M.times m q) (M.add y q)) := by
        rw [M.add_comm_of_interchange hI dEnd e, hdEnd]
    _ = M.add d₀ (M.add y (M.add (M.times m q) q)) := by
        rw [M.add_left_comm_of_interchange hI (M.times m q) y q]
    _ = M.add (M.add d₀ y) (M.add (M.times m q) q) :=
        (M.add_assoc_of_interchange hI d₀ y _).symm
    _ = M.add (M.add s (R s)) (M.times (m + 1) q) := by
        rw [M.add_comm_of_interchange hI d₀ y, hd₀]; rfl

/-- Constructive search for the first violation step `j ≤ n` below `m` under `hLin`. -/
theorem rfc_fsl_first_drop {V : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (hLin : ∀ a b : V, M.le a b ∨ lt b a) (m : V) (x : Nat → V) :
    ∀ N, M.le m (x 0) →
      (∀ t, t ≤ N → M.le m (x t)) ∨
        ∃ j, j < N ∧ (∀ t, t ≤ j → M.le m (x t)) ∧ lt (x (j + 1)) m
  | 0, hm0 => .inl fun t ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; exact hm0
  | k + 1, hm0 =>
    match rfc_fsl_first_drop M lt hLin m x k hm0 with
    | .inr ⟨j, hjLt, hPre, hDrop⟩ => .inr ⟨j, Nat.lt_succ_of_lt hjLt, hPre, hDrop⟩
    | .inl hAll =>
      match hLin m (x (k + 1)) with
      | .inl hMk => .inl fun t ht =>
          match Nat.lt_or_eq_of_le ht with
          | .inl htLt => hAll t (Nat.le_of_lt_succ htLt)
          | .inr htEq => by subst htEq; exact hMk
      | .inr hLt => .inr ⟨k, Nat.lt_succ_self k, hAll, hLt⟩

/-- Bounding `rfcScaleSum` split at cutoff `j ≤ n`: first `j` terms by `q`, tail `n - j` terms by `r`. -/
theorem rfc_fsl_sum_split_bound {V : Type} (M : OrderedScale V) (hI : Interchange M)
    (f : Nat → V) (q r w : V) (hqr : M.le r (M.add q w)) :
    ∀ n j, j ≤ n → (∀ t, t < j → M.le (f t) q) → (∀ t, M.le (f t) r) →
      M.le (M.add (rfcScaleSum M f n) (M.times j w)) (M.add (M.times n q) (M.times n w)) := by
  intro n
  induction n with
  | zero =>
    intro j hj _ _
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    change M.le (M.add M.zero M.zero) (M.add M.zero M.zero)
    exact M.le_refl _
  | succ k ih =>
    intro j hj hPre hAll
    cases Nat.lt_or_eq_of_le hj with
    | inl hjLt =>
      have hjLe : j ≤ k := Nat.le_of_lt_succ hjLt
      have ihk := ih j hjLe hPre hAll
      have hStep := M.add_le_add ihk (M.le_trans (hAll k) hqr)
      have hL : M.add (M.add (rfcScaleSum M f k) (M.times j w)) (f k) =
          M.add (rfcScaleSum M f (k + 1)) (M.times j w) := by
        calc M.add (M.add (rfcScaleSum M f k) (M.times j w)) (f k)
            = M.add (rfcScaleSum M f k) (M.add (M.times j w) (f k)) :=
              M.add_assoc_of_interchange hI _ _ _
          _ = M.add (rfcScaleSum M f k) (M.add (f k) (M.times j w)) := by
              rw [M.add_comm_of_interchange hI (M.times j w) (f k)]
          _ = M.add (M.add (rfcScaleSum M f k) (f k)) (M.times j w) :=
              (M.add_assoc_of_interchange hI _ _ _).symm
          _ = M.add (rfcScaleSum M f (k + 1)) (M.times j w) := rfl
      have hR : M.add (M.add (M.times k q) (M.times k w)) (M.add q w) =
          M.add (M.times (k + 1) q) (M.times (k + 1) w) :=
        hI (M.times k q) (M.times k w) q w
      rw [hL, hR] at hStep
      exact hStep
    | inr hjEq =>
      subst hjEq
      have hAllLe : M.le (rfcScaleSum M f (k + 1)) (M.times (k + 1) q) := by
        rw [← rfc_fsl_scaleSum_const_eq_times M q (k + 1)]
        exact rfc_fsl_scaleSum_le M f (fun _ => q) (k + 1) hPre
      exact M.add_le_add hAllLe (M.le_refl (M.times (k + 1) w))

/-- **Scale-Free Frontier Theorem 1 (`scale_frontier_keeps_stepwise`):**
Valid on EVERY `(Interchange + RightCancellative + Linear)` `OrderedScale V` (discrete `Nat` OR
dense dyadic): a stepwise coupling bonus `w` above end remainder (`lt e w`, `M.le r (M.add q w)`)
forces every horizon-frontier course to keep above `m` across every step `t ≤ n + 1`. -/
theorem scale_frontier_keeps_stepwise {V : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (hI : Interchange M) (hRC : RightCancellative M)
    (st : RfcScaleStrict M lt) (hLin : ∀ a b : V, M.le a b ∨ lt b a)
    (hZeroLe : ∀ a : V, M.le M.zero a)
    {R : V → V} {k q r s y e m w d₀ dEnd : V} {n : Nat}
    {better : ((Nat → V) × (Nat → V)) → ((Nat → V) × (Nat → V)) → Prop}
    {worth : (Nat → V) → (Nat → V) → V}
    (rising : ∀ x₁ d₁ x₂ d₂, lt (worth x₁ d₁) (worth x₂ d₂) → better (x₂, d₂) (x₁, d₁))
    (coupled : ∀ x d, RfcScaleCourse M R k s x d → (∀ t, t ≤ n + 1 → M.le m (x t)) →
      M.le (M.add (rfcScaleSum M d (n + 1)) (M.times (n + 1) w)) (worth x d))
    (coupledAt : ∀ x d j, RfcScaleCourse M R k s x d →
      (∀ t, t ≤ j → M.le m (x t)) → lt (x (j + 1)) m → j ≤ n →
      M.le (worth x d) (M.add (rfcScaleSum M d (n + 1)) (M.times j w)))
    (renews : ∀ z, M.le (R z) r) (above : ∀ z, M.le m z → M.le (R z) q)
    (rate : M.le r (M.add q w)) (exceeds : lt e w)
    (hd₀ : M.add y d₀ = M.add s (R s)) (hd₀Le : M.le d₀ k)
    (hdEnd : M.add e dEnd = M.add y q) (hdEndLe : M.le dEnd k)
    (hqEq : R y = q) (hqLe : M.le q k) (hEndR : M.le e (M.add e (R e)))
    (meets : M.le m s) (hmy : M.le m y) (hme : M.le m e)
    {x d : Nat → V} (front : RfcScaleFrontier (RfcScaleCourse M R k s) better x d)
    (hnPos : 0 < n) :
    ∀ t, t ≤ n + 1 → M.le m (x t) := by
  have hm0 : M.le m (x 0) := Eq.subst (motive := fun z => M.le m z) front.1.start.symm meets
  match rfc_fsl_first_drop M lt hLin m x (n + 1) hm0 with
  | .inl hKeeps => exact hKeeps
  | .inr ⟨j, hjLt, hPre, hDrop⟩ =>
    have hjLe : j ≤ n := Nat.le_of_lt_succ hjLt
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 hnPos)
    | succ mIdx =>
      let hx := rfcScaleHoldX s y e (mIdx + 1)
      let hd := rfcScaleHoldD M d₀ q dEnd (mIdx + 1)
      have hHoldC : RfcScaleCourse M R k s hx hd :=
        rfc_fsl_hold_course_valid M hZeroLe hd₀ hd₀Le hdEnd hdEndLe hqEq hqLe hEndR hnPos
      have hHoldKeeps : ∀ t, t ≤ mIdx + 2 → M.le m (hx t) :=
        rfc_fsl_hold_keeps M meets hmy hme
      have hWorthHold := coupled hx hd hHoldC hHoldKeeps
      have hWorthX := coupledAt x d j front.1 hPre hDrop hjLe
      have hTel := rfc_fsl_course_telescoping_le hI hRC front.1 (mIdx + 2)
      have hRSplit := rfc_fsl_scaleSum_split M hI (fun t => R (x t)) (mIdx + 1)
      have hRTail := rfc_fsl_sum_split_bound M hI (fun t => R (x (t + 1))) q r w rate (mIdx + 1) j hjLe
        (fun t ht => above (x (t + 1)) (hPre (t + 1) ht)) (fun t => renews (x (t + 1)))
      have hSumX : M.le (M.add (rfcScaleSum M d (mIdx + 2)) (M.times j w))
          (M.add (M.add s (R s)) (M.add (M.times (mIdx + 1) q) (M.times (mIdx + 1) w))) := by
        have hZeroX : M.le (M.add (rfcScaleSum M d (mIdx + 2)) (M.times j w))
            (M.add (M.add (x (mIdx + 2)) (rfcScaleSum M d (mIdx + 2))) (M.times j w)) := by
          have h0 : M.le (rfcScaleSum M d (mIdx + 2)) (M.add (x (mIdx + 2)) (rfcScaleSum M d (mIdx + 2))) := by
            have h00 := M.add_le_add (hZeroLe (x (mIdx + 2))) (M.le_refl (rfcScaleSum M d (mIdx + 2)))
            rw [M.zero_add] at h00
            exact h00
          exact M.add_le_add h0 (M.le_refl (M.times j w))
        have h1 := M.add_le_add hTel (M.le_refl (M.times j w))
        rw [hRSplit, ← M.add_assoc_of_interchange hI s (R (x 0)) _, front.1.start] at h1
        rw [M.add_assoc_of_interchange hI (M.add s (R s)) _ (M.times j w)] at h1
        have h2 := M.add_le_add (M.le_refl (M.add s (R s))) hRTail
        exact M.le_trans hZeroX (M.le_trans h1 h2)
      have hLHS : lt (M.add e (worth x d))
          (M.add w (M.add (M.add s (R s)) (M.add (M.times (mIdx + 1) q) (M.times (mIdx + 1) w)))) :=
        st.lt_of_le_of_lt (M.add_le_add (M.le_refl e) (M.le_trans hWorthX hSumX))
          (st.add_lt_add_right _ exceeds)
      have hHoldSum := rfc_fsl_hold_add_sum_eq M hI hd₀ hdEnd mIdx
      have hHoldEq : M.add w (M.add (M.add s (R s)) (M.add (M.times (mIdx + 1) q) (M.times (mIdx + 1) w))) =
          M.add e (M.add (rfcScaleSum M hd (mIdx + 2)) (M.times (mIdx + 2) w)) := by
        calc M.add w (M.add (M.add s (R s)) (M.add (M.times (mIdx + 1) q) (M.times (mIdx + 1) w)))
            = M.add w (M.add (M.add (M.add s (R s)) (M.times (mIdx + 1) q)) (M.times (mIdx + 1) w)) := by
                rw [M.add_assoc_of_interchange hI (M.add s (R s)) (M.times (mIdx + 1) q) (M.times (mIdx + 1) w)]
          _ = M.add (M.add (M.add (M.add s (R s)) (M.times (mIdx + 1) q)) (M.times (mIdx + 1) w)) w :=
                M.add_comm_of_interchange hI w _
          _ = M.add (M.add (M.add e (rfcScaleSum M hd (mIdx + 2))) (M.times (mIdx + 1) w)) w := by
                rw [← hHoldSum]
          _ = M.add (M.add e (rfcScaleSum M hd (mIdx + 2))) (M.add (M.times (mIdx + 1) w) w) :=
                M.add_assoc_of_interchange hI (M.add e (rfcScaleSum M hd (mIdx + 2))) (M.times (mIdx + 1) w) w
          _ = M.add e (M.add (rfcScaleSum M hd (mIdx + 2)) (M.times (mIdx + 2) w)) :=
                M.add_assoc_of_interchange hI e (rfcScaleSum M hd (mIdx + 2)) (M.times (mIdx + 2) w)
      have hFullLt : lt (M.add e (worth x d)) (M.add e (worth hx hd)) :=
        st.lt_of_lt_of_le (Eq.subst (motive := fun z => lt (M.add e (worth x d)) z) hHoldEq hLHS)
          (M.add_le_add (M.le_refl e) hWorthHold)
      have hWorthLt : lt (worth x d) (worth hx hd) := rfc_fsl_lt_of_add_lt_left st hLin hFullLt
      exact False.elim (front.2 hx hd hHoldC (rising x d hx hd hWorthLt))

/-- **Scale-Free Frontier Theorem 2 (`scale_frontier_broken_of_peak_below`):**
Over ANY `(Interchange)` `OrderedScale V`, when keeping courses stay strictly below peak total
`s + R s + n * q` attainable by a holding course, every frontier course breaks below `m`. -/
theorem scale_frontier_broken_of_peak_below {V : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (hI : Interchange M) (st : RfcScaleStrict M lt) (hZeroLe : ∀ a : V, M.le M.zero a)
    {R : V → V} {k q s y e m d₀ dEnd : V} {n : Nat}
    {better : ((Nat → V) × (Nat → V)) → ((Nat → V) × (Nat → V)) → Prop}
    {worth : (Nat → V) → (Nat → V) → V}
    (rising : ∀ x₁ d₁ x₂ d₂, lt (worth x₁ d₁) (worth x₂ d₂) → better (x₂, d₂) (x₁, d₁))
    (draws : ∀ x d, RfcScaleCourse M R k s x d → M.le (rfcScaleSum M d (n + 1)) (worth x d))
    (coupledKeeps : ∀ x d, RfcScaleCourse M R k s x d → (∀ t, t ≤ n + 1 → M.le m (x t)) →
      M.le (worth x d) (M.add (rfcScaleSum M d (n + 1)) M.zero))
    (aboveLt : ∀ x d, RfcScaleCourse M R k s x d → (∀ t, t ≤ n + 1 → M.le m (x t)) →
      lt (M.add (x (n + 1)) (rfcScaleSum M d (n + 1))) (M.add (M.add s (R s)) (M.times n q)))
    (hd₀ : M.add y d₀ = M.add s (R s)) (hd₀Le : M.le d₀ k)
    (hdEnd : M.add e dEnd = M.add y q) (hdEndLe : M.le dEnd k)
    (hqEq : R y = q) (hqLe : M.le q k) (hEndR : M.le e (M.add e (R e)))
    (heLeZero : M.le e M.zero)
    {x d : Nat → V} (front : RfcScaleFrontier (RfcScaleCourse M R k s) better x d)
    (hnPos : 0 < n) :
    ¬ (∀ t, t ≤ n + 1 → M.le m (x t)) := by
  intro hKeeps
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hnPos)
  | succ mIdx =>
    let hx := rfcScaleHoldX s y e (mIdx + 1)
    let hd := rfcScaleHoldD M d₀ q dEnd (mIdx + 1)
    have hHoldC : RfcScaleCourse M R k s hx hd :=
      rfc_fsl_hold_course_valid M hZeroLe hd₀ hd₀Le hdEnd hdEndLe hqEq hqLe hEndR hnPos
    have hWorthHold := draws hx hd hHoldC
    have hWorthX := M.le_trans (coupledKeeps x d front.1 hKeeps) (M.le_of_eq (M.add_zero _))
    have hNotLtX : lt (M.add (x (mIdx + 2)) (rfcScaleSum M d (mIdx + 2)))
        (M.add (M.add s (R s)) (M.times (mIdx + 1) q)) :=
      aboveLt x d front.1 hKeeps
    have hXLe : lt (rfcScaleSum M d (mIdx + 2))
        (M.add (M.add s (R s)) (M.times (mIdx + 1) q)) := by
      have h0 : M.le (rfcScaleSum M d (mIdx + 2)) (M.add (x (mIdx + 2)) (rfcScaleSum M d (mIdx + 2))) := by
        have h00 := M.add_le_add (hZeroLe (x (mIdx + 2))) (M.le_refl (rfcScaleSum M d (mIdx + 2)))
        rw [M.zero_add] at h00
        exact h00
      exact st.lt_of_le_of_lt h0 hNotLtX
    have hHoldSum := rfc_fsl_hold_add_sum_eq M hI hd₀ hdEnd mIdx
    have hHoldAtLeast : M.le (M.add (M.add s (R s)) (M.times (mIdx + 1) q))
        (rfcScaleSum M hd (mIdx + 2)) := by
      have h1 := M.add_le_add heLeZero (M.le_refl (rfcScaleSum M hd (mIdx + 2)))
      rw [M.zero_add] at h1
      rw [← hHoldSum]
      exact h1
    have hWorthLt : lt (worth x d) (worth hx hd) :=
      st.lt_of_le_of_lt hWorthX (st.lt_of_lt_of_le hXLe (M.le_trans hHoldAtLeast hWorthHold))
    exact front.2 hx hd hHoldC (rising x d hx hd hWorthLt)

/-- **Scale-Free Frontier Theorem 3 (`scale_frontier_rebuilds_monotone`):**
Over ANY `(OrderedScale V, lt)` satisfying `hLin`, any admissible rebuilding candidate cannot
strictly exceed a frontier course's worth, forcing `M.le (worth xReb dReb) (worth x d)`. -/
theorem scale_frontier_rebuilds_monotone {V : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (hLin : ∀ a b : V, M.le a b ∨ lt b a)
    {Adm : (Nat → V) → (Nat → V) → Prop}
    {better : ((Nat → V) × (Nat → V)) → ((Nat → V) × (Nat → V)) → Prop}
    {worth : (Nat → V) → (Nat → V) → V}
    (rising : ∀ x₁ d₁ x₂ d₂, lt (worth x₁ d₁) (worth x₂ d₂) → better (x₂, d₂) (x₁, d₁))
    {x d xReb dReb : Nat → V} (front : RfcScaleFrontier Adm better x d)
    (hRebAdm : Adm xReb dReb) :
    M.le (worth xReb dReb) (worth x d) :=
  match hLin (worth xReb dReb) (worth x d) with
  | .inl hLe => hLe
  | .inr hLt => False.elim (front.2 xReb dReb hRebAdm (rising x d xReb dReb hLt))

/-! ### Archimedean Finite-Time Exhaustion vs. Constructive Dense Scale Separation -/

/-- Archimedean property on `(OrderedScale V, lt)`: every level `x` is exceeded by `k` copies of
any positive quantum `q`. -/
def RfcArchimedeanScale {V : Type} (M : OrderedScale V) (lt : V → V → Prop) : Prop :=
  ∀ x q : V, lt M.zero q → ∃ k : Nat, M.le x (M.times k q)

theorem rfc_fsl_nat_times_eq_mul (n d : Nat) : natOrderedScale.times n d = n * d := by
  induction n with
  | zero => exact (Nat.zero_mul d).symm
  | succ k ih =>
    change natOrderedScale.times k d + d = (k + 1) * d
    rw [ih, Nat.succ_mul]

/-- `natOrderedScale` satisfies `RfcArchimedeanScale` (`0` axioms). -/
theorem rfc_fsl_natOrderedScale_archimedean : RfcArchimedeanScale natOrderedScale Nat.lt := by
  intro x q hqPos
  refine ⟨x, ?_⟩
  change x ≤ natOrderedScale.times x q
  rw [rfc_fsl_nat_times_eq_mul]
  exact Nat.le_mul_of_pos_right x hqPos

/-- **Archimedean Finite-Time Exhaustion (`scale_frontier_archimedean_exhausts`):**
On ANY Archimedean `(Interchange + RightCancellative)` `OrderedScale`, any course draining at least
a uniform positive quantum `q` at every step exhausts below zero in finitely many steps (`x k ≤ 0`). -/
theorem scale_frontier_archimedean_exhausts {V : Type} (M : OrderedScale V) (lt : V → V → Prop)
    (hI : Interchange M) (hRC : RightCancellative M) (hArch : RfcArchimedeanScale M lt)
    {q : V} (hqPos : lt M.zero q) (x : Nat → V)
    (hDrain : ∀ t, M.le (M.add (x (t + 1)) q) (x t)) :
    ∃ k : Nat, M.le (x k) M.zero := by
  have hSumDrain : ∀ t, M.le (M.add (x t) (M.times t q)) (x 0) := by
    intro t
    induction t with
    | zero =>
      change M.le (M.add (x 0) M.zero) (x 0)
      rw [M.add_zero]
      exact M.le_refl (x 0)
    | succ j ih =>
      have hStep := M.add_le_add ih (hDrain j)
      have hL : M.add (M.add (x j) (M.times j q)) (M.add (x (j + 1)) q) =
          M.add (M.add (x (j + 1)) (M.times (j + 1) q)) (x j) := by
        calc M.add (M.add (x j) (M.times j q)) (M.add (x (j + 1)) q)
            = M.add (M.add (x j) (x (j + 1))) (M.add (M.times j q) q) :=
              hI (x j) (M.times j q) (x (j + 1)) q
          _ = M.add (M.add (x (j + 1)) (x j)) (M.times (j + 1) q) := by
              rw [M.add_comm_of_interchange hI (x j) (x (j + 1))]
              rfl
          _ = M.add (x (j + 1)) (M.add (x j) (M.times (j + 1) q)) :=
              M.add_assoc_of_interchange hI _ _ _
          _ = M.add (x (j + 1)) (M.add (M.times (j + 1) q) (x j)) := by
              rw [M.add_comm_of_interchange hI (x j) (M.times (j + 1) q)]
          _ = M.add (M.add (x (j + 1)) (M.times (j + 1) q)) (x j) :=
              (M.add_assoc_of_interchange hI _ _ _).symm
      have hR : M.add (x 0) (x j) = M.add (x 0) (x j) := rfl
      rw [hL, hR] at hStep
      exact hRC hStep
  match hArch (x 0) q hqPos with
  | ⟨k, hk⟩ =>
    refine ⟨k, ?_⟩
    have hLe := M.le_trans (hSumDrain k) hk
    exact hRC (M.le_trans hLe (M.le_of_eq (M.zero_add (M.times k q)).symm))

/-- Constructive positive dyadic `num / 2^exp` (`0` axioms). -/
structure RfcDensePos where
  num : Nat
  exp : Nat
  pos : 0 < num

def rfcPow2 : Nat → Nat
  | 0 => 1
  | e + 1 => 2 * rfcPow2 e

theorem rfc_fsl_pow2_pos : ∀ e, 0 < rfcPow2 e
  | 0 => Nat.zero_lt_one
  | e + 1 => Nat.mul_pos (Nat.succ_pos 1) (rfc_fsl_pow2_pos e)

theorem rfc_fsl_pow2_add (a b : Nat) : rfcPow2 (a + b) = rfcPow2 a * rfcPow2 b := by
  induction a with
  | zero => rw [Nat.zero_add]; change rfcPow2 b = 1 * rfcPow2 b; rw [Nat.one_mul]
  | succ k ih =>
    rw [Nat.add_right_comm k 1 b]
    change 2 * rfcPow2 (k + b) = (2 * rfcPow2 k) * rfcPow2 b
    rw [ih, Becoming.mul_assoc_nat]

def RfcDensePos.add (a b : RfcDensePos) : RfcDensePos where
  num := a.num * rfcPow2 b.exp + b.num * rfcPow2 a.exp
  exp := a.exp + b.exp
  pos := Nat.add_pos_left (Nat.mul_pos a.pos (rfc_fsl_pow2_pos b.exp)) _

def RfcDensePos.le (a b : RfcDensePos) : Prop :=
  a.num * rfcPow2 b.exp ≤ b.num * rfcPow2 a.exp

def RfcDensePos.lt (a b : RfcDensePos) : Prop :=
  a.num * rfcPow2 b.exp < b.num * rfcPow2 a.exp

def rfcDenseAddOpt : Option RfcDensePos → Option RfcDensePos → Option RfcDensePos
  | none, y => y
  | x, none => x
  | some a, some b => some (RfcDensePos.add a b)

def rfcDenseLeOpt : Option RfcDensePos → Option RfcDensePos → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => RfcDensePos.le a b

def rfcDenseLtOpt : Option RfcDensePos → Option RfcDensePos → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some a, some b => RfcDensePos.lt a b

theorem rfc_fsl_densePos_eq {a b : RfcDensePos} (hn : a.num = b.num) (he : a.exp = b.exp) : a = b := by
  cases a; cases b; dsimp at hn he; subst hn; subst he; rfl

theorem rfc_fsl_densePos_add_comm (a b : RfcDensePos) : RfcDensePos.add a b = RfcDensePos.add b a :=
  rfc_fsl_densePos_eq (Nat.add_comm _ _) (Nat.add_comm a.exp b.exp)

theorem rfc_fsl_densePos_add_assoc (a b c : RfcDensePos) :
    RfcDensePos.add (RfcDensePos.add a b) c = RfcDensePos.add a (RfcDensePos.add b c) := by
  refine rfc_fsl_densePos_eq ?_ (Nat.add_assoc a.exp b.exp c.exp)
  show (a.num * rfcPow2 b.exp + b.num * rfcPow2 a.exp) * rfcPow2 c.exp +
      c.num * rfcPow2 (a.exp + b.exp) =
    a.num * rfcPow2 (b.exp + c.exp) +
      (b.num * rfcPow2 c.exp + c.num * rfcPow2 b.exp) * rfcPow2 a.exp
  rw [Becoming.add_mul_split, Becoming.add_mul_split, rfc_fsl_pow2_add b.exp c.exp,
    rfc_fsl_pow2_add a.exp b.exp, Becoming.mul_assoc_nat a.num (rfcPow2 b.exp) (rfcPow2 c.exp),
    Becoming.mul_assoc_nat b.num (rfcPow2 a.exp) (rfcPow2 c.exp),
    Nat.mul_comm (rfcPow2 a.exp) (rfcPow2 c.exp), ← Becoming.mul_assoc_nat b.num (rfcPow2 c.exp) (rfcPow2 a.exp),
    Nat.mul_comm (rfcPow2 a.exp) (rfcPow2 b.exp), ← Becoming.mul_assoc_nat c.num (rfcPow2 b.exp) (rfcPow2 a.exp),
    Nat.add_assoc]

theorem rfc_fsl_densePos_le_trans {a b c : RfcDensePos}
    (hab : RfcDensePos.le a b) (hbc : RfcDensePos.le b c) : RfcDensePos.le a c := by
  have h1 : (a.num * rfcPow2 c.exp) * rfcPow2 b.exp ≤ b.num * rfcPow2 a.exp * rfcPow2 c.exp := by
    have hMul := Nat.mul_le_mul_right (rfcPow2 c.exp) hab
    rw [Becoming.mul_assoc_nat a.num (rfcPow2 b.exp) (rfcPow2 c.exp),
      Nat.mul_comm (rfcPow2 b.exp) (rfcPow2 c.exp),
      ← Becoming.mul_assoc_nat a.num (rfcPow2 c.exp) (rfcPow2 b.exp)] at hMul
    exact hMul
  have h2 : b.num * rfcPow2 a.exp * rfcPow2 c.exp ≤ (c.num * rfcPow2 a.exp) * rfcPow2 b.exp := by
    have hMul := Nat.mul_le_mul_right (rfcPow2 a.exp) hbc
    rw [Becoming.mul_assoc_nat b.num (rfcPow2 c.exp) (rfcPow2 a.exp),
      Nat.mul_comm (rfcPow2 c.exp) (rfcPow2 a.exp),
      ← Becoming.mul_assoc_nat b.num (rfcPow2 a.exp) (rfcPow2 c.exp),
      Becoming.mul_assoc_nat c.num (rfcPow2 b.exp) (rfcPow2 a.exp),
      Nat.mul_comm (rfcPow2 b.exp) (rfcPow2 a.exp),
      ← Becoming.mul_assoc_nat c.num (rfcPow2 a.exp) (rfcPow2 b.exp)] at hMul
    exact hMul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) (rfc_fsl_pow2_pos b.exp)

theorem rfc_fsl_densePos_add_le_add {a b c d : RfcDensePos}
    (hab : RfcDensePos.le a b) (hcd : RfcDensePos.le c d) :
    RfcDensePos.le (RfcDensePos.add a c) (RfcDensePos.add b d) := by
  show (a.num * rfcPow2 c.exp + c.num * rfcPow2 a.exp) * rfcPow2 (b.exp + d.exp) ≤
    (b.num * rfcPow2 d.exp + d.num * rfcPow2 b.exp) * rfcPow2 (a.exp + c.exp)
  rw [Becoming.add_mul_split, Becoming.add_mul_split, rfc_fsl_pow2_add b.exp d.exp,
    rfc_fsl_pow2_add a.exp c.exp]
  have h1 : a.num * rfcPow2 c.exp * (rfcPow2 b.exp * rfcPow2 d.exp) ≤
      b.num * rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := by
    have hm1 := Nat.mul_le_mul_right (rfcPow2 c.exp * rfcPow2 d.exp) hab
    have hl1 : a.num * rfcPow2 b.exp * (rfcPow2 c.exp * rfcPow2 d.exp) =
        a.num * rfcPow2 c.exp * (rfcPow2 b.exp * rfcPow2 d.exp) := by
      calc a.num * rfcPow2 b.exp * (rfcPow2 c.exp * rfcPow2 d.exp)
          = a.num * (rfcPow2 b.exp * (rfcPow2 c.exp * rfcPow2 d.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = a.num * (rfcPow2 c.exp * (rfcPow2 b.exp * rfcPow2 d.exp)) := by
            rw [← Becoming.mul_assoc_nat (rfcPow2 b.exp) (rfcPow2 c.exp) (rfcPow2 d.exp),
              Nat.mul_comm (rfcPow2 b.exp) (rfcPow2 c.exp),
              Becoming.mul_assoc_nat (rfcPow2 c.exp) (rfcPow2 b.exp) (rfcPow2 d.exp)]
        _ = a.num * rfcPow2 c.exp * (rfcPow2 b.exp * rfcPow2 d.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    have hr1 : b.num * rfcPow2 a.exp * (rfcPow2 c.exp * rfcPow2 d.exp) =
        b.num * rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := by
      calc b.num * rfcPow2 a.exp * (rfcPow2 c.exp * rfcPow2 d.exp)
          = b.num * (rfcPow2 a.exp * (rfcPow2 c.exp * rfcPow2 d.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = b.num * (rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 c.exp)) := by
            rw [Nat.mul_comm (rfcPow2 a.exp) (rfcPow2 c.exp * rfcPow2 d.exp),
              Nat.mul_comm (rfcPow2 c.exp) (rfcPow2 d.exp),
              Becoming.mul_assoc_nat (rfcPow2 d.exp) (rfcPow2 c.exp) (rfcPow2 a.exp),
              Nat.mul_comm (rfcPow2 c.exp) (rfcPow2 a.exp)]
        _ = b.num * rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    rw [hl1, hr1] at hm1
    exact hm1
  have h2 : c.num * rfcPow2 a.exp * (rfcPow2 b.exp * rfcPow2 d.exp) ≤
      d.num * rfcPow2 b.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := by
    have hm2 := Nat.mul_le_mul_right (rfcPow2 a.exp * rfcPow2 b.exp) hcd
    have hl2 : c.num * rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 b.exp) =
        c.num * rfcPow2 a.exp * (rfcPow2 b.exp * rfcPow2 d.exp) := by
      calc c.num * rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 b.exp)
          = c.num * (rfcPow2 d.exp * (rfcPow2 a.exp * rfcPow2 b.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = c.num * (rfcPow2 a.exp * (rfcPow2 b.exp * rfcPow2 d.exp)) := by
            rw [Nat.mul_comm (rfcPow2 d.exp) (rfcPow2 a.exp * rfcPow2 b.exp),
              Becoming.mul_assoc_nat (rfcPow2 a.exp) (rfcPow2 b.exp) (rfcPow2 d.exp)]
        _ = c.num * rfcPow2 a.exp * (rfcPow2 b.exp * rfcPow2 d.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    have hr2 : d.num * rfcPow2 c.exp * (rfcPow2 a.exp * rfcPow2 b.exp) =
        d.num * rfcPow2 b.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := by
      calc d.num * rfcPow2 c.exp * (rfcPow2 a.exp * rfcPow2 b.exp)
          = d.num * (rfcPow2 c.exp * (rfcPow2 a.exp * rfcPow2 b.exp)) := Becoming.mul_assoc_nat _ _ _
        _ = d.num * (rfcPow2 b.exp * (rfcPow2 a.exp * rfcPow2 c.exp)) := by
            rw [Nat.mul_comm (rfcPow2 a.exp) (rfcPow2 b.exp),
              ← Becoming.mul_assoc_nat (rfcPow2 c.exp) (rfcPow2 b.exp) (rfcPow2 a.exp),
              Nat.mul_comm (rfcPow2 c.exp) (rfcPow2 b.exp),
              Becoming.mul_assoc_nat (rfcPow2 b.exp) (rfcPow2 c.exp) (rfcPow2 a.exp),
              Nat.mul_comm (rfcPow2 c.exp) (rfcPow2 a.exp)]
        _ = d.num * rfcPow2 b.exp * (rfcPow2 a.exp * rfcPow2 c.exp) := (Becoming.mul_assoc_nat _ _ _).symm
    rw [hl2, hr2] at hm2
    exact hm2
  exact Nat.add_le_add h1 h2

/-- Dense dyadic `OrderedScale (Option RfcDensePos)` (`0` axioms). -/
def rfcDenseScale : OrderedScale (Option RfcDensePos) where
  zero := none
  add := rfcDenseAddOpt
  le := rfcDenseLeOpt
  le_refl x := by
    cases x with
    | none => trivial
    | some _ => exact Nat.le_refl _
  le_trans {a b c} hab hbc := by
    cases a with
    | none => trivial
    | some x =>
      cases b with
      | none => exact False.elim hab
      | some y =>
        cases c with
        | none => exact False.elim hbc
        | some z => exact rfc_fsl_densePos_le_trans hab hbc
  zero_add _ := rfl
  add_zero x := by cases x <;> rfl
  add_le_add {a b c d} hab hcd := by
    cases a with
    | none =>
      cases c with
      | none =>
        change rfcDenseLeOpt none (rfcDenseAddOpt b d)
        trivial
      | some z =>
        cases d with
        | none => exact False.elim hcd
        | some w =>
          cases b with
          | none => exact hcd
          | some u =>
            show RfcDensePos.le z (RfcDensePos.add u w)
            have hSub : RfcDensePos.le w (RfcDensePos.add u w) := by
              show w.num * rfcPow2 (u.exp + w.exp) ≤ (u.num * rfcPow2 w.exp + w.num * rfcPow2 u.exp) * rfcPow2 w.exp
              rw [Becoming.add_mul_split, rfc_fsl_pow2_add]
              rw [Becoming.mul_assoc_nat w.num (rfcPow2 u.exp) (rfcPow2 w.exp),
                Nat.mul_comm (rfcPow2 u.exp) (rfcPow2 w.exp),
                ← Becoming.mul_assoc_nat w.num (rfcPow2 w.exp) (rfcPow2 u.exp)]
              exact Nat.le_add_left _ _
            exact rfc_fsl_densePos_le_trans hcd hSub
    | some x =>
      cases b with
      | none => exact False.elim hab
      | some y =>
        cases c with
        | none =>
          cases d with
          | none => exact hab
          | some w =>
            show RfcDensePos.le x (RfcDensePos.add y w)
            have hSub : RfcDensePos.le y (RfcDensePos.add y w) := by
              show y.num * rfcPow2 (y.exp + w.exp) ≤ (y.num * rfcPow2 w.exp + w.num * rfcPow2 y.exp) * rfcPow2 y.exp
              rw [Becoming.add_mul_split, rfc_fsl_pow2_add]
              rw [Nat.mul_comm (rfcPow2 y.exp) (rfcPow2 w.exp),
                ← Becoming.mul_assoc_nat y.num (rfcPow2 w.exp) (rfcPow2 y.exp)]
              exact Nat.le_add_right _ _
            exact rfc_fsl_densePos_le_trans hab hSub
        | some z =>
          cases d with
          | none => exact False.elim hcd
          | some w => exact rfc_fsl_densePos_add_le_add hab hcd

theorem rfc_fsl_denseScale_add_comm (x y : Option RfcDensePos) :
    rfcDenseScale.add x y = rfcDenseScale.add y x := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b => exact congrArg some (rfc_fsl_densePos_add_comm a b)

theorem rfc_fsl_denseScale_add_assoc (x y z : Option RfcDensePos) :
    rfcDenseScale.add (rfcDenseScale.add x y) z = rfcDenseScale.add x (rfcDenseScale.add y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none => rfl
      | some c => exact congrArg some (rfc_fsl_densePos_add_assoc a b c)

theorem rfc_fsl_denseScale_interchange : Interchange rfcDenseScale :=
  OrderedScale.interchange_of_comm_assoc rfcDenseScale
    rfc_fsl_denseScale_add_comm rfc_fsl_denseScale_add_assoc

theorem rfc_fsl_denseScale_rightCancellative : RightCancellative rfcDenseScale := by
  intro a b c hLe
  cases c with
  | none =>
    cases a <;> cases b <;> exact hLe
  | some c0 =>
    cases a with
    | none => trivial
    | some a0 =>
      cases b with
      | none =>
        change (a0.num * rfcPow2 c0.exp + c0.num * rfcPow2 a0.exp) * rfcPow2 c0.exp ≤
          c0.num * rfcPow2 (a0.exp + c0.exp) at hLe
        rw [Becoming.add_mul_split, rfc_fsl_pow2_add,
          Becoming.mul_assoc_nat c0.num (rfcPow2 a0.exp) (rfcPow2 c0.exp)] at hLe
        have hPos : 0 < a0.num * rfcPow2 c0.exp * rfcPow2 c0.exp :=
          Nat.mul_pos (Nat.mul_pos a0.pos (rfc_fsl_pow2_pos c0.exp)) (rfc_fsl_pow2_pos c0.exp)
        exact Nat.not_lt_of_ge hLe (Nat.lt_add_of_pos_left hPos)
      | some b0 =>
        change (a0.num * rfcPow2 c0.exp + c0.num * rfcPow2 a0.exp) * rfcPow2 (b0.exp + c0.exp) ≤
          (b0.num * rfcPow2 c0.exp + c0.num * rfcPow2 b0.exp) * rfcPow2 (a0.exp + c0.exp) at hLe
        rw [Becoming.add_mul_split, Becoming.add_mul_split,
          rfc_fsl_pow2_add b0.exp c0.exp, rfc_fsl_pow2_add a0.exp c0.exp] at hLe
        have hSame : c0.num * rfcPow2 a0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp) =
            c0.num * rfcPow2 b0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp) := by
          calc c0.num * rfcPow2 a0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp)
              = c0.num * (rfcPow2 a0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp)) := Becoming.mul_assoc_nat _ _ _
            _ = c0.num * (rfcPow2 b0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp)) := by
                rw [← Becoming.mul_assoc_nat (rfcPow2 a0.exp) (rfcPow2 b0.exp) (rfcPow2 c0.exp),
                  Nat.mul_comm (rfcPow2 a0.exp) (rfcPow2 b0.exp),
                  Becoming.mul_assoc_nat (rfcPow2 b0.exp) (rfcPow2 a0.exp) (rfcPow2 c0.exp)]
            _ = c0.num * rfcPow2 b0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp) := (Becoming.mul_assoc_nat _ _ _).symm
        rw [hSame] at hLe
        have hCancelSum := Becoming.le_of_add_le_add_right _ hLe
        have hL2 : a0.num * rfcPow2 c0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp) =
            (a0.num * rfcPow2 b0.exp) * (rfcPow2 c0.exp * rfcPow2 c0.exp) := by
          calc a0.num * rfcPow2 c0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp)
              = a0.num * (rfcPow2 c0.exp * (rfcPow2 b0.exp * rfcPow2 c0.exp)) := Becoming.mul_assoc_nat _ _ _
            _ = a0.num * (rfcPow2 b0.exp * (rfcPow2 c0.exp * rfcPow2 c0.exp)) := by
                rw [← Becoming.mul_assoc_nat (rfcPow2 c0.exp) (rfcPow2 b0.exp) (rfcPow2 c0.exp),
                  Nat.mul_comm (rfcPow2 c0.exp) (rfcPow2 b0.exp),
                  Becoming.mul_assoc_nat (rfcPow2 b0.exp) (rfcPow2 c0.exp) (rfcPow2 c0.exp)]
            _ = (a0.num * rfcPow2 b0.exp) * (rfcPow2 c0.exp * rfcPow2 c0.exp) := (Becoming.mul_assoc_nat _ _ _).symm
        have hR2 : b0.num * rfcPow2 c0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp) =
            (b0.num * rfcPow2 a0.exp) * (rfcPow2 c0.exp * rfcPow2 c0.exp) := by
          calc b0.num * rfcPow2 c0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp)
              = b0.num * (rfcPow2 c0.exp * (rfcPow2 a0.exp * rfcPow2 c0.exp)) := Becoming.mul_assoc_nat _ _ _
            _ = b0.num * (rfcPow2 a0.exp * (rfcPow2 c0.exp * rfcPow2 c0.exp)) := by
                rw [← Becoming.mul_assoc_nat (rfcPow2 c0.exp) (rfcPow2 a0.exp) (rfcPow2 c0.exp),
                  Nat.mul_comm (rfcPow2 c0.exp) (rfcPow2 a0.exp),
                  Becoming.mul_assoc_nat (rfcPow2 a0.exp) (rfcPow2 c0.exp) (rfcPow2 c0.exp)]
            _ = (b0.num * rfcPow2 a0.exp) * (rfcPow2 c0.exp * rfcPow2 c0.exp) := (Becoming.mul_assoc_nat _ _ _).symm
        rw [hL2, hR2] at hCancelSum
        exact Nat.le_of_mul_le_mul_right hCancelSum
          (Nat.mul_pos (rfc_fsl_pow2_pos c0.exp) (rfc_fsl_pow2_pos c0.exp))

/-- Concrete Zeno level `(2^t + 1) / 2^(t + 1) = 1/2 + 1/2^(t + 1)` and step gap `1 / 2^(t + 2)`. -/
def rfcZenoHalfPlus (t : Nat) : Option RfcDensePos :=
  some ⟨rfcPow2 t + 1, t + 1, Nat.succ_pos _⟩

def rfcZenoStepGap (t : Nat) : Option RfcDensePos :=
  some ⟨1, t + 2, Nat.zero_lt_one⟩

def rfcDyadicHalf : Option RfcDensePos :=
  some ⟨1, 1, Nat.zero_lt_one⟩

theorem rfc_fsl_zeno_exact_drop_le (t : Nat) :
    rfcDenseScale.le (rfcDenseScale.add (rfcZenoHalfPlus (t + 1)) (rfcZenoStepGap t)) (rfcZenoHalfPlus t) := by
  show ((rfcPow2 (t + 1) + 1) * rfcPow2 (t + 2) + 1 * rfcPow2 (t + 2)) * rfcPow2 (t + 1) ≤
    (rfcPow2 t + 1) * rfcPow2 (t + 2 + (t + 2))
  have hPowSucc : rfcPow2 (t + 1) = 2 * rfcPow2 t := rfl
  have hNum : (rfcPow2 (t + 1) + 1) * rfcPow2 (t + 2) + 1 * rfcPow2 (t + 2) =
      2 * (rfcPow2 t + 1) * rfcPow2 (t + 2) := by
    calc (rfcPow2 (t + 1) + 1) * rfcPow2 (t + 2) + 1 * rfcPow2 (t + 2)
        = (rfcPow2 (t + 1) + 1 + 1) * rfcPow2 (t + 2) := (Becoming.add_mul_split _ _ _).symm
      _ = 2 * rfcPow2 t * rfcPow2 (t + 2) + 2 * 1 * rfcPow2 (t + 2) := by
          rw [hPowSucc, Nat.add_assoc, Becoming.add_mul_split]
      _ = 2 * (rfcPow2 t + 1) * rfcPow2 (t + 2) := by
          rw [← Becoming.add_mul_split, ← Nat.mul_add 2 (rfcPow2 t) 1]
  have hPowL : rfcPow2 (t + 2) * rfcPow2 (t + 1) = rfcPow2 (t + 2 + (t + 1)) :=
    (rfc_fsl_pow2_add (t + 2) (t + 1)).symm
  have hExp : 2 * rfcPow2 (t + 2 + (t + 1)) = rfcPow2 (t + 2 + (t + 2)) := rfl
  rw [hNum]
  have hEq : 2 * (rfcPow2 t + 1) * rfcPow2 (t + 2) * rfcPow2 (t + 1) =
      (rfcPow2 t + 1) * rfcPow2 (t + 2 + (t + 2)) := by
    rw [Nat.mul_comm 2 (rfcPow2 t + 1),
      Becoming.mul_assoc_nat ((rfcPow2 t + 1) * 2) (rfcPow2 (t + 2)) (rfcPow2 (t + 1)),
      Becoming.mul_assoc_nat (rfcPow2 t + 1) 2 (rfcPow2 (t + 2) * rfcPow2 (t + 1)),
      hPowL, hExp]
  exact Nat.le_of_eq hEq

theorem rfc_fsl_zeno_strictly_descending (t : Nat) :
    rfcDenseLtOpt (rfcZenoHalfPlus (t + 1)) (rfcZenoHalfPlus t) := by
  show (rfcPow2 (t + 1) + 1) * rfcPow2 (t + 1) < (rfcPow2 t + 1) * rfcPow2 (t + 2)
  have hPow2 : rfcPow2 (t + 2) = 2 * rfcPow2 (t + 1) := rfl
  have hPow1 : rfcPow2 (t + 1) = 2 * rfcPow2 t := rfl
  rw [hPow2, ← Becoming.mul_assoc_nat (rfcPow2 t + 1) 2 (rfcPow2 (t + 1))]
  have hLtNum : rfcPow2 (t + 1) + 1 < (rfcPow2 t + 1) * 2 := by
    rw [hPow1, Nat.mul_comm (rfcPow2 t + 1) 2, Nat.mul_add]
    exact Nat.lt_succ_self _
  exact Nat.mul_lt_mul_of_pos_right hLtNum (rfc_fsl_pow2_pos (t + 1))

theorem rfc_fsl_zeno_above_half (t : Nat) :
    rfcDenseLtOpt rfcDyadicHalf (rfcZenoHalfPlus t) := by
  show 1 * rfcPow2 (t + 1) < (rfcPow2 t + 1) * rfcPow2 1
  have hPow1 : rfcPow2 (t + 1) = rfcPow2 t * 2 := by
    change 2 * rfcPow2 t = rfcPow2 t * 2
    exact Nat.mul_comm 2 (rfcPow2 t)
  have hPowOne : rfcPow2 1 = 2 := rfl
  rw [Nat.one_mul, hPow1, hPowOne]
  rw [Becoming.add_mul_split]
  exact Nat.lt_add_of_pos_right (Nat.zero_lt_two)

/-- **Dense Scale-Free Escape Separation (`dense_scale_frontier_escapes_fixed_quantum_wall`):**
Over `rfcDenseScale` (`0` axioms, `Interchange`, `RightCancellative`), the strictly decreasing
Zeno trajectory `rfcZenoHalfPlus` obeys step-by-step drain with `rfcZenoStepGap`, stays strictly
above `1/2` forever (`rfcDyadicHalf`), and has step gaps strictly below EVERY uniform positive
quantum `q : RfcDensePos` (explaining why finite-time exhaustion holds on `natOrderedScale` via
`rfc_fsl_natOrderedScale_archimedean` and fails without an Archimedean quantum floor). -/
theorem dense_scale_frontier_escapes_fixed_quantum_wall :
    Interchange rfcDenseScale ∧
    RightCancellative rfcDenseScale ∧
    (∀ t, rfcDenseScale.le (rfcDenseScale.add (rfcZenoHalfPlus (t + 1)) (rfcZenoStepGap t))
      (rfcZenoHalfPlus t)) ∧
    (∀ t, rfcDenseLtOpt (rfcZenoHalfPlus (t + 1)) (rfcZenoHalfPlus t)) ∧
    (∀ t, rfcDenseLtOpt rfcDyadicHalf (rfcZenoHalfPlus t)) ∧
    (∀ q : RfcDensePos, rfcDenseLtOpt (rfcZenoStepGap q.exp) (some q)) := by
  refine ⟨rfc_fsl_denseScale_interchange, rfc_fsl_denseScale_rightCancellative,
    rfc_fsl_zeno_exact_drop_le, rfc_fsl_zeno_strictly_descending, rfc_fsl_zeno_above_half, ?_⟩
  intro q
  show 1 * rfcPow2 q.exp < q.num * rfcPow2 (q.exp + 2)
  have hExp2 : rfcPow2 (q.exp + 2) = rfcPow2 q.exp * 4 := by
    rw [rfc_fsl_pow2_add]
    rfl
  rw [Nat.one_mul, hExp2]
  have h4 : rfcPow2 q.exp < rfcPow2 q.exp * 4 := by
    have hSplit : rfcPow2 q.exp * 4 = rfcPow2 q.exp * 3 + rfcPow2 q.exp := by
      change rfcPow2 q.exp * (3 + 1) = rfcPow2 q.exp * 3 + rfcPow2 q.exp
      rw [Nat.mul_add, Nat.mul_comm (rfcPow2 q.exp) 1, Nat.one_mul]
    rw [hSplit]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (rfc_fsl_pow2_pos q.exp) (Nat.succ_pos 2))
  have hQ : rfcPow2 q.exp * 4 ≤ q.num * (rfcPow2 q.exp * 4) := by
    have hMul := Nat.mul_le_mul_right (rfcPow2 q.exp * 4) q.pos
    rw [Nat.one_mul] at hMul
    exact hMul
  exact Nat.lt_of_lt_of_le h4 hQ

end OrderedScaleFrontiers

/-! ## Part 3: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for scale-frontier traces. -/
def rfcScalePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: rfcScalePrefix n (fun k => tr (k + 1))

def rfcScaleDelayedDrop (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem rfc_fsl_prefix_delayed_eq (T : Nat) :
    rfcScalePrefix T (fun _ => true) = rfcScalePrefix T (rfcScaleDelayedDrop T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : rfcScaleDelayedDrop (k + 1) 0 = true := rfl
    have hTail : (fun m => rfcScaleDelayedDrop (k + 1) (m + 1)) = rfcScaleDelayedDrop k := rfl
    show true :: rfcScalePrefix k (fun _ => true) =
      rfcScaleDelayedDrop (k + 1) 0 :: rfcScalePrefix k (fun m => rfcScaleDelayedDrop (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem rfc_fsl_delayed_at_self (T : Nat) : rfcScaleDelayedDrop T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model–World Boundary (`验 ⊭`) for Item 1 Scale Frontier:**
Observing `T` steps cannot certify eternal frontier persistence against delayed post-horizon drop. -/
theorem item1_frontier_prefix_noncertification (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => rfcScalePrefix T a = rfcScalePrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => rfcScalePrefix T a = rfcScalePrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (rfc_fsl_prefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((rfc_fsl_delayed_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 1 Scale Frontier:**
Exchange-law and ordered-scale frontier dynamics never entail a normative choice. -/
theorem item1_frontier_cannot_entail_normative {D V : Type}
    (scaleLaw : D → V → Prop) (ind : Independent scaleLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : scaleLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', scaleLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end Item1FrontierScaleLift

end RemainingFormalClosures
