import InfiniteDimOperational.MeasureAndCStarBase
import InfiniteDimOperational.MeasureDonskerVaradhan
import OperationalSpace.WillemsDissipative
import EntropyProduction
import Becoming.Viability
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-!
# Thermodynamic Exergy, KL-Exergy Willems Dissipativity, IFT Bridge & Four Sharp Walls

Pillar D + Sharp Failure Walls of `InfiniteDimOperational` (Row `WF0` / Frontier H1). Connects
`Becoming.EntropyProduction` and `MeasureDonskerVaradhan` into `OperationalSpace.Willems` and
`Becoming.Viability.Kernel`, and pins down four exact boundary walls showing every hypothesis does
genuine work:

1. **Exergy Stores to Willems Cyclic Network (`exergyStoresToCyclicNetwork`):**
   Maps any finite closed family of stores obeying `Becoming.EntropyProduction.{StoreLaws, ExchangeLaws}`
   (`T0 > 0`, `u > 0`, nonnegative store/exchange entropy generation `g_c ≥ 0, γ_f ≥ 0`,
   `ReadsLevels`, `ReadsTransfers`) directly into `OperationalSpace.Willems.CyclicNetwork C` with
   storage `V_c = E_c - T0 * S_c` and unit weights:
   - Exact store exergy balance and closed exchange balance (environment heat `Q` cancels!).
   - Non-increasing total exergy, eternal `Becoming.Viability.Kernel` on upper sublevels, and an
     explicit continuing admissible run.
   - Under `Becoming.EntropyProduction.DestroysAtLeast` with positive floor `s > 0`, proves the
     finite-time taking bound `s * takingCount H ≤ u * (stock 0 - stock H) ≤ u * stock 0`.
2. **KL-Exergy Willems Dissipativity (`klExergy_willems_dissipative`):**
   For any equilibrium-preserving Markov kernel `κ ∘ₘ π = π` on an arbitrary `[MeasurableSpace α]`
   and `T0 > 0`, the finite-KL subtype `{ μ : ProbabilityMeasure α // klDiv μ π ≠ ⊤ }` is invariant
   under `κ` (directly from `measure_klDiv_markovKernel_dpi`), giving a zero-supply
   `OperationalSpace.Willems.RelDissipative` system with storage `T0 * (klDiv μ π).toReal`
   certifying `Becoming.Viability.Kernel` on sublevels.
3. **Integral Fluctuation Theorem, Tilted KL Identity & Tail (`ift_tilted_kl_and_tail`):**
   For probability measure `μ`, measurable `Σ : α → ℝ` with `Integrable Σ μ`,
   `Integrable (fun x => Real.exp (-Σ x)) μ`, and `∫ x, Real.exp (-Σ x) ∂μ = 1`:
   identifies `∫ Σ dμ = (klDiv μ (μ.tilted (-Σ))).toReal`, recovers `0 ≤ ∫ Σ dμ`,
   `∫ Σ dμ = 0 ↔ Σ =ᵐ[μ] 0`, and the exponential tail `μ {x | Σ x ≤ -a} ≤ ENNReal.ofReal (exp (-a))`
   composing directly with `Becoming.EntropyProduction.gain_probability_le`.
4. **Four Sharp Walls:**
   - `nonpositive_trace_preserving_expansion_wall`: trace-preserving non-positive map on
     `SignedMeasure ℕ` expanding base-seminorm from `1` to `3`.
   - `singular_measure_kl_top_wall`: `dirac 0 ⊥ₘ dirac 1` has `klDiv = ⊤` and unbounded DV supremum.
   - `landauer_reversible_erasure_wall`: explicit 1-bit reversible Landauer erasure
     (`W = Q_bath = kB * T0 * log 2 > 0`, `ΔS_mem = -kB * log 2`, `γ = 0`) meeting `StoreLaws`,
     `ExchangeLaws`, `ReadsLevels`, `ReadsTransfers`, and `Balances`, yet refuting `Flow.Dissipative`.
   - `dense_halving_no_fixed_quantum_wall`: `V(t) = 2⁻ᵗ` loses `2^{-(t+1)} > 0` every step yet stays
     strictly positive forever (`∀ t, V t > 0`), showing a fixed positive quantum `s > 0` is essential.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory OperationalSpace
  OperationalSpace.Willems Becoming Becoming.EntropyProduction

universe u

/-! ## Section 1: `rtotal` & `Distinct` Helpers for Finite Closed Families -/

theorem rtotal_eq_sum_map {α : Type} (f : α → ℝ) :
    ∀ l : List α, rtotal l f = (l.map f).sum
  | [] => rfl
  | a :: as => congrArg (f a + ·) (rtotal_eq_sum_map f as)

theorem rtotal_univ_toList {C : Type} [Fintype C] (f : C → ℝ) :
    rtotal (Finset.univ.toList : List C) f = ∑ c : C, f c :=
  (rtotal_eq_sum_map f _).trans (Finset.sum_map_toList Finset.univ f)

theorem rtotal_nonneg {α : Type} {f : α → ℝ} :
    ∀ {l : List α}, (∀ x, x ∈ l → 0 ≤ f x) → 0 ≤ rtotal l f
  | [], _ => le_rfl
  | a :: as, h =>
    add_nonneg (h a (by simp))
      (rtotal_nonneg fun x hx => h x (by simp [hx]))

theorem rtotal_mono {α : Type} {f g : α → ℝ} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x ≤ g x) → rtotal l f ≤ rtotal l g
  | [], _ => le_rfl
  | a :: as, h =>
    add_le_add (h a (by simp))
      (rtotal_mono fun x hx => h x (by simp [hx]))

theorem rtotal_swap {α β : Type} (f : α → β → ℝ) :
    ∀ (l₁ : List α) (l₂ : List β),
      rtotal l₁ (fun a => rtotal l₂ (fun b => f a b)) =
        rtotal l₂ (fun b => rtotal l₁ (fun a => f a b))
  | [], l₂ => by
    induction l₂ with
    | nil => rfl
    | cons b bs ih =>
      simp only [rtotal, zero_add] at ih ⊢
      exact ih
  | a :: as, l₂ => by
    simp only [rtotal]
    rw [rtotal_swap f as l₂]
    have hcomb := rtotal_combine l₂ (fun b => f a b) (fun b => rtotal as (fun x => f x b)) 1 1
    simp only [one_mul] at hcomb
    exact hcomb.symm

theorem distinct_of_nodup {α : Type} : ∀ {l : List α}, l.Nodup → Distinct l
  | [], _ => trivial
  | a :: as, h => by
    rw [List.nodup_cons] at h
    exact ⟨h.1, distinct_of_nodup h.2⟩

theorem distinct_univ_toList (C : Type) [Fintype C] :
    Distinct (Finset.univ.toList : List C) :=
  distinct_of_nodup (Finset.nodup_toList Finset.univ)

theorem closedAt_univ_toList {F C : Type} [Fintype C] (L : Flow F C) (t : Nat) :
    L.ClosedAt (Finset.univ.toList : List C) t :=
  fun _ _ c hnot => absurd (Finset.mem_toList.mpr (Finset.mem_univ c)) hnot

/-! ## Section 2: Exergy Stores to Willems `CyclicNetwork` & Finite-Time Taking Bound -/

/-- Cumulative number of formations taking from `cs` across steps `0, 1, ..., H - 1`. -/
def takingCount {F C : Type} (L : Flow F C) (cs : List C) (H : Nat) : Nat :=
  ∑ k ∈ Finset.range H, L.takers cs k

/-- Construct the `OperationalSpace.Willems.CyclicNetwork C` induced by a finite closed family
of thermodynamic stores obeying `StoreLaws` and `ExchangeLaws` with `T0 > 0` and nonnegative
store and exchange entropy generation (`g ≥ 0`, `γ ≥ 0`). -/
noncomputable def exergyCyclicNetwork {F C : Type} [Fintype C]
    (L : Flow F C) (E S : Nat → C → ℝ) (e s : Nat → F → C → ℝ) (g : Nat → C → ℝ)
    (Q γ : Nat → F → ℝ) (T0 : ℝ) (hT0 : 0 < T0)
    (hStores : StoreLaws L E S e s g)
    (hExchanges : ExchangeLaws L T0 e s Q γ)
    (hg_nonneg : ∀ t c, 0 ≤ g t c)
    (hγ_nonneg : ∀ t f, f ∈ L.present t → 0 ≤ γ t f) :
    CyclicNetwork C where
  X _ := Nat
  U _ := Unit
  Y _ := Nat
  comp c :=
    { step := fun t _ t' => t' = t + 1
      out := fun t _ => t
      storage := fun t => E t c - T0 * S t c
      supplyRate := fun _ t => -rtotal (L.present t) (fun f => e t f c - T0 * s t f c)
      dissipative := fun t _ t' hstep => by
        subst hstep
        have hbal := hStores.availableWork T0 t c
        have hg : 0 ≤ T0 * g t c := mul_nonneg hT0.le (hg_nonneg t c)
        linarith }
  Allowed x _ := ∃ t : Nat, ∀ c : C, x c = t
  weight _ := 1
  weight_nonneg _ := zero_le_one
  neutral_supply := fun x _ hAllow => by
    obtain ⟨t, ht⟩ := hAllow
    have hEq :
        (∑ c : C, (1 : ℝ) * (-rtotal (L.present (x c)) (fun f => e (x c) f c - T0 * s (x c) f c))) =
          -rtotal (L.present t) (fun f => rtotal Finset.univ.toList (fun c => e t f c - T0 * s t f c)) := by
      simp_rw [one_mul, ht, Finset.sum_neg_distrib, ← rtotal_univ_toList]
      rw [rtotal_swap]
    change (∑ c : C, (1 : ℝ) * (-rtotal (L.present (x c)) (fun f => e (x c) f c - T0 * s (x c) f c))) ≤ 0
    rw [hEq, neg_nonpos]
    refine rtotal_nonneg fun f hf => ?_
    obtain ⟨hE, hS⟩ := hExchanges Finset.univ.toList t (distinct_univ_toList C)
      (closedAt_univ_toList L t) f hf
    have hsplit : rtotal Finset.univ.toList (fun c => e t f c - T0 * s t f c) =
        rtotal Finset.univ.toList (e t f) - T0 * rtotal Finset.univ.toList (s t f) := by
      have hfn : (fun c => e t f c - T0 * s t f c) = fun c => 1 * e t f c + (-T0) * s t f c :=
        funext fun c => by ring
      rw [hfn, rtotal_combine]
      ring
    have hT0γ : rtotal Finset.univ.toList (fun c => e t f c - T0 * s t f c) = T0 * γ t f := by
      have hheat : T0 * rtotal Finset.univ.toList (s t f) + T0 * γ t f = Q t f := by
        rw [← mul_add, hS, mul_div_cancel₀ _ hT0.ne']
      linarith
    rw [hT0γ]
    exact mul_nonneg hT0.le (hγ_nonneg t f hf)

/-- Canonical synchronized continuing run `n ↦ (fun _ => n)` of `exergyCyclicNetwork`. -/
noncomputable def exergyNetworkRun {F C : Type} [Fintype C]
    (L : Flow F C) (E S : Nat → C → ℝ) (e s : Nat → F → C → ℝ) (g : Nat → C → ℝ)
    (Q γ : Nat → F → ℝ) (T0 : ℝ) (hT0 : 0 < T0)
    (hStores : StoreLaws L E S e s g)
    (hExchanges : ExchangeLaws L T0 e s Q γ)
    (hg_nonneg : ∀ t c, 0 ≤ g t c)
    (hγ_nonneg : ∀ t f, f ∈ L.present t → 0 ≤ γ t f) :
    Becoming.Run (exergyCyclicNetwork L E S e s g Q γ T0 hT0 hStores hExchanges hg_nonneg hγ_nonneg).networkProcess where
  state n _ := n
  act _ _ := ()
  step n := ⟨⟨n, fun _ => rfl⟩, fun _ => rfl⟩

/-- **Exergy-to-Willems Bridge & Finite-Time Taking Bound (`exergyStoresToCyclicNetwork`):**
On any finite closed family of stores satisfying `StoreLaws`, `ExchangeLaws`, `T0 > 0`, `u > 0`,
`g ≥ 0`, `γ ≥ 0`, `ReadsLevels`, and `ReadsTransfers`:
1. Exact store exergy balance holds at every store `c` and time `t`.
2. Closed exchange exergy balance holds with environment heat `Q` cancelling:
   `∑_c (e_{fc} - T0 s_{fc}) = T0 * γ_f ≥ 0`.
3. `N := exergyCyclicNetwork ...` has total storage `N.totalStorage (fun _ => t) = u * stock t`,
   non-increasing along steps, certifying eternal `Becoming.Viability.Kernel` on every sublevel
   `{x | N.totalStorage x ≤ R}` with continuing admissible run `exergyNetworkRun`.
4. Under `DestroysAtLeast L (fun t f => T0 * γ t f) s_floor` (`0 < s_floor`), proves the finite-time
   taking bound `s_floor * takingCount L cs H ≤ u * (stock 0 - stock H) ≤ u * stock 0`. -/
theorem exergyStoresToCyclicNetwork {F C : Type} [Fintype C]
    (L : Flow F C) (W : Web F C)
    (E S : Nat → C → ℝ) (e s : Nat → F → C → ℝ) (g : Nat → C → ℝ)
    (Q γ : Nat → F → ℝ) (T0 u : ℝ) (hT0 : 0 < T0) (hu : 0 < u)
    (hStores : StoreLaws L E S e s g)
    (hExchanges : ExchangeLaws L T0 e s Q γ)
    (hLevels : ReadsLevels W u (fun t c => E t c - T0 * S t c))
    (hTransfers : ReadsTransfers L u (fun t f c => e t f c - T0 * s t f c))
    (hg_nonneg : ∀ t c, 0 ≤ g t c)
    (hγ_nonneg : ∀ t f, f ∈ L.present t → 0 ≤ γ t f) :
    let cs : List C := Finset.univ.toList
    let N := exergyCyclicNetwork L E S e s g Q γ T0 hT0 hStores hExchanges hg_nonneg hγ_nonneg
    (∀ t c, (E (t + 1) c - T0 * S (t + 1) c) - (E t c - T0 * S t c) =
      -rtotal (L.present t) (fun f => e t f c - T0 * s t f c) - T0 * g t c) ∧
    (∀ t f, f ∈ L.present t →
      rtotal cs (fun c => e t f c - T0 * s t f c) = T0 * γ t f ∧ 0 ≤ T0 * γ t f) ∧
    ExergyBalance L u (fun t f => T0 * γ t f) ∧
    L.Gainless ∧
    (∀ t, N.totalStorage (fun _ => t) = u * (W.stock cs t : ℝ)) ∧
    (∀ t, N.totalStorage (fun _ => t + 1) ≤ N.totalStorage (fun _ => t)) ∧
    (∀ (R : ℝ) (x : C → Nat), N.totalStorage x ≤ R →
      Becoming.Viability.Kernel N.networkProcess (fun y => N.totalStorage y ≤ R) x) ∧
    (∀ {s_floor : ℝ}, 0 < s_floor →
      DestroysAtLeast L (fun t f => T0 * γ t f) s_floor →
      ∀ H : Nat,
        s_floor * (takingCount L cs H : ℝ) ≤
          u * ((W.stock cs 0 : ℝ) - (W.stock cs H : ℝ)) ∧
        u * ((W.stock cs 0 : ℝ) - (W.stock cs H : ℝ)) ≤ u * (W.stock cs 0 : ℝ) ∧
        (takingCount L cs H : ℝ) ≤ (u / s_floor) * (W.stock cs 0 : ℝ)) := by
  intro cs N
  have hExergyBal : ExergyBalance L u (fun t f => T0 * γ t f) :=
    exergyBalance_of_laws hExchanges hTransfers hT0
  have hGainless : L.Gainless :=
    gainless_of_secondLaw hExergyBal (secondLaw_of_generation hT0.le hγ_nonneg) hu
  have hExchBal : ∀ t f, f ∈ L.present t →
      rtotal cs (fun c => e t f c - T0 * s t f c) = T0 * γ t f ∧ 0 ≤ T0 * γ t f := by
    intro t f hf
    obtain ⟨hE, hS⟩ := hExchanges cs t (distinct_univ_toList C) (closedAt_univ_toList L t) f hf
    have hsplit : rtotal cs (fun c => e t f c - T0 * s t f c) =
        rtotal cs (e t f) - T0 * rtotal cs (s t f) := by
      have hfn : (fun c => e t f c - T0 * s t f c) = fun c => 1 * e t f c + (-T0) * s t f c :=
        funext fun c => by ring
      rw [hfn, rtotal_combine]
      ring
    have hheat : T0 * rtotal cs (s t f) + T0 * γ t f = Q t f := by
      rw [← mul_add, hS, mul_div_cancel₀ _ hT0.ne']
    exact ⟨by linarith, mul_nonneg hT0.le (hγ_nonneg t f hf)⟩
  have hStoreBal : ∀ t c, (E (t + 1) c - T0 * S (t + 1) c) - (E t c - T0 * S t c) =
      -rtotal (L.present t) (fun f => e t f c - T0 * s t f c) - T0 * g t c := by
    intro t c
    have h := hStores.availableWork T0 t c
    linarith
  have hTotStock : ∀ t, N.totalStorage (fun _ => t) = u * (W.stock cs t : ℝ) := by
    intro t
    change (∑ c : C, (1 : ℝ) * (E t c - T0 * S t c)) = u * (W.stock cs t : ℝ)
    simp_rw [one_mul, hLevels t, ← Finset.mul_sum]
    congr 1
    rw [Web.stock, cast_total, rtotal_univ_toList]
  have hStepLe : ∀ t, N.totalStorage (fun _ => t + 1) ≤ N.totalStorage (fun _ => t) := fun t =>
    N.totalStorage_step_le (u := fun _ => ()) ⟨⟨t, fun _ => rfl⟩, fun _ => rfl⟩
  have hKern : ∀ (R : ℝ) (x : C → Nat), N.totalStorage x ≤ R →
      Becoming.Viability.Kernel N.networkProcess (fun y => N.totalStorage y ≤ R) x :=
    fun R x hx => N.sublevel_certifies_kernel R (fun _ h => h) hx
  have hStepDrop : ∀ {s_floor : ℝ},
      DestroysAtLeast L (fun t f => T0 * γ t f) s_floor →
      ∀ t : Nat, s_floor * (L.takers cs t : ℝ) ≤
        u * ((W.stock cs t : ℝ) - (W.stock cs (t + 1) : ℝ)) := by
    intro s_floor hFloor t
    have hDrop :
        N.totalStorage (fun _ => t) - N.totalStorage (fun _ => t + 1) =
          rtotal (L.present t) (fun f => T0 * γ t f) + ∑ c : C, T0 * g t c := by
      change (∑ c : C, (1 : ℝ) * (E t c - T0 * S t c)) -
          (∑ c : C, (1 : ℝ) * (E (t + 1) c - T0 * S (t + 1) c)) = _
      simp_rw [one_mul]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ c : C,
          (E t c - T0 * S t c) - (E (t + 1) c - T0 * S (t + 1) c) =
            rtotal (L.present t) (fun f => e t f c - T0 * s t f c) + T0 * g t c := fun c => by
        linarith [hStoreBal t c]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← rtotal_univ_toList, rtotal_swap]
      congr 1
      exact rtotal_congr_on fun f hf => (hExchBal t f hf).1
    have hStoreDiss : 0 ≤ ∑ c : C, T0 * g t c :=
      Finset.sum_nonneg fun c _ => mul_nonneg hT0.le (hg_nonneg t c)
    have hTakersLe : s_floor * (L.takers cs t : ℝ) ≤ rtotal (L.present t) (fun f => T0 * γ t f) := by
      have hcast : s_floor * (L.takers cs t : ℝ) =
          rtotal (L.present t) (fun f => s_floor * (Becoming.sign (total cs (L.take t f)) : ℝ)) := by
        unfold Flow.takers Becoming.count
        rw [cast_total]
        have hcomb := rtotal_combine (L.present t)
          (fun f => (Becoming.sign (total cs (L.take t f)) : ℝ)) (fun _ => 0) s_floor 0
        simp only [zero_mul, add_zero] at hcomb
        exact hcomb.symm
      rw [hcast]
      refine rtotal_mono fun f hf => ?_
      rcases Nat.eq_zero_or_pos (total cs (L.take t f)) with h0 | hpos
      · rw [h0]
        have hs0 : Becoming.sign 0 = 0 := rfl
        rw [hs0, Nat.cast_zero, mul_zero]
        exact (hExchBal t f hf).2
      · rw [Becoming.sign_eq_one hpos]
        simp only [Nat.cast_one, mul_one]
        exact hFloor cs t (distinct_univ_toList C) (closedAt_univ_toList L t) f hf hpos
    have hDiffEq : N.totalStorage (fun _ => t) - N.totalStorage (fun _ => t + 1) =
        u * ((W.stock cs t : ℝ) - (W.stock cs (t + 1) : ℝ)) :=
      (congrArg₂ (· - ·) (hTotStock t) (hTotStock (t + 1))).trans (mul_sub u _ _).symm
    linarith [hDrop, hStoreDiss, hTakersLe, hDiffEq]
  refine ⟨hStoreBal, hExchBal, hExergyBal, hGainless, hTotStock, hStepLe, hKern, ?_⟩
  intro s_floor hs_pos hFloor H
  have hTele : s_floor * (takingCount L cs H : ℝ) ≤
      u * ((W.stock cs 0 : ℝ) - (W.stock cs H : ℝ)) := by
    induction H with
    | zero =>
      simp [takingCount]
    | succ H ih =>
      have hstep := hStepDrop hFloor H
      unfold takingCount at ih ⊢
      rw [Finset.sum_range_succ, Nat.cast_add, mul_add]
      linarith
  have hStockNonneg : 0 ≤ u * (W.stock cs H : ℝ) :=
    mul_nonneg hu.le (Nat.cast_nonneg _)
  have hUpper : u * ((W.stock cs 0 : ℝ) - (W.stock cs H : ℝ)) ≤ u * (W.stock cs 0 : ℝ) := by
    linarith
  have hDiv : (takingCount L cs H : ℝ) ≤ (u / s_floor) * (W.stock cs 0 : ℝ) := by
    have hle : s_floor * (takingCount L cs H : ℝ) ≤ u * (W.stock cs 0 : ℝ) := hTele.trans hUpper
    rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
    linarith
  exact ⟨hTele, hUpper, hDiv⟩

/-! ## Section 3: KL-Exergy Willems Dissipativity on the Invariant Finite-KL Subtype -/

/-- Pushforward of a `ProbabilityMeasure α` along a Markov kernel `κ : Kernel α α`. -/
noncomputable def pushProbabilityMeasure {α : Type u} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (μ : ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨κ ∘ₘ (μ : Measure α), inferInstance⟩

/-- Invariant finite-KL subtype `{ μ : ProbabilityMeasure α // klDiv μ π ≠ ⊤ }` relative to an
equilibrium probability measure `π`. -/
abbrev FiniteKLState {α : Type u} [MeasurableSpace α] (π : ProbabilityMeasure α) : Type u :=
  { μ : ProbabilityMeasure α // klDiv (μ : Measure α) (π : Measure α) ≠ ⊤ }

/-- Pushforward step on `FiniteKLState π` for an equilibrium-preserving Markov kernel `κ ∘ₘ π = π`,
with invariance proved directly from `measure_klDiv_markovKernel_dpi`. -/
noncomputable def finiteKLStep {α : Type u} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (π : ProbabilityMeasure α)
    (hStat : κ ∘ₘ (π : Measure α) = (π : Measure α))
    (μ : FiniteKLState π) : FiniteKLState π :=
  ⟨pushProbabilityMeasure κ μ.1, by
    have hDPI : klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α) ≤
        klDiv (μ.1 : Measure α) (π : Measure α) :=
      calc klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α)
          = klDiv (κ ∘ₘ (μ.1 : Measure α)) (κ ∘ₘ (π : Measure α)) :=
            congrArg (klDiv (κ ∘ₘ (μ.1 : Measure α))) hStat.symm
        _ ≤ klDiv (μ.1 : Measure α) (π : Measure α) :=
            measure_klDiv_markovKernel_dpi κ (μ.1 : Measure α) (π : Measure α)
    exact ne_top_of_le_ne_top μ.2 hDPI⟩

/-- Thermodynamic KL-exergy storage `T0 * (klDiv μ π).toReal` on `FiniteKLState π`. -/
noncomputable def klExergyStorage {α : Type u} [MeasurableSpace α] {π : ProbabilityMeasure α}
    (T0 : ℝ) (μ : FiniteKLState π) : ℝ :=
  T0 * (klDiv (μ.1 : Measure α) (π : Measure α)).toReal

/-- Zero-supply `OperationalSpace.Willems.RelDissipative` open system for KL-exergy relaxation
under an equilibrium-preserving Markov kernel. -/
noncomputable def klExergyWillemsSystem {α : Type u} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (π : ProbabilityMeasure α)
    (hStat : κ ∘ₘ (π : Measure α) = (π : Measure α))
    (T0 : ℝ) (hT0 : 0 < T0) :
    RelDissipative (FiniteKLState π) Unit Unit :=
  RelDissipative.ofDet
    (fun μ _ => finiteKLStep κ π hStat μ)
    (fun _ _ => ())
    (klExergyStorage T0)
    (fun _ _ => 0)
    (fun μ _ => by
      unfold klExergyStorage finiteKLStep pushProbabilityMeasure
      have hDPI : klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α) ≤
          klDiv (μ.1 : Measure α) (π : Measure α) :=
        calc klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α)
            = klDiv (κ ∘ₘ (μ.1 : Measure α)) (κ ∘ₘ (π : Measure α)) :=
              congrArg (klDiv (κ ∘ₘ (μ.1 : Measure α))) hStat.symm
          _ ≤ klDiv (μ.1 : Measure α) (π : Measure α) :=
              measure_klDiv_markovKernel_dpi κ (μ.1 : Measure α) (π : Measure α)
      have hToReal : (klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α)).toReal ≤
          (klDiv (μ.1 : Measure α) (π : Measure α)).toReal :=
        ENNReal.toReal_mono μ.2 hDPI
      have hMul := mul_le_mul_of_nonneg_left hToReal hT0.le
      change T0 * (klDiv (κ ∘ₘ (μ.1 : Measure α)) (π : Measure α)).toReal -
        T0 * (klDiv (μ.1 : Measure α) (π : Measure α)).toReal ≤ 0
      linarith)

/-- **KL-Exergy Willems Dissipativity & Eternal Viability (`klExergy_willems_dissipative`):**
For any equilibrium-preserving Markov kernel `κ ∘ₘ π = π` on an arbitrary `[MeasurableSpace α]`
and `T0 > 0`, the KL-exergy `T0 * (klDiv μ π).toReal` on the invariant finite-KL subtype
`FiniteKLState π` forms a zero-supply `RelDissipative` system whose sublevels certify eternal
`Becoming.Viability.Kernel` with explicit continuing runs. -/
theorem klExergy_willems_dissipative {α : Type u} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (π : ProbabilityMeasure α)
    (hStat : κ ∘ₘ (π : Measure α) = (π : Measure α))
    (T0 : ℝ) (hT0 : 0 < T0) (R : ℝ) (μ₀ : FiniteKLState π)
    (hInit : klExergyStorage T0 μ₀ ≤ R) :
    let sys := klExergyWillemsSystem κ π hStat T0 hT0
    Becoming.Viability.Kernel (sys.toProcess (fun _ _ => True))
      (fun μ => klExergyStorage T0 μ ≤ R) μ₀ ∧
    ∃ r : Becoming.Run (sys.toProcess (fun _ _ => True)),
      r.state 0 = μ₀ ∧ ∀ n : Nat, klExergyStorage T0 (r.state n) ≤ R := by
  intro sys
  have hKern : Becoming.Viability.Kernel (sys.toProcess (fun _ _ => True))
      (fun μ => klExergyStorage T0 μ ≤ R) μ₀ :=
    sys.sublevel_certifies_kernel R (fun _ _ _ => le_rfl) (fun _ h => h) hInit
  let r : Becoming.Run (sys.toProcess (fun _ _ => True)) :=
    { state := fun n => (finiteKLStep κ π hStat)^[n] μ₀
      act := fun _ => ()
      step := fun n => ⟨trivial, Function.iterate_succ_apply' _ n μ₀⟩ }
  exact ⟨hKern, r, rfl, fun n => hKern.run r n⟩

/-! ## Section 4: Integral Fluctuation Theorem, Tilted KL Identity & Exponential Tail -/

/-- **Integral Fluctuation Theorem, Tilted KL Identity & Tail (`ift_tilted_kl_and_tail`):**
For any probability measure `μ` and entropy production `Σ : α → ℝ` with `Integrable Σ μ`,
`Integrable (fun x => Real.exp (-Σ x)) μ`, and integral fluctuation theorem
`∫ x, Real.exp (-Σ x) ∂μ = 1`:
1. The reverse tilted law `ν := μ.tilted (fun x => -Σ x)` is a probability measure with density
   `exp (-Σ)` relative to `μ`.
2. `llr μ ν =ᵐ[μ] Σ` and `klDiv μ ν ≠ ⊤`.
3. `∫ x, Σ x ∂μ = (klDiv μ ν).toReal`, hence `0 ≤ ∫ x, Σ x ∂μ` and
   `∫ x, Σ x ∂μ = 0 ↔ Σ =ᵐ[μ] 0`.
4. Exponential gain tail bound `∀ a, μ {x | Σ x ≤ -a} ≤ ENNReal.ofReal (Real.exp (-a))`,
   directly matching `Becoming.EntropyProduction.gain_probability_le`. -/
theorem ift_tilted_kl_and_tail {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (σ : α → ℝ)
    (hσ_int : Integrable σ μ)
    (hexp : Integrable (fun x => Real.exp (-σ x)) μ)
    (hIFT : ∫ x, Real.exp (-σ x) ∂μ = 1) :
    let ν := μ.tilted (fun x => -σ x)
    IsProbabilityMeasure ν ∧
    (∀ s : Set α, MeasurableSet s → ν s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (-σ x)) ∂μ) ∧
    (llr μ ν =ᵐ[μ] σ) ∧
    klDiv μ ν ≠ ⊤ ∧
    ∫ x, σ x ∂μ = (klDiv μ ν).toReal ∧
    0 ≤ ∫ x, σ x ∂μ ∧
    (∫ x, σ x ∂μ = 0 ↔ σ =ᵐ[μ] 0) ∧
    (∀ a : ℝ, μ {x | σ x ≤ -a} ≤ ENNReal.ofReal (Real.exp (-a))) := by
  intro ν
  have hProbν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexp
  have hDens : ∀ s : Set α, MeasurableSet s →
      ν s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (-σ x)) ∂μ := fun s hs => by
    rw [tilted_apply' μ (fun x => -σ x) hs]
    simp only [hIFT, div_one]
  have hAC : μ ≪ ν := absolutelyContinuous_tilted hexp
  have hLLR : llr μ ν =ᵐ[μ] σ := by
    filter_upwards [llr_tilted_right (μ := μ) (ν := μ) Measure.AbsolutelyContinuous.rfl hexp,
      llr_self μ] with x hx h0
    rw [hx, hIFT, Real.log_one, add_zero, h0, Pi.zero_apply, add_zero, neg_neg]
  have hIntLLR : Integrable (llr μ ν) μ := (integrable_congr hLLR).mpr hσ_int
  have hKLNeTop : klDiv μ ν ≠ ⊤ := klDiv_ne_top hAC hIntLLR
  have hIntEq : ∫ x, σ x ∂μ = (klDiv μ ν).toReal := by
    rw [toReal_klDiv_of_measure_eq hAC (by simp only [measure_univ])]
    exact (integral_congr_ae hLLR).symm
  have hNonneg : 0 ≤ ∫ x, σ x ∂μ :=
    Becoming.EntropyProduction.expected_production_nonneg hσ_int hexp hIFT
  have hZeroIff : ∫ x, σ x ∂μ = 0 ↔ σ =ᵐ[μ] 0 := by
    constructor
    · intro h0
      rw [hIntEq] at h0
      have hKl0 : klDiv μ ν = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff (klDiv μ ν)).mp h0 with h | htop
        · exact h
        · exact absurd htop hKLNeTop
      have hEqMeas : μ = ν := klDiv_eq_zero_iff.mp hKl0
      filter_upwards [hLLR, llr_self μ] with x hx hself
      rw [← hx, ← hEqMeas, hself]
    · intro hae
      simp [integral_congr_ae hae]
  have hTail : ∀ a : ℝ, μ {x | σ x ≤ -a} ≤ ENNReal.ofReal (Real.exp (-a)) := fun a => by
    have hreal := Becoming.EntropyProduction.gain_probability_le hexp hIFT a
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | σ x ≤ -a})]
    exact ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using hreal)
  exact ⟨hProbν, hDens, hLLR, hKLNeTop, hIntEq, hNonneg, hZeroIff, hTail⟩

/-! ## Section 5: Four Sharp Failure Walls -/

/-- **Wall 1 (`nonpositive_trace_preserving_expansion_wall`):**
Trace preservation alone (without cone positivity) does NOT entail base-seminorm contraction:
the linear map `T(s) := s + s({0}) • (δ₀ - δ₁)` on `SignedMeasure ℕ` preserves total mass
`s Set.univ`, fails positivity on `δ₀`, and expands `baseSeminorm` from `1` to `3`. -/
theorem nonpositive_trace_preserving_expansion_wall :
    ∃ (T : SignedMeasure ℕ →ₗ[ℝ] SignedMeasure ℕ) (ρ : State (signedMeasureBaseNormSpace ℕ)),
      (∀ s : SignedMeasure ℕ, (signedMeasureBaseNormSpace ℕ).trace (T s) =
        (signedMeasureBaseNormSpace ℕ).trace s) ∧
      ¬ (signedMeasureBaseNormSpace ℕ).cone (T ρ.val) ∧
      (signedMeasureBaseNormSpace ℕ).baseSeminorm ρ.val = 1 ∧
      (signedMeasureBaseNormSpace ℕ).baseSeminorm (T ρ.val) = 3 := by
  let δ₀ : SignedMeasure ℕ := (Measure.dirac (0 : ℕ)).toSignedMeasure
  let δ₁ : SignedMeasure ℕ := (Measure.dirac (1 : ℕ)).toSignedMeasure
  let T : SignedMeasure ℕ →ₗ[ℝ] SignedMeasure ℕ :=
    { toFun := fun s => s + s {0} • (δ₀ - δ₁)
      map_add' := fun s t => by
        rw [VectorMeasure.add_apply, add_smul]
        abel
      map_smul' := fun c s => by
        simp only [VectorMeasure.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let ρ : State (signedMeasureBaseNormSpace ℕ) := probabilityMeasureToState (Measure.dirac (0 : ℕ))
  have hδ₀_0 : δ₀ {0} = 1 := by
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton 0), measureReal_def,
      Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton 0)]
    simp
  have hδ₀_1 : δ₀ {1} = 0 := by
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton 1), measureReal_def,
      Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton 1)]
    simp
  have hδ₁_0 : δ₁ {0} = 0 := by
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton 0), measureReal_def,
      Measure.dirac_apply' (1 : ℕ) (measurableSet_singleton 0)]
    simp
  have hδ₁_1 : δ₁ {1} = 1 := by
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton 1), measureReal_def,
      Measure.dirac_apply' (1 : ℕ) (measurableSet_singleton 1)]
    simp
  have hδ₀_univ : δ₀ Set.univ = 1 := by
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]
  have hδ₁_univ : δ₁ Set.univ = 1 := by
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]
  have hTρ : T ρ.val = (2 : ℝ) • δ₀ - δ₁ := by
    change δ₀ + δ₀ {0} • (δ₀ - δ₁) = (2 : ℝ) • δ₀ - δ₁
    rw [hδ₀_0, one_smul]
    rw [two_smul]
    abel
  have hTrace : ∀ s : SignedMeasure ℕ,
      (signedMeasureBaseNormSpace ℕ).trace (T s) = (signedMeasureBaseNormSpace ℕ).trace s := by
    intro s
    change (s + s {0} • (δ₀ - δ₁)) Set.univ = s Set.univ
    rw [VectorMeasure.add_apply, VectorMeasure.smul_apply, VectorMeasure.sub_apply,
      hδ₀_univ, hδ₁_univ, sub_self, smul_zero, add_zero]
  have hNotCone : ¬ (signedMeasureBaseNormSpace ℕ).cone (T ρ.val) := by
    intro hCone
    have h1 : 0 ≤ (T ρ.val) {1} := by
      simpa only [VectorMeasure.zero_apply] using hCone {1} (measurableSet_singleton 1)
    rw [hTρ, VectorMeasure.sub_apply, VectorMeasure.smul_apply, hδ₀_1, hδ₁_1] at h1
    norm_num at h1
  have hNormρ : (signedMeasureBaseNormSpace ℕ).baseSeminorm ρ.val = 1 := by
    rw [(signedMeasureBaseNormSpace ℕ).baseSeminorm_of_cone ρ.pos, ρ.unit_one]
  have hNormTρ : (signedMeasureBaseNormSpace ℕ).baseSeminorm (T ρ.val) = 3 := by
    rw [hTρ]
    apply le_antisymm
    · have hp : (signedMeasureBaseNormSpace ℕ).cone ((2 : ℝ) • δ₀) :=
        (signedMeasureBaseNormSpace ℕ).cone_smul (by norm_num) (Measure.zero_le_toSignedMeasure _)
      have hq : (signedMeasureBaseNormSpace ℕ).cone δ₁ := Measure.zero_le_toSignedMeasure _
      have hle := (signedMeasureBaseNormSpace ℕ).baseSeminorm_le_of_split hp hq rfl
      change (signedMeasureBaseNormSpace ℕ).baseSeminorm ((2 : ℝ) • δ₀ - δ₁) ≤
        ((2 : ℝ) • δ₀) Set.univ + δ₁ Set.univ at hle
      rw [VectorMeasure.smul_apply, smul_eq_mul, hδ₀_univ, hδ₁_univ] at hle
      linarith
    · refine (signedMeasureBaseNormSpace ℕ).le_baseSeminorm fun p q hp hq hEq => ?_
      have h0 : p {0} - q {0} = 2 := by
        have h := congrArg (fun v : SignedMeasure ℕ => v {0}) hEq.symm
        dsimp only at h
        rw [VectorMeasure.sub_apply, VectorMeasure.sub_apply, VectorMeasure.smul_apply,
          smul_eq_mul, hδ₀_0, hδ₁_0] at h
        linarith
      have h1 : p {1} - q {1} = -1 := by
        have h := congrArg (fun v : SignedMeasure ℕ => v {1}) hEq.symm
        dsimp only at h
        rw [VectorMeasure.sub_apply, VectorMeasure.sub_apply, VectorMeasure.smul_apply,
          smul_eq_mul, hδ₀_1, hδ₁_1] at h
        linarith
      have hDisj : Disjoint ({0} : Set ℕ) {1} := Set.disjoint_singleton.mpr zero_ne_one
      have hm01 : MeasurableSet (({0} : Set ℕ) ∪ {1}) :=
        (measurableSet_singleton 0).union (measurableSet_singleton 1)
      have hMono : ∀ (v : SignedMeasure ℕ), (0 : SignedMeasure ℕ) ≤ v →
          v {0} + v {1} ≤ v Set.univ := fun v hv => by
        have hU : v (({0} : Set ℕ) ∪ {1}) = v {0} + v {1} :=
          VectorMeasure.of_union hDisj (measurableSet_singleton 0) (measurableSet_singleton 1)
        have hDiff : v Set.univ = v (({0} : Set ℕ) ∪ {1}) + v (({0} : Set ℕ) ∪ {1})ᶜ := by
          rw [← Set.union_compl_self (({0} : Set ℕ) ∪ {1}),
            VectorMeasure.of_union disjoint_compl_right hm01 hm01.compl]
        have hc : 0 ≤ v (({0} : Set ℕ) ∪ {1})ᶜ := by
          simpa only [VectorMeasure.zero_apply] using hv _ hm01.compl
        linarith
      have hp0 : 0 ≤ p {0} := by simpa only [VectorMeasure.zero_apply] using hp {0} (measurableSet_singleton 0)
      have hq0 : 0 ≤ q {0} := by simpa only [VectorMeasure.zero_apply] using hq {0} (measurableSet_singleton 0)
      have hp1 : 0 ≤ p {1} := by simpa only [VectorMeasure.zero_apply] using hp {1} (measurableSet_singleton 1)
      have hq1 : 0 ≤ q {1} := by simpa only [VectorMeasure.zero_apply] using hq {1} (measurableSet_singleton 1)
      change (3 : ℝ) ≤ p Set.univ + q Set.univ
      linarith [hMono p hp, hMono q hq]
  exact ⟨T, ρ, hTrace, hNotCone, hNormρ, hNormTρ⟩

/-- **Wall 2 (`singular_measure_kl_top_wall`):**
Mutually singular probability measures `δ₀ ⟂ₘ δ₁` on `ℕ` have `klDiv δ₀ δ₁ = ⊤` and an explicit
sequence of bounded measurable test functions `g_n = n • 1_{0}` whose DV value equals `n → +∞`. -/
theorem singular_measure_kl_top_wall :
    let μ : Measure ℕ := Measure.dirac 0
    let ν : Measure ℕ := Measure.dirac 1
    (μ ⟂ₘ ν) ∧
    ¬ (μ ≪ ν) ∧
    klDiv μ ν = ⊤ ∧
    (∀ n : ℕ, ∃ g : ℕ → ℝ, Measurable g ∧ (∀ k, |g k| ≤ (n : ℝ)) ∧
      (∫ k, g k ∂μ) - Real.log (∫ k, Real.exp (g k) ∂ν) = (n : ℝ)) := by
  intro μ ν
  have hSing : μ ⟂ₘ ν := by
    refine ⟨{1}, measurableSet_singleton 1, ?_, ?_⟩
    · simp [μ]
    · simp [ν]
  have hNotAC : ¬ (μ ≪ ν) := by
    intro hAC
    have hν0 : ν {0} = 0 := by simp [ν]
    have hμ0 : μ {0} = 0 := hAC hν0
    simp [μ] at hμ0
  have hTop : klDiv μ ν = ⊤ := klDiv_of_not_ac hNotAC
  refine ⟨hSing, hNotAC, hTop, fun n => ?_⟩
  let g : ℕ → ℝ := ({0} : Set ℕ).indicator (fun _ => (n : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_singleton 0)
  have hg_bdd : ∀ k, |g k| ≤ (n : ℝ) := fun k => by
    dsimp only [g]
    by_cases hk : k = 0
    · subst hk
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · rw [Set.indicator_of_notMem (by simpa using hk), abs_zero]
      exact Nat.cast_nonneg n
  have hIntμ : ∫ k, g k ∂μ = (n : ℝ) := by
    simp [μ, g]
  have hIntν : ∫ k, Real.exp (g k) ∂ν = 1 := by
    simp [ν, g]
  refine ⟨g, hg_meas, hg_bdd, ?_⟩
  rw [hIntμ, hIntν, Real.log_one, sub_zero]

/-- **Wall 3 (`landauer_reversible_erasure_wall`):**
Explicit 1-bit thermodynamically reversible Landauer erasure (`kB > 0`, `T0 > 0`):
- Work input equals bath heat export: `W = Q_bath = kB * T0 * Real.log 2 > 0`.
- Memory entropy drops by `ΔS_mem = -(kB * Real.log 2) < 0` with zero entropy generation (`γ = 0`, `g = 0`).
- All physical balance premises (`StoreLaws`, `ExchangeLaws`, `ReadsLevels`, `ReadsTransfers`,
  `Balances`) hold, yet the closed exchange takes `1` unit and returns `1` unit, refuting
  `Flow.Dissipative` (Landauer heat export is NOT by itself exergy destruction). -/
theorem landauer_reversible_erasure_wall {kB T0 : ℝ} (hkB : 0 < kB) (hT0 : 0 < T0) :
    let u : ℝ := kB * T0 * Real.log 2
    let flow : Flow Unit Bool :=
      { present := fun t => if t = 0 then [()] else []
        take := fun _ _ c => if c then 1 else 0
        give := fun _ _ c => if c then 0 else 1 }
    let web : Web Unit Bool :=
      { level := fun t c => if t = 0 then (if c then 1 else 0) else (if c then 0 else 1)
        active := fun _ _ => False
        requires := fun _ _ _ => False
        need := fun _ _ _ => 0
        draws := fun _ _ _ => False }
    let E : Nat → Bool → ℝ := fun t c => if c then (if t = 0 then u else 0) else u
    let S : Nat → Bool → ℝ := fun t c => if c then 0 else (if t = 0 then kB * Real.log 2 else 0)
    let e : Nat → Unit → Bool → ℝ := fun _ _ c => if c then u else 0
    let s : Nat → Unit → Bool → ℝ := fun _ _ c => if c then 0 else kB * Real.log 2
    let g : Nat → Bool → ℝ := fun _ _ => 0
    let Q : Nat → Unit → ℝ := fun _ _ => u
    let γ : Nat → Unit → ℝ := fun _ _ => 0
    0 < u ∧
    S 1 false - S 0 false = -(kB * Real.log 2) ∧
    StoreLaws flow E S e s g ∧
    ExchangeLaws flow T0 e s Q γ ∧
    ReadsLevels web u (fun t c => E t c - T0 * S t c) ∧
    ReadsTransfers flow u (fun t f c => e t f c - T0 * s t f c) ∧
    flow.Balances web ∧
    0 < total [true, false] (flow.take 0 ()) ∧
    total [true, false] (flow.give 0 ()) = total [true, false] (flow.take 0 ()) ∧
    ¬ flow.Dissipative := by
  intro u flow web E S e s g Q γ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 0 < u := mul_pos (mul_pos hkB hT0) hlog2
  have hStore : StoreLaws flow E S e s g := by
    refine ⟨fun t c => ?_, fun t c => ?_⟩
    · cases c <;> by_cases ht : t = 0 <;> simp [flow, E, e, rtotal, ht]
    · cases c <;> by_cases ht : t = 0 <;> simp [flow, S, s, g, rtotal, ht]
  have hBoolList : ∀ cs : List Bool, Distinct cs → true ∈ cs → false ∈ cs →
      cs = [true, false] ∨ cs = [false, true] := by
    intro cs hdist ht hf
    match cs with
    | [] => simp at ht
    | [b] =>
      cases b
      · simp at ht
      · simp at hf
    | [b₁, b₂] =>
      cases b₁ <;> cases b₂
      · exact absurd (by simp) hdist.1
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd (by simp) hdist.1
    | b₁ :: b₂ :: b₃ :: rest =>
      cases b₁ <;> cases b₂ <;> cases b₃
      · exact absurd (by simp) hdist.1
      · exact absurd (by simp) hdist.1
      · exact absurd (by simp) hdist.1
      · exact absurd (by simp) hdist.2.1
      · exact absurd (by simp) hdist.2.1
      · exact absurd (by simp) hdist.1
      · exact absurd (by simp) hdist.1
      · exact absurd (by simp) hdist.1
  have hExch : ExchangeLaws flow T0 e s Q γ := by
    intro cs t hdist hclosed f hf
    have ht0 : t = 0 := by
      by_contra hne
      simp [flow, hne] at hf
    subst ht0
    cases f
    have htrue : true ∈ cs := by
      by_contra hnot
      have h0 := (hclosed () hf true hnot).1
      simp [flow] at h0
    have hfalse : false ∈ cs := by
      by_contra hnot
      have h0 := (hclosed () hf false hnot).2
      simp [flow] at h0
    rcases hBoolList cs hdist htrue hfalse with rfl | rfl
    · refine ⟨by simp [rtotal, e, Q], ?_⟩
      rw [show rtotal [true, false] (s 0 ()) + γ 0 () = kB * Real.log 2 by simp [rtotal, s, γ]]
      rw [show Q 0 () = kB * T0 * Real.log 2 from rfl]
      field_simp [hT0.ne']
    · refine ⟨by simp [rtotal, e, Q], ?_⟩
      rw [show rtotal [false, true] (s 0 ()) + γ 0 () = kB * Real.log 2 by simp [rtotal, s, γ]]
      rw [show Q 0 () = kB * T0 * Real.log 2 from rfl]
      field_simp [hT0.ne']
  have hLev : ReadsLevels web u (fun t c => E t c - T0 * S t c) := by
    intro t c
    cases c <;> by_cases ht : t = 0
    · simp [web, E, S, u, ht]; ring
    · simp [web, E, S, u, ht]
    · simp [web, E, S, u, ht]
    · simp [web, E, S, u, ht]
  have hTr : ReadsTransfers flow u (fun t f c => e t f c - T0 * s t f c) := by
    intro t f c _
    cases c
    · simp [flow, e, s, u]; ring
    · simp [flow, e, s, u]
  have hBal : flow.Balances web :=
    (balances_iff_stores_generate_nothing hStore hLev hTr hu hT0).mpr (fun _ _ => rfl)
  have hNotDiss : ¬ flow.Dissipative := by
    intro hDiss
    have hdist : Distinct ([true, false] : List Bool) := ⟨by simp, ⟨by simp, trivial⟩⟩
    have hclosed : flow.ClosedAt ([true, false] : List Bool) 0 := by
      intro f _ c hnot
      cases c <;> simp at hnot
    have hd0 := hDiss [true, false] 0 hdist hclosed () (by simp [flow])
    have htake : total [true, false] (flow.take 0 ()) = 1 := rfl
    have hgive : total [true, false] (flow.give 0 ()) = 1 := rfl
    have hsign : Becoming.sign 1 = 1 := rfl
    rw [hgive, htake, hsign] at hd0
    omega
  refine ⟨hu, ?_, hStore, hExch, hLev, hTr, hBal, ?_, ?_, hNotDiss⟩
  · simp [S]
  · simp [flow, total]
  · simp [flow, total]

/-- **Wall 4 (`dense_halving_no_fixed_quantum_wall`):**
The geometrically halving storage sequence `V(t) = (1 / 2) ^ t` experiences strictly positive loss
`V(t) - V(t + 1) = (1 / 2) ^ (t + 1) > 0` at every step, yet remains strictly positive forever
(`∀ t, 0 < V t`) and admits no uniform positive loss quantum `s > 0`, demonstrating that a fixed
positive destruction floor `s > 0` is essential for finite taking count. -/
theorem dense_halving_no_fixed_quantum_wall :
    let V : Nat → ℝ := fun t => (1 / 2 : ℝ) ^ t
    (∀ t : Nat, 0 < V t) ∧
    (∀ t : Nat, V t - V (t + 1) = (1 / 2 : ℝ) ^ (t + 1)) ∧
    (∀ t : Nat, 0 < V t - V (t + 1)) ∧
    ¬ ∃ s : ℝ, 0 < s ∧ ∀ t : Nat, s ≤ V t - V (t + 1) := by
  intro V
  have hPos : ∀ t : Nat, 0 < V t := fun t => pow_pos (by norm_num) t
  have hDrop : ∀ t : Nat, V t - V (t + 1) = (1 / 2 : ℝ) ^ (t + 1) := fun t => by
    dsimp only [V]
    rw [pow_succ]
    ring
  have hDropPos : ∀ t : Nat, 0 < V t - V (t + 1) := fun t => by
    rw [hDrop t]
    exact pow_pos (by norm_num) (t + 1)
  refine ⟨hPos, hDrop, hDropPos, ?_⟩
  rintro ⟨s, hs_pos, hFloor⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (s⁻¹)
  have hstep := hFloor n
  rw [hDrop n] at hstep
  have h2pow : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have hnat : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  have hlt : s⁻¹ < (2 : ℝ) ^ (n + 1) := by linarith
  have hinv : ((2 : ℝ) ^ (n + 1))⁻¹ < s := by
    have h := inv_strictAnti₀ (inv_pos.mpr hs_pos) hlt
    rwa [inv_inv] at h
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [one_div, inv_pow]
  linarith

end InfiniteDimOperational
