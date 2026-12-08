import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Continuous-Time LaSalle Invariance & Converse Lyapunov Theorem (`RealDynamics.ContinuousLyapunovLaSalle`)

Formalizes continuous-time semiflows `Φ : ℝ → E → E` over Mathlib topological and normed
spaces:

1. **LaSalle Invariance Principle (`lasalle_omega_limit_invariant_const_level`):**
   For any jointly continuous semiflow `Φ` on a Hausdorff space `E`, if the forward orbit
   `{ Φ t x | t ≥ 0 }` is contained in a compact set `K` and `V : E → ℝ` is continuous and
   nonincreasing along the forward orbit, then the `ω`-limit set `lasalle_omegaLimit S x` is
   nonempty, compact, forward-invariant, and `V` is constant on `ω(x)`.
2. **Yoshizawa Converse Lyapunov Theorem (`converseLyap_exponential_stability`):**
   On any `SeminormedAddCommGroup E`, if a semiflow decays exponentially (`‖Φ t x‖ ≤ C * exp (-α t) * ‖x‖`
   for `t ≥ 0`), then for every `0 < β < α`, the Yoshizawa Lyapunov functional
   `V x := ⨆ t : Set.Ici (0 : ℝ), Real.exp (β * t) * ‖Φ t x‖` satisfies the sandwich bound
   `‖x‖ ≤ V x ≤ C * ‖x‖` and strict exponential decrease `V (Φ s x) ≤ Real.exp (-β * s) * V x`
   for all `s ≥ 0`.
3. **Noncompact Escape Wall (`lasalle_noncompact_escape_wall`):**
   For the translation semiflow `Φ t x = x + t` on `ℝ` with `V x = Real.exp (-x)`, `V` is
   strictly decreasing along every orbit, yet the forward orbit has no compact enclosure and
   `lasalle_omegaLimit` is empty.
-/

namespace RealDynamics.ContinuousLyapunovLaSalle

/-! ## Part 1: Continuous Semiflow & LaSalle Invariance Principle -/

/-- Continuous-time semiflow `Φ : ℝ → E → E` on a topological space `E`, jointly continuous
    on `Set.Ici (0 : ℝ) × E`. -/
structure lasalle_Semiflow (E : Type*) [TopologicalSpace E] where
  flow : ℝ → E → E
  flow_zero : ∀ x : E, flow 0 x = x
  flow_add : ∀ (s t : ℝ) (x : E), 0 ≤ s → 0 ≤ t → flow (s + t) x = flow s (flow t x)
  continuous_flow : Continuous (fun p : Set.Ici (0 : ℝ) × E => flow p.1.1 p.2)

/-- For fixed `s ≥ 0`, the spatial time-`s` map `x ↦ S.flow s x` is continuous. -/
theorem lasalle_continuous_flow_space {E : Type*} [TopologicalSpace E]
    (S : lasalle_Semiflow E) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (S.flow s) :=
  S.continuous_flow.comp (continuous_const.prodMk continuous_id :
    Continuous (fun x : E => ((⟨s, hs⟩ : Set.Ici (0 : ℝ)), x)))

/-- Tail forward orbit `{ S.flow t x | max 0 T ≤ t }`. -/
def lasalle_tailOrbit {E : Type*} [TopologicalSpace E]
    (S : lasalle_Semiflow E) (x : E) (T : ℝ) : Set E :=
  { y : E | ∃ t : ℝ, max 0 T ≤ t ∧ S.flow t x = y }

/-- `ω`-limit set `ω(x) := ⋂ T : ℝ, closure (lasalle_tailOrbit S x T)`. -/
def lasalle_omegaLimit {E : Type*} [TopologicalSpace E]
    (S : lasalle_Semiflow E) (x : E) : Set E :=
  ⋂ T : ℝ, closure (lasalle_tailOrbit S x T)

/-- Tail orbits are antitone in `T`. -/
theorem lasalle_tailOrbit_antitone {E : Type*} [TopologicalSpace E]
    (S : lasalle_Semiflow E) (x : E) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    lasalle_tailOrbit S x T₂ ⊆ lasalle_tailOrbit S x T₁ := by
  intro y ⟨t, ht, hflow⟩
  exact ⟨t, le_trans (max_le_max_left 0 hT) ht, hflow⟩

/-- Bundled LaSalle invariance properties of `ω(x)` under compact forward orbit and
    nonincreasing continuous `V`. -/
structure lasalle_InvarianceConclusion {E : Type*} [TopologicalSpace E]
    (S : lasalle_Semiflow E) (V : E → ℝ) (x : E) : Prop where
  omega_nonempty : (lasalle_omegaLimit S x).Nonempty
  omega_compact : IsCompact (lasalle_omegaLimit S x)
  omega_forward_invariant :
    ∀ y ∈ lasalle_omegaLimit S x, ∀ s : ℝ, 0 ≤ s → S.flow s y ∈ lasalle_omegaLimit S x
  lyapunov_const_on_omega :
    ∀ y ∈ lasalle_omegaLimit S x, ∀ z ∈ lasalle_omegaLimit S x, V y = V z

/-- **LaSalle Invariance Principle:**
    If the forward orbit `{ S.flow t x | 0 ≤ t }` lies in a compact set `K` of a Hausdorff space `E`,
    and `V : E → ℝ` is continuous and nonincreasing along the forward orbit of `x`, then `ω(x)` is
    nonempty, compact, forward-invariant, and `V` takes a constant value on `ω(x)`. -/
theorem lasalle_omega_limit_invariant_const_level {E : Type*} [TopologicalSpace E] [T2Space E]
    (S : lasalle_Semiflow E) (V : E → ℝ) (x : E)
    (K : Set E) (hK : IsCompact K) (hOrb : ∀ t : ℝ, 0 ≤ t → S.flow t x ∈ K)
    (hVcont : Continuous V)
    (hVnoninc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → V (S.flow t x) ≤ V (S.flow s x)) :
    lasalle_InvarianceConclusion S V x := by
  have hTailSubK : ∀ T : ℝ, lasalle_tailOrbit S x T ⊆ K := by
    intro T y ⟨t, ht, hflow⟩
    rw [← hflow]
    exact hOrb t (le_trans (le_max_left 0 T) ht)
  have hClosSubK : ∀ T : ℝ, closure (lasalle_tailOrbit S x T) ⊆ K := fun T =>
    closure_minimal (hTailSubK T) hK.isClosed
  have hClosCompact : ∀ T : ℝ, IsCompact (closure (lasalle_tailOrbit S x T)) := fun T =>
    hK.of_isClosed_subset isClosed_closure (hClosSubK T)
  have hOmegaClosed : IsClosed (lasalle_omegaLimit S x) :=
    isClosed_iInter fun _ => isClosed_closure
  have hOmegaSubK : lasalle_omegaLimit S x ⊆ K :=
    (Set.iInter_subset _ 0).trans (hClosSubK 0)
  have hOmegaCompact : IsCompact (lasalle_omegaLimit S x) :=
    hK.of_isClosed_subset hOmegaClosed hOmegaSubK
  have hOmegaNonempty : (lasalle_omegaLimit S x).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun T => closure (lasalle_tailOrbit S x T)) ?_ ?_ hClosCompact (fun _ => isClosed_closure)
    · intro T₁ T₂
      refine ⟨max T₁ T₂, ?_, ?_⟩
      · exact closure_mono (lasalle_tailOrbit_antitone S x (le_max_left T₁ T₂))
      · exact closure_mono (lasalle_tailOrbit_antitone S x (le_max_right T₁ T₂))
    · intro T
      exact ⟨S.flow (max 0 T) x, subset_closure ⟨max 0 T, le_rfl, rfl⟩⟩
  have hFwdInv :
      ∀ y ∈ lasalle_omegaLimit S x, ∀ s : ℝ, 0 ≤ s → S.flow s y ∈ lasalle_omegaLimit S x := by
    intro y hy s hs
    rw [lasalle_omegaLimit, Set.mem_iInter]
    intro T
    have hyT : y ∈ closure (lasalle_tailOrbit S x (max 0 T)) :=
      (Set.mem_iInter.mp hy) (max 0 T)
    have hcont : Continuous (S.flow s) := lasalle_continuous_flow_space S hs
    have himg : S.flow s y ∈ S.flow s '' closure (lasalle_tailOrbit S x (max 0 T)) :=
      ⟨y, hyT, rfl⟩
    have hsub1 : S.flow s '' closure (lasalle_tailOrbit S x (max 0 T)) ⊆
        closure (S.flow s '' lasalle_tailOrbit S x (max 0 T)) :=
      image_closure_subset_closure_image hcont
    have hsub2 : S.flow s '' lasalle_tailOrbit S x (max 0 T) ⊆ lasalle_tailOrbit S x T := by
      rintro z ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      refine ⟨s + t, ?_, S.flow_add s t x hs ht0⟩
      have hmax : max 0 T ≤ max 0 (max 0 T) := le_max_right _ _
      linarith [hmax.trans ht]
    exact (closure_mono hsub2) (hsub1 himg)
  have hBdd : BddBelow (Set.range (fun t : Set.Ici (0 : ℝ) => V (S.flow t.1 x))) := by
    obtain ⟨m, hm⟩ := (hK.image hVcont).bddBelow
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hm ⟨S.flow t.1 x, hOrb t.1 t.2, rfl⟩
  let c : ℝ := ⨅ t : Set.Ici (0 : ℝ), V (S.flow t.1 x)
  have hConstC : ∀ y ∈ lasalle_omegaLimit S x, V y = c := by
    intro y hy
    apply le_antisymm
    · refine le_ciInf fun t₀ => ?_
      have hyT : y ∈ closure (lasalle_tailOrbit S x t₀.1) := (Set.mem_iInter.mp hy) t₀.1
      have hsub : lasalle_tailOrbit S x t₀.1 ⊆ { z : E | V z ≤ V (S.flow t₀.1 x) } := by
        intro z ⟨t, ht, hflow⟩
        rw [← hflow]
        exact hVnoninc t₀.1 t t₀.2 (le_trans (le_max_right 0 t₀.1) ht)
      have hclosed : IsClosed { z : E | V z ≤ V (S.flow t₀.1 x) } :=
        isClosed_le hVcont continuous_const
      exact (closure_minimal hsub hclosed) hyT
    · have hy0 : y ∈ closure (lasalle_tailOrbit S x 0) := (Set.mem_iInter.mp hy) 0
      have hsub : lasalle_tailOrbit S x 0 ⊆ { z : E | c ≤ V z } := by
        intro z ⟨t, ht, hflow⟩
        rw [← hflow]
        have ht0 : 0 ≤ t := le_trans (le_max_left 0 0) ht
        exact ciInf_le hBdd (⟨t, ht0⟩ : Set.Ici (0 : ℝ))
      have hclosed : IsClosed { z : E | c ≤ V z } :=
        isClosed_le continuous_const hVcont
      exact (closure_minimal hsub hclosed) hy0
  exact ⟨hOmegaNonempty, hOmegaCompact, hFwdInv, fun y hy z hz => (hConstC y hy).trans (hConstC z hz).symm⟩

/-! ## Part 2: Yoshizawa Converse Lyapunov Theorem for Exponential Stability -/

/-- Yoshizawa converse Lyapunov function
    `V x := ⨆ t : Set.Ici (0 : ℝ), Real.exp (β * t) * ‖S.flow t x‖`. -/
noncomputable def converseLyap_yoshizawa {E : Type*} [SeminormedAddCommGroup E]
    (S : lasalle_Semiflow E) (β : ℝ) (x : E) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), Real.exp (β * t.1) * ‖S.flow t.1 x‖

/-- Upper-boundedness of the Yoshizawa supremum under exponential decay
    `‖S.flow t x‖ ≤ C * exp (-α t) * ‖x‖` with `β < α`. -/
theorem converseLyap_yoshizawa_bddAbove {E : Type*} [SeminormedAddCommGroup E]
    (S : lasalle_Semiflow E) {C α β : ℝ} (hβα : β < α)
    (hExp : ∀ t : ℝ, 0 ≤ t → ∀ y : E, ‖S.flow t y‖ ≤ C * Real.exp (-α * t) * ‖y‖)
    (x : E) :
    BddAbove (Set.range (fun t : Set.Ici (0 : ℝ) => Real.exp (β * t.1) * ‖S.flow t.1 x‖)) := by
  have hCx_nonneg : 0 ≤ C * ‖x‖ := by
    have h0 := hExp 0 le_rfl x
    rw [S.flow_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (norm_nonneg x) h0
  refine ⟨C * ‖x‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : Real.exp (β * t.1) * ‖S.flow t.1 x‖ ≤
      Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖) :=
    mul_le_mul_of_nonneg_left (hExp t.1 t.2 x) (Real.exp_pos _).le
  have h2 : Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖) =
      (C * ‖x‖) * Real.exp ((β - α) * t.1) := by
    have hexp : Real.exp (β * t.1) * Real.exp (-α * t.1) = Real.exp ((β - α) * t.1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖)
        = (C * ‖x‖) * (Real.exp (β * t.1) * Real.exp (-α * t.1)) := by ring
      _ = (C * ‖x‖) * Real.exp ((β - α) * t.1) := by rw [hexp]
  have hexp_le : Real.exp ((β - α) * t.1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβα.le) t.2
  calc Real.exp (β * t.1) * ‖S.flow t.1 x‖
      ≤ (C * ‖x‖) * Real.exp ((β - α) * t.1) := h1.trans_eq h2
    _ ≤ (C * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hexp_le hCx_nonneg
    _ = C * ‖x‖ := mul_one _

/-- **Converse Lyapunov Theorem (Yoshizawa, Exponential Stability):**
    If `‖S.flow t x‖ ≤ C * exp (-α * t) * ‖x‖` for all `t ≥ 0` and `0 < β < α`, then
    `V x := converseLyap_yoshizawa S β x` satisfies:
    1. `‖x‖ ≤ V x ≤ C * ‖x‖`, and
    2. `V (S.flow s x) ≤ Real.exp (-β * s) * V x` for all `s ≥ 0`. -/
theorem converseLyap_exponential_stability {E : Type*} [SeminormedAddCommGroup E]
    (S : lasalle_Semiflow E) {C α β : ℝ} (hβ0 : 0 < β) (hβα : β < α)
    (hExp : ∀ t : ℝ, 0 ≤ t → ∀ y : E, ‖S.flow t y‖ ≤ C * Real.exp (-α * t) * ‖y‖)
    (x : E) :
    ‖x‖ ≤ converseLyap_yoshizawa S β x ∧
      converseLyap_yoshizawa S β x ≤ C * ‖x‖ ∧
      (∀ s : ℝ, 0 ≤ s →
        converseLyap_yoshizawa S β (S.flow s x) ≤
          Real.exp (-β * s) * converseLyap_yoshizawa S β x ∧
        converseLyap_yoshizawa S β (S.flow s x) ≤ converseLyap_yoshizawa S β x) := by
  let V := converseLyap_yoshizawa S β
  have hBdd : ∀ y : E,
      BddAbove (Set.range (fun t : Set.Ici (0 : ℝ) => Real.exp (β * t.1) * ‖S.flow t.1 y‖)) :=
    converseLyap_yoshizawa_bddAbove S hβα hExp
  have hCx_nonneg : 0 ≤ C * ‖x‖ := by
    have h0 := hExp 0 le_rfl x
    rw [S.flow_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (norm_nonneg x) h0
  have hLower : ‖x‖ ≤ V x := by
    have h0 : Real.exp (β * (⟨0, Set.self_mem_Ici⟩ : Set.Ici (0 : ℝ)).1) *
        ‖S.flow (⟨0, Set.self_mem_Ici⟩ : Set.Ici (0 : ℝ)).1 x‖ ≤ V x :=
      le_ciSup (hBdd x) ⟨0, Set.self_mem_Ici⟩
    simpa [S.flow_zero] using h0
  have hUpper : V x ≤ C * ‖x‖ := by
    refine ciSup_le fun t => ?_
    have h1 : Real.exp (β * t.1) * ‖S.flow t.1 x‖ ≤
        Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hExp t.1 t.2 x) (Real.exp_pos _).le
    have h2 : Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖) =
        (C * ‖x‖) * Real.exp ((β - α) * t.1) := by
      have hexp : Real.exp (β * t.1) * Real.exp (-α * t.1) = Real.exp ((β - α) * t.1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (β * t.1) * (C * Real.exp (-α * t.1) * ‖x‖)
          = (C * ‖x‖) * (Real.exp (β * t.1) * Real.exp (-α * t.1)) := by ring
        _ = (C * ‖x‖) * Real.exp ((β - α) * t.1) := by rw [hexp]
    have hexp_le : Real.exp ((β - α) * t.1) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβα.le) t.2
    calc Real.exp (β * t.1) * ‖S.flow t.1 x‖
        ≤ (C * ‖x‖) * Real.exp ((β - α) * t.1) := h1.trans_eq h2
      _ ≤ (C * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hexp_le hCx_nonneg
      _ = C * ‖x‖ := mul_one _
  have hDecay : ∀ s : ℝ, 0 ≤ s →
      V (S.flow s x) ≤ Real.exp (-β * s) * V x ∧ V (S.flow s x) ≤ V x := by
    intro s hs
    have hdec : V (S.flow s x) ≤ Real.exp (-β * s) * V x := by
      refine ciSup_le fun t => ?_
      have hadd : S.flow t.1 (S.flow s x) = S.flow (t.1 + s) x :=
        (S.flow_add t.1 s x t.2 hs).symm
      have hexp : Real.exp (β * t.1) = Real.exp (-β * s) * Real.exp (β * (t.1 + s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hts : Real.exp (β * (t.1 + s)) * ‖S.flow (t.1 + s) x‖ ≤ V x :=
        le_ciSup (hBdd x) ⟨t.1 + s, add_nonneg t.2 hs⟩
      calc Real.exp (β * t.1) * ‖S.flow t.1 (S.flow s x)‖
          = Real.exp (-β * s) * (Real.exp (β * (t.1 + s)) * ‖S.flow (t.1 + s) x‖) := by
            rw [hadd, hexp, mul_assoc]
        _ ≤ Real.exp (-β * s) * V x := mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    have hle1 : Real.exp (-β * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hβ0, hs]
    have hV0 : 0 ≤ V x := (norm_nonneg x).trans hLower
    exact ⟨hdec, hdec.trans (by nlinarith)⟩
  exact ⟨hLower, hUpper, hDecay⟩

/-! ## Part 3: Noncompact Escape Wall -/

/-- Translation semiflow `Φ t x = x + t` on `ℝ`. -/
def lasalle_translationSemiflow : lasalle_Semiflow ℝ where
  flow t x := x + t
  flow_zero x := add_zero x
  flow_add s t x _ _ := by ring
  continuous_flow := continuous_snd.add (continuous_subtype_val.comp continuous_fst)

/-- **Noncompactness Wall for LaSalle Invariance:**
    For `Φ t x = x + t` on `ℝ` and continuous `V x = Real.exp (-x)`:
    1. `V` is strictly decreasing along every orbit (`s < t → V (Φ t x) < V (Φ s x)`),
    2. the forward orbit has no compact enclosure `K`, and
    3. the `ω`-limit set `lasalle_omegaLimit lasalle_translationSemiflow x` is empty. -/
theorem lasalle_noncompact_escape_wall (x : ℝ) :
    (∀ s t : ℝ, s < t →
      Real.exp (-(lasalle_translationSemiflow.flow t x)) <
        Real.exp (-(lasalle_translationSemiflow.flow s x))) ∧
    (¬ ∃ K : Set ℝ, IsCompact K ∧ ∀ t : ℝ, 0 ≤ t → lasalle_translationSemiflow.flow t x ∈ K) ∧
    lasalle_omegaLimit lasalle_translationSemiflow x = ∅ := by
  refine ⟨fun s t hst => ?_, ?_, ?_⟩
  · dsimp [lasalle_translationSemiflow]
    exact Real.exp_lt_exp.mpr (by linarith)
  · rintro ⟨K, hK, hOrb⟩
    obtain ⟨M, hM⟩ := hK.bddAbove
    have hmem : lasalle_translationSemiflow.flow (max 0 (M - x + 1)) x ∈ K :=
      hOrb _ (le_max_left _ _)
    have hle : lasalle_translationSemiflow.flow (max 0 (M - x + 1)) x ≤ M := hM hmem
    dsimp [lasalle_translationSemiflow] at hle
    have : M - x + 1 ≤ max 0 (M - x + 1) := le_max_right _ _
    linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    let T : ℝ := y + 1 - x
    have hyT : y ∈ closure (lasalle_tailOrbit lasalle_translationSemiflow x T) :=
      (Set.mem_iInter.mp hy) T
    have hsub : lasalle_tailOrbit lasalle_translationSemiflow x T ⊆ Set.Ici (y + 1) := by
      intro z ⟨t, ht, hflow⟩
      dsimp [lasalle_translationSemiflow] at hflow
      have hTle : T ≤ t := le_trans (le_max_right 0 T) ht
      change y + 1 ≤ z
      dsimp [T] at hTle
      linarith
    have hyIci : y ∈ Set.Ici (y + 1) := (closure_minimal hsub isClosed_Ici) hyT
    change y + 1 ≤ y at hyIci
    linarith

end RealDynamics.ContinuousLyapunovLaSalle
