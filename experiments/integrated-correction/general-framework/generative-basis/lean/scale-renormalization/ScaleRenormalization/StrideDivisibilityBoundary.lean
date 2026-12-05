import Becoming.Kernel.Modal
import Becoming.MultiScaleViability
import ScaleRenormalization.RenormalizationCore

/-!
# ScaleRenormalization — L1 Stride Divisibility & Non-Monotonicity Boundary (`ScaleRenormalization.StrideDivisibilityBoundary`)

Pure `0`-axiom (`[]`), `Init`-only L1 module resolving the open stride-monotonicity boundary
from `Becoming.MultiScaleViability` / `Becoming.StrideTube`:
1. **Multiplicative / Divisibility Closure (`rg_divisibility_preserves_exactLifting`,
   `rg_divisibility_preserves_gfp_viability`, `rg_divisibility_preserves_open_future`,
   `lax_divisibility_preserves_kernel`):**
   Both `ExactLifting` renormalization morphisms (across `RGMorphism`) and `Becoming.LaxSim`
   viability certificates are strictly closed under multiplicative coarsening `k ↦ m * k` (`m > 0`),
   i.e., along the **divisibility partial order `(ℕ₊, ∣)`**.
2. **Linear-Order Non-Monotonicity Witness (`ParityStrideWitness`):**
   Constructs a concrete 2-cycle hidden-phase system on `Bool × Bool` with projection
   `parityProj (p, v) := v` and guard `v = true` that:
   - satisfies `ExactLifting` and exact macro `Gfp` pullback at **every even stride `2 * m` (`m > 0`)**,
     in particular at `k = 2` (`parity_even_stride_exactLifting`), while
   - suffers `FiberSplit` and admits **no macro `Gfp` certificate at any odd stride `2 * m + 1`**,
     in particular at `k = 3` (`parity_odd_stride_no_macro_cert`).
3. **Complete Boundary (`stride_monotonicity_complete_boundary`):**
   Closing at stride `2` implies closing at every multiple `2 * m` (`m > 0`), while `k = 2 ⊬ k = 3`:
   the natural partial order of time-scale self-similarity is divisibility, never linear order `≤`.
-/

namespace ScaleRenormalization.StrideDivisibilityBoundary

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Generative
open ScaleRenormalization.RenormalizationCore

universe u v w z

/-! ## 1. Exact `stepPow` Multiplicative Equivalence & Blocking Morphisms -/

/-- Exact splitting of an `(a + b)`-step path into an `a`-step prefix and a `b`-step suffix. -/
theorem stepPow_split_add {S : Type u} (step : S → S → Prop) :
    ∀ (a b : Nat) {x z : S},
      stepPow step (a + b) x z → ∃ y, stepPow step a x y ∧ stepPow step b y z
  | 0, _, x, _, h => ⟨x, rfl, by rw [Nat.zero_add] at h; exact h⟩
  | a + 1, b, x, z, h => by
    rw [Nat.succ_add] at h
    obtain ⟨mid, hxmid, hmidz⟩ := h
    obtain ⟨y, hy1, hy2⟩ := stepPow_split_add step a b hmidz
    exact ⟨y, ⟨mid, hxmid, hy1⟩, hy2⟩

/-- Splitting `(m * k)` steps into `m` macro blocks of length `k`. -/
theorem stepPow_split_mul {S : Type u} (step : S → S → Prop) (k : Nat) :
    ∀ (m : Nat) {x z : S},
      stepPow step (m * k) x z → stepPow (stepPow step k) m x z
  | 0, _, _, h => by
    rw [Nat.zero_mul] at h
    exact h
  | m + 1, x, z, h => by
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨mid, hxmid, hmidz⟩ := stepPow_split_add step k (m * k) h
    exact ⟨mid, hxmid, stepPow_split_mul step k m hmidz⟩

/-- `m` macro steps of `k`-blocked `step` coincide identically with `(m * k)` micro steps. -/
theorem stepPow_mul_iff {S : Type u} (step : S → S → Prop) (k m : Nat) (x z : S) :
    stepPow (stepPow step k) m x z ↔ stepPow step (m * k) x z :=
  ⟨fun h => stepPow_mul step k m h, fun h => stepPow_split_mul step k m h⟩

/-- `m`-fold macro unfolding `U^m` obtained by blocking `m` steps of `U`. -/
def blockUnfolding {S : Type u} (U : Unfolding S) (m : Nat) : Unfolding S where
  step := stepPow U.step m

/-- Lift an `RGMorphism U₁ U₂` to its `m`-fold multiplicative coarsening (`stride := m * R.stride`)
onto the `m`-blocked macro unfolding `blockUnfolding U₂ m`. -/
def rgBlock {S₁ : Type u} {S₂ : Type v} {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
    (R : RGMorphism U₁ U₂) (m : Nat) (hm : 0 < m) :
    RGMorphism U₁ (blockUnfolding U₂ m) where
  stride := m * R.stride
  stride_pos := mul_pos_of_pos hm R.stride_pos
  proj := R.proj
  forward_sound := by
    intro s t hPow
    have hBlocks : stepPow (stepPow U₁.step R.stride) m s t :=
      stepPow_split_mul U₁.step R.stride m hPow
    have hLift : ∀ (n : Nat) {x z : S₁},
        stepPow (stepPow U₁.step R.stride) n x z →
        stepPow U₂.step n (R.proj x) (R.proj z) := by
      intro n
      induction n with
      | zero =>
        intro x z hx
        exact congrArg R.proj hx
      | succ n ih =>
        intro x z ⟨mid, h1, h2⟩
        exact ⟨R.proj mid, R.forward_sound x mid h1, ih h2⟩
    exact hLift m hBlocks

/-- **Divisibility Closure of `ExactLifting` (`rg_divisibility_preserves_exactLifting`):**
If `R` satisfies `ExactLifting` at stride `k`, then its multiplicative coarsening `rgBlock R m hm`
satisfies `ExactLifting` at stride `m * k` for every `m > 0`. -/
theorem rg_divisibility_preserves_exactLifting {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
    (R : RGMorphism U₁ U₂) (hExact : ExactLifting R) (m : Nat) (hm : 0 < m) :
    ExactLifting (rgBlock R m hm) := by
  intro s q' hStep
  have hLiftBack : ∀ (n : Nat) (x : S₁) (q : S₂),
      stepPow U₂.step n (R.proj x) q →
      ∃ t, stepPow U₁.step (n * R.stride) x t ∧ R.proj t = q := by
    intro n
    induction n with
    | zero =>
      intro x q hq
      have h0 : stepPow U₁.step (0 * R.stride) x x := by
        rw [Nat.zero_mul]
        exact rfl
      exact ⟨x, h0, hq⟩
    | succ n ih =>
      intro x q ⟨qMid, hq1, hq2⟩
      obtain ⟨mid, hPowMid, hProjMid⟩ := hExact x qMid hq1
      have hq2' : stepPow U₂.step n (R.proj mid) q := hProjMid ▸ hq2
      obtain ⟨t, hPowTail, hProjTail⟩ := ih mid q hq2'
      refine ⟨t, ?_, hProjTail⟩
      rw [Nat.succ_mul, Nat.add_comm]
      exact stepPow_add U₁.step R.stride (n * R.stride) hPowMid hPowTail
  exact hLiftBack m s q' hStep

/-- Multiplicative coarsening preserves eternal `Gfp` viability across `k ↦ m * k`. -/
theorem rg_divisibility_preserves_gfp_viability {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
    (R : RGMorphism U₁ U₂) (hExact : ExactLifting R) (m : Nat) (hm : 0 < m)
    {g₁ : S₁ → Prop} {g₂ : S₂ → Prop} (hGuard : ∀ s, g₁ s ↔ g₂ (R.proj s)) (s : S₁) :
    Gfp (guardBoxOp (stepPow U₁.step (m * R.stride)) g₁) s ↔
    Gfp (guardBoxOp (blockUnfolding U₂ m).step g₂) (R.proj s) :=
  rg_exact_preserves_gfp_viability (rgBlock R m hm)
    (rg_divisibility_preserves_exactLifting R hExact m hm) hGuard s

/-- Multiplicative coarsening preserves `OpenFuture` (`AG EF`) across `k ↦ m * k`. -/
theorem rg_divisibility_preserves_open_future {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
    (R : RGMorphism U₁ U₂) (hExact : ExactLifting R) (m : Nat) (hm : 0 < m)
    {live₁ : S₁ → Prop} {live₂ : S₂ → Prop} (hLive : ∀ s, live₁ s ↔ live₂ (R.proj s)) (s : S₁) :
    OpenFuture (stepPow U₁.step (m * R.stride)) live₁ s ↔
    OpenFuture (blockUnfolding U₂ m).step live₂ (R.proj s) :=
  rg_exact_preserves_open_future (rgBlock R m hm)
    (rg_divisibility_preserves_exactLifting R hExact m hm) hLive s

/-! ## 2. Divisibility Closure for `Becoming.LaxSim` Multi-Scale Viability -/

/-- Strictness of the `m`-coarsened schedule `k ↦ σ (m * k)` for `0 < m`. -/
theorem strict_coarsen_schedule {σ : Nat → Nat} (hσ : Strict σ) (m : Nat) (hm : 0 < m) :
    Strict (fun k => σ (m * k)) := by
  intro k
  apply hσ.lt
  rw [Nat.mul_succ]
  exact Nat.lt_add_of_pos_right hm

/-- Coarsened block set over `m`-fold macro blocks `σ (m * k) .. σ (m * (k + 1))`. -/
def coarsenBlockSet {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (K : Q → Prop) (Δ m : Nat) : S → Prop :=
  fun s =>
    ∃ (k : Nat) (q : Q) (s₀ : S) (w : List A),
      sim.Epoch (σ (m * k)) s₀ ∧
      sim.EpochQ (m * k) q ∧
      K q ∧
      M.d (π s₀) q ≤ Δ ∧
      w.length < σ (m * (k + 1)) - σ (m * k) ∧
      Trace P s₀ w s

private theorem nat_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

private theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact nat_sub_pos_of_lt (Nat.lt_of_succ_lt_succ h)

private theorem nat_lt_sub_of_add_lt : ∀ {a b c : Nat}, a + b < c → a < c - b
  | _, 0, _, h => h
  | a, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ]
    exact nat_lt_sub_of_add_lt (Nat.lt_of_succ_lt_succ h)
  | _, _ + 1, 0, h => absurd h (Nat.not_lt_zero _)

private theorem subblock_excursion_viable {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u) :
    ∀ (m k₀ : Nat) {s₀ u : S} {q₀ : Q} {w : List A},
      sim.Epoch (σ k₀) s₀ → sim.EpochQ k₀ q₀ → K q₀ → M.d (π s₀) q₀ ≤ Δ →
      w.length < σ (k₀ + m) - σ k₀ → Trace P s₀ w u → guardS u
  | 0, k₀, _, _, _, w, _, _, _, _, hlt, _ => by
    rw [Nat.add_zero, Nat.sub_self] at hlt
    exact absurd hlt (Nat.not_lt_zero _)
  | m + 1, k₀, s₀, u, q₀, w, epS, epQ, hK, hd, hlt, tr => by
    have hk0Le : σ k₀ ≤ σ (k₀ + 1) := Nat.le_of_lt (sim.strict k₀)
    have hSubLe : σ (k₀ + 1) ≤ σ (k₀ + (m + 1)) :=
      strict_mono_le sim.strict (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) k₀)
    cases Nat.lt_or_ge w.length (σ (k₀ + 1) - σ k₀) with
    | inl hIn =>
      exact margin q₀ u (cert.within q₀ hK)
        (sim.excursion k₀ s₀ q₀ Δ w u epS epQ hd hIn tr)
    | inr hGe =>
      obtain ⟨wPre, wPost, mid, hPreLen, hSumLen, trPre, trPost⟩ :=
        trace_split (σ (k₀ + 1) - σ k₀) hGe tr
      obtain ⟨b, qMid, hStepR, epQMid, hdMid⟩ :=
        sim.sim_block k₀ s₀ q₀ Δ wPre mid epS epQ hd hPreLen trPre
      have hMidEp : sim.Epoch (σ (k₀ + 1)) mid := by
        have hEq : σ k₀ + wPre.length = σ (k₀ + 1) := by
          rw [hPreLen]
          exact add_sub_of_le hk0Le
        exact Eq.subst (motive := fun n => sim.Epoch n mid) hEq (sim.epoch_trace epS trPre)
      have hPostLt : wPost.length < σ ((k₀ + 1) + m) - σ (k₀ + 1) := by
        have hAddLt : σ k₀ + w.length < σ (k₀ + (m + 1)) :=
          Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlt (σ k₀))
            (add_sub_of_le (Nat.le_trans hk0Le hSubLe))
        have hLenEq : (σ (k₀ + 1) - σ k₀) + wPost.length = w.length := by
          rw [← hPreLen]
          exact hSumLen
        rw [← hLenEq, ← Nat.add_assoc, add_sub_of_le hk0Le] at hAddLt
        have hCancel : σ (k₀ + 1) + wPost.length < σ ((k₀ + 1) + m) := by
          rw [Nat.add_assoc, Nat.add_comm 1 m]
          exact hAddLt
        exact nat_lt_sub_of_add_lt ((Nat.add_comm (σ (k₀ + 1)) wPost.length) ▸ hCancel)
      exact subblock_excursion_viable sim cert Δ absorb margin m (k₀ + 1)
        hMidEp epQMid (cert.closed q₀ b qMid hStepR hK) (Nat.le_trans hdMid absorb) hPostLt trPost

private theorem lt_or_eq_of_le_nat' : ∀ {a b : Nat}, a ≤ b → a < b ∨ a = b
  | _, _, .refl => .inr rfl
  | _, _, .step le => .inl (Nat.lt_succ_of_le le)

private theorem trace_append_one {S : Type u} {A : Type v} {P : Process S A}
    {t : S} {a : A} :
    ∀ {s₀ s : S} {w : List A},
      Trace P s₀ w s → P.step s a t → Trace P s₀ (w ++ [a]) t
  | _, _, _, .nil _, hStep => .cons hStep (.nil _)
  | _, _, _, .cons h1 tr, hStep => .cons h1 (trace_append_one tr hStep)

private theorem trace_nil_eq' {S : Type u} {A : Type v} {P : Process S A}
    {x y : S} : Trace P x ([] : List A) y → x = y
  | .nil _ => rfl

private theorem trace_length_append_single {S : Type u} {A : Type v} {P : Process S A}
    {s₀ s t : S} {w : List A} {a : A}
    (tr : Trace P s₀ w s) (step : P.step s a t) :
    Trace P s₀ (w ++ [a]) t ∧ (w ++ [a]).length = w.length + 1 :=
  ⟨trace_append_one tr step, ListTests.length_append w [a]⟩

/-- The `m`-coarsened block set is a fine `Viability.Certificate` for `guardS` whenever `0 < m`. -/
theorem lax_coarsen_blockSet_certificate {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u)
    (m : Nat) (hm : 0 < m) :
    Viability.Certificate P guardS (coarsenBlockSet sim K Δ m) where
  within s hs := by
    obtain ⟨k, q, s₀, w, epS, epQ, hK, hd, hlt, tr⟩ := hs
    have hlt' : w.length < σ (m * k + m) - σ (m * k) := by
      rw [← Nat.mul_succ]
      exact hlt
    exact subblock_excursion_viable sim cert Δ absorb margin m (m * k) epS epQ hK hd hlt' tr
  closed s a t hStep hs := by
    obtain ⟨k, q, s₀, w, epS, epQ, hK, hd, hlt, tr⟩ := hs
    obtain ⟨tr', hLen⟩ := trace_length_append_single tr hStep
    cases lt_or_eq_of_le_nat' (hlt : w.length + 1 ≤ σ (m * (k + 1)) - σ (m * k)) with
    | inl hInside =>
      exact ⟨k, q, s₀, w ++ [a], epS, epQ, hK, hd,
        Nat.lt_of_le_of_lt (Nat.le_of_eq hLen) hInside, tr'⟩
    | inr hEnds =>
      have hFull : (w ++ [a]).length = σ (m * k + m) - σ (m * k) := by
        rw [hLen, ← Nat.succ_eq_add_one, hEnds, Nat.mul_succ]
      have hGe : σ (m * k + m) - σ (m * k) ≤ (w ++ [a]).length := Nat.le_of_eq hFull.symm
      have hStrictM : Strict (fun j => σ (m * j)) := strict_coarsen_schedule sim.strict m hm
      have hAdvance := sim.advance_blocks m (m * k) epS epQ hd hGe tr'
      obtain ⟨u, wRem, wR, qM, hRemLen, _, trR, trRem, epU, epQM, hdM⟩ := hAdvance
      have hRemZero : wRem.length = 0 := by
        have hEqSum : wRem.length + (σ (m * k + m) - σ (m * k)) =
            0 + (σ (m * k + m) - σ (m * k)) :=
          hRemLen.trans (hFull.trans (Nat.zero_add _).symm)
        exact nat_add_right_cancel hEqSum
      have hwRemNil : wRem = [] := List.eq_nil_of_length_eq_zero hRemZero
      have trRemNil : Trace P u ([] : List A) t := hwRemNil ▸ trRem
      have huEq : u = t := trace_nil_eq' trRemNil
      have epT : sim.Epoch (σ (m * (k + 1))) t := by
        rw [Nat.mul_succ, ← huEq]
        exact epU
      have epQT : sim.EpochQ (m * (k + 1)) qM := by
        rw [Nat.mul_succ]
        exact epQM
      have hK' : K qM := cert.closed.reach ⟨wR, trR⟩ hK
      have hd' : M.d (π t) qM ≤ Δ := by
        rw [← huEq]
        exact Nat.le_trans hdM (LaxSim.slack_le_of_absorb sim.α_mono absorb m Δ (Nat.le_refl Δ))
      have hNextPos : 0 < σ (m * (k + 1 + 1)) - σ (m * (k + 1)) :=
        nat_sub_pos_of_lt (hStrictM (k + 1))
      exact ⟨k + 1, qM, t, [], epT, epQT, hK', hd', hNextPos, .nil t⟩

/-- **Divisibility Closure of `Becoming.LaxSim` (`lax_divisibility_preserves_kernel`):**
Given the hypotheses of `lax_kernel_of_certificate` at schedule `σ`, coarsening to any positive
multiple `m * ·` (`m > 0`) preserves `Viability.Kernel P guardS s₀` via `coarsenBlockSet`. -/
theorem lax_divisibility_preserves_kernel {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (init : K (π s₀))
    (m : Nat) (hm : 0 < m) :
    Viability.Kernel P guardS s₀ :=
  have hCert := lax_coarsen_blockSet_certificate sim cert Δ absorb margin m hm
  have hStrictM := strict_coarsen_schedule sim.strict m hm
  have ep0' : sim.Epoch (σ (m * 0)) s₀ := by
    rw [Nat.mul_zero]
    exact epoch₀
  have epQ0' : sim.EpochQ (m * 0) (π s₀) := by
    rw [Nat.mul_zero]
    exact sim.epoch_proj 0 s₀ epoch₀
  have hd0 : M.d (π s₀) (π s₀) ≤ Δ :=
    Nat.le_trans (Nat.le_of_eq (M.refl (π s₀))) (Nat.zero_le Δ)
  have hLen0 : ([] : List A).length < σ (m * (0 + 1)) - σ (m * 0) :=
    nat_sub_pos_of_lt (hStrictM 0)
  hCert.kernel ⟨0, π s₀, s₀, [], ep0', epQ0', init, hd0, hLen0, .nil s₀⟩

/-! ## 3. Linear-Order Non-Monotonicity Witness (`ParityStrideWitness`) -/

namespace ParityStrideWitness

/-- Two-cycle transition with a safe fixed state `(true, true)` and an oscillating fiber
`(false, true) ↔ (true, false)`. -/
def parityNext (s : Bool × Bool) : Bool × Bool :=
  Bool.casesOn s.1
    (Bool.casesOn s.2 (false, false) (true, false))
    (Bool.casesOn s.2 (false, true) (true, true))

/-- Projection forgetting the hidden phase bit `s.1`. -/
def parityProj (s : Bool × Bool) : Bool := s.2

/-- Safety guard reading only the visible coordinate `s.2 = true`. -/
def parityGuard (s : Bool × Bool) : Prop := s.2 = true

/-- Macro identity unfolding on `Bool`. -/
def idBoolUnfolding : Unfolding Bool where
  step a b := b = a

/-- Micro unfolding generated by `parityNext`. -/
def parityUnfolding : Unfolding (Bool × Bool) where
  step x y := y = parityNext x

/-- `n`-fold deterministic iteration of `parityNext`. -/
def iterParityNext : Nat → Bool × Bool → Bool × Bool
  | 0, s => s
  | n + 1, s => iterParityNext n (parityNext s)

theorem parityNext_two (s : Bool × Bool) : parityNext (parityNext s) = s := by
  rcases s with ⟨p, v⟩
  cases p <;> cases v <;> rfl

theorem iterParityNext_even : ∀ (m : Nat) (s : Bool × Bool), iterParityNext (2 * m) s = s
  | 0, _ => rfl
  | m + 1, s => by
    change iterParityNext (2 * m) (parityNext (parityNext s)) = s
    rw [parityNext_two s]
    exact iterParityNext_even m s

theorem iterParityNext_odd (m : Nat) (s : Bool × Bool) :
    iterParityNext (2 * m + 1) s = parityNext s := by
  change iterParityNext (2 * m) (parityNext s) = parityNext s
  exact iterParityNext_even m (parityNext s)

theorem stepPow_parity_iff :
    ∀ (n : Nat) (x y : Bool × Bool),
      stepPow parityUnfolding.step n x y ↔ y = iterParityNext n x
  | 0, _, _ => ⟨fun h => h.symm, fun h => h.symm⟩
  | n + 1, x, y =>
    ⟨fun ⟨mid, h1, h2⟩ => (stepPow_parity_iff n mid y).mp h2 |>.trans (congrArg (iterParityNext n) h1),
     fun hy => ⟨parityNext x, rfl, (stepPow_parity_iff n (parityNext x) y).mpr hy⟩⟩

/-- Even-stride renormalization morphism (`stride = 2 * m`, `m > 0`) from `parityUnfolding`
to `idBoolUnfolding`. -/
def parityEvenRG (m : Nat) (hm : 0 < m) : RGMorphism parityUnfolding idBoolUnfolding where
  stride := 2 * m
  stride_pos := mul_pos_of_pos (Nat.zero_lt_succ 1) hm
  proj := parityProj
  forward_sound s t hPow := by
    have hEq : t = s := ((stepPow_parity_iff (2 * m) s t).mp hPow).trans (iterParityNext_even m s)
    exact congrArg parityProj hEq

/-- **Every even stride `2 * m` (`m > 0`) closes with `ExactLifting` and exact macro `Gfp`.** -/
theorem parity_even_stride_exactLifting (m : Nat) (hm : 0 < m) :
    ExactLifting (parityEvenRG m hm) ∧
    (∃ C : Bool → Prop, ∀ s, C (parityProj s) ↔
      Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m)) parityGuard) s) := by
  have hExact : ExactLifting (parityEvenRG m hm) := by
    intro s q' hStep
    have hq' : q' = parityProj s := hStep
    refine ⟨s, (stepPow_parity_iff (2 * m) s s).mpr (iterParityNext_even m s).symm, hq'.symm⟩
  refine ⟨hExact, ?_⟩
  refine ⟨fun b => b = true, ?_⟩
  intro s
  have hMacro :
      Gfp (guardBoxOp idBoolUnfolding.step (fun b => b = true)) (parityProj s) ↔
      parityProj s = true := by
    constructor
    · rintro ⟨K, hPost, hs⟩
      exact (hPost (parityProj s) hs).1
    · intro hTrue
      refine ⟨fun b => b = true, fun b hb => ⟨hb, fun b' hb' => hb'.trans hb⟩, hTrue⟩
  have hGuardCompat : ∀ x, parityGuard x ↔ (parityProj x = true) := fun _ => Iff.rfl
  exact hMacro.symm.trans (rg_exact_preserves_gfp_viability (parityEvenRG m hm) hExact hGuardCompat s).symm

/-- **Every odd stride `2 * m + 1` breaks cross-scale self-similarity:** `(true, true)` is
eternally viable while `(false, true)` violates `parityGuard` after one macro step, splitting the
fiber `parityProj = true` and refuting every macro certificate. -/
theorem parity_odd_stride_no_macro_cert (m : Nat) :
    Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) (true, true) ∧
    ¬ Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) (false, true) ∧
    FiberSplit parityProj
      (Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard)) ∧
    ¬ ∃ C : Bool → Prop, ∀ s, C (parityProj s) ↔
      Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) s := by
  have hSafe :
      Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) (true, true) := by
    refine ⟨fun x => x = (true, true), ?_, rfl⟩
    intro x hx
    subst hx
    refine ⟨rfl, fun y hy => ?_⟩
    exact ((stepPow_parity_iff (2 * m + 1) (true, true) y).mp hy).trans
      (iterParityNext_odd m (true, true))
  have hFail :
      ¬ Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) (false, true) := by
    intro ⟨K, hPost, hs⟩
    have hStep : stepPow parityUnfolding.step (2 * m + 1) (false, true) (true, false) :=
      (stepPow_parity_iff (2 * m + 1) (false, true) (true, false)).mpr
        (iterParityNext_odd m (false, true)).symm
    have hKtf : K (true, false) := (hPost (false, true) hs).2 (true, false) hStep
    exact Bool.noConfusion (hPost (true, false) hKtf).1
  have hSplit :
      FiberSplit parityProj
        (Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard)) :=
    ⟨(true, true), (false, true), rfl, hSafe, hFail⟩
  have hNoCert :
      ¬ ∃ C : Bool → Prop, ∀ s, C (parityProj s) ↔
        Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) s := by
    rintro ⟨C, hC⟩
    have hTrue : C (parityProj (true, true)) := (hC (true, true)).mpr hSafe
    have hFalse : Gfp (guardBoxOp (stepPow parityUnfolding.step (2 * m + 1)) parityGuard) (false, true) :=
      (hC (false, true)).mp hTrue
    exact hFail hFalse
  exact ⟨hSafe, hFail, hSplit, hNoCert⟩

end ParityStrideWitness

/-! ## 4. Complete Stride Monotonicity Boundary -/

/-- **Complete Stride Boundary (`stride_monotonicity_complete_boundary`):**
1. Divisibility partial order `(ℕ₊, ∣)` preserves both `ExactLifting` (`RGMorphism`) and
   `Becoming.LaxSim` kernels across every multiplicative coarsening `k ↦ m * k` (`m > 0`).
2. Linear order `≤` does NOT preserve self-similarity: `ParityStrideWitness` closes at stride `2`
   (and every even multiple `2 * m`), yet admits no macro certificate at stride `3` (nor any odd
   stride `2 * m + 1`). -/
theorem stride_monotonicity_complete_boundary :
    (∀ {S₁ S₂ : Type} {U₁ : Unfolding S₁} {U₂ : Unfolding S₂}
      (R : RGMorphism U₁ U₂), ExactLifting R → ∀ (m : Nat) (hm : 0 < m),
      ExactLifting (rgBlock R m hm)) ∧
    ExactLifting (ParityStrideWitness.parityEvenRG 1 (Nat.zero_lt_succ 0)) ∧
    (∀ m : Nat, 0 < m →
      ∃ C : Bool → Prop, ∀ s, C (ParityStrideWitness.parityProj s) ↔
        Gfp (guardBoxOp (stepPow ParityStrideWitness.parityUnfolding.step (2 * m))
          ParityStrideWitness.parityGuard) s) ∧
    (¬ ∃ C : Bool → Prop, ∀ s, C (ParityStrideWitness.parityProj s) ↔
      Gfp (guardBoxOp (stepPow ParityStrideWitness.parityUnfolding.step 3)
        ParityStrideWitness.parityGuard) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ R hExact m hm
    exact rg_divisibility_preserves_exactLifting R hExact m hm
  · exact (ParityStrideWitness.parity_even_stride_exactLifting 1 (Nat.zero_lt_succ 0)).1
  · intro m hm
    exact (ParityStrideWitness.parity_even_stride_exactLifting m hm).2
  · exact (ParityStrideWitness.parity_odd_stride_no_macro_cert 1).2.2.2

end ScaleRenormalization.StrideDivisibilityBoundary
