import Init
import Becoming.HandoffOptionEntry
import Becoming.MultiScaleViability
import WorldModelLanguage.MetaPolarity

/-!
# Path-Residual Multi-Scale Composition & Quantitative Compression × Slack Minimax (`Row WM5`, `0` axioms)

AI-written zero-axiom (`[]` axiom profile, `0` `sorry`) module closing two open obligations
from `WorldModelLanguage.MetaPolarity`:

1. **Part 1 — Eliminating `epoch_proj₁` via `PathResidualSim`:**
   `GuardedResidualSim.comp` in `WorldModelLanguage.MetaPolarity` required an extra uniform
   assumption `epoch_proj₁ : ∀ k s, sim₁.Epoch (σ₁ k) s → sim₁.EpochQ k (π₁ s)`. Here we define
   `PathResidualSim` (matching `Becoming.PathLaxSim` with an inter-step macro path
   `mid : Q → Nat → Q` and no `EpochQ` precondition inside `sim_block`/`excursion`):
   - `PathResidualSim.toPathLaxSim` embeds directly into `Becoming.PathLaxSim`.
   - `PathResidualSim.comp` composes two `PathResidualSim` layers with explicit intermediate
     path-drift bound `ρ₁` and macro placement bound `ρ` via `Becoming.PathLaxSim.compOf`,
     **requiring ZERO `epoch_proj₁` hypothesis** (only direct epoch compatibility
     `∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s)`).
   - `path_residual_transfers_viability` delegates directly to
     `Becoming.path_lax_kernel_of_certificate`.
   - `ThreeLayerNonExact` exhibits a concrete 3-layer (`(Nat × Bool) → Nat → Nat`) witness where
     **neither** `π₁` nor `π₂` is fiber-consistent (`¬ Becoming.ProjectedLaws.FibreConsistent`),
     `mid₂` is non-constant, composite placement bound `ρ = 1` is explicit, and
     `Becoming.Viability.Kernel` is constructively certified at `(42, true)` and refuted at `(100, true)`.

2. **Part 2 — Quantitative Compression × Slack Minimax Join (`Becoming.HandoffOptionEntry` × `PathResidualSim.comp`):**
   - `handoff_safe_compression_loss` invokes `Becoming.HandoffOptionEntry.handoff_safe_implies_loss_ge_div`
     to lower-bound lost safe continuations by `B / M`.
   - `residual_comp_headroom_shrink` shows composite block slack `ε₁₂ = sim₂.ε + μ₂ Δ₁` shrinks
     any fixed guard headroom `G - ε₁₂` by `μ₂ Δ₁`.
   - `compression_slack_minimax_tradeoff` states the quantitative minimax disjunction across
     codeword-compressed (`SafeHandoff`) vs residual-coupled (`PathResidualSim.comp`) regimes
     plus the combined additive lower bound `B / M + μ₂ Δ₁ ≤ handoffLoss + (ε₁₂ - sim₂.ε)`.
   - `tight_compression_slack_witness` constructs explicit parameters (`B = 30, M = 8, G = 10,
     Δ₁ = 2`) attaining exact equality `3 + 2 = 5`.

Scope note: models discrete transition processes and natural-number slack/remainder bounds;
continuous measure dynamics and ungrounded empirical rates lie outside this `import Init` module.
-/

namespace WorldModelLanguage.CompressionSlackMinimax

open _root_.Generative
open _root_.Becoming
open _root_.Becoming.HandoffOptionEntry

/-! ## Part 0: Zero-Axiom Natural Arithmetic Helpers -/

theorem add_sub_cancel_right_nat (a b : Nat) : a + b - b = a :=
  WorldModelLanguage.MetaPolarity.nat_add_sub_cancel_right a b

theorem add_sub_cancel_left_nat (a b : Nat) : a + b - a = b :=
  WorldModelLanguage.MetaPolarity.nat_add_sub_cancel_left a b

theorem sub_add_cancel_of_le {a b : Nat} (h : b ≤ a) : (a - b) + b = a :=
  WorldModelLanguage.MetaPolarity.sub_add_cancel_nat h

theorem sub_eq_zero_of_le_helper {a b : Nat} (h : a ≤ b) : a - b = 0 :=
  WorldModelLanguage.MetaPolarity.sub_eq_zero_of_le_nat h

theorem add_le_right_cancel {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b :=
  WorldModelLanguage.MetaPolarity.nat_le_of_add_le_add_right h

theorem lt_of_add_left_lt {c a b : Nat} (h : c + a < c + b) : a < b :=
  Nat.lt_of_add_lt_add_left h

theorem distNat_succ_succ (a b : Nat) : distNat (a + 1) (b + 1) = distNat a b := by
  unfold distNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem distNat_add_const_left : ∀ (k a b : Nat), distNat (k + a) (k + b) = distNat a b
  | 0, a, b => by
    change distNat (0 + a) (0 + b) = distNat a b
    rw [Nat.zero_add, Nat.zero_add]
  | k + 1, a, b => by
    have h1 : (k + 1) + a = (k + a) + 1 := Nat.add_right_comm k 1 a
    have h2 : (k + 1) + b = (k + b) + 1 := Nat.add_right_comm k 1 b
    rw [h1, h2, distNat_succ_succ]
    exact distNat_add_const_left k a b

theorem distNat_add_one_right (a : Nat) : distNat a (a + 1) = 1 := by
  unfold distNat
  rw [sub_eq_zero_of_le_helper (Nat.le_succ a), Nat.zero_add, add_sub_cancel_left_nat]

theorem distNat_add_one_left (a : Nat) : distNat (a + 1) a = 1 := by
  rw [distNat_symm]
  exact distNat_add_one_right a

theorem list_len1_cases {α : Type} : ∀ (w : List α), w.length = 1 → ∃ a, w = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => Nat.noConfusion h
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

theorem list_len2_cases {α : Type} : ∀ (w : List α), w.length = 2 → ∃ a b, w = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

/-! ## Part 1: `PathResidualSim` Without `epoch_proj₁` -/

/-- Path-tracked multi-scale residual simulation matching `Becoming.PathLaxSim` without any
intermediate `EpochQ` gate inside `sim_block` or `excursion`. -/
structure PathResidualSim {S A Q B : Type}
    (P : Process S A) (R : Process Q B)
    (π : S → Q) (σ : Nat → Nat) (M : SlackDist Q) where
  strict : Strict σ
  Epoch : Nat → S → Prop
  epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s'
  α : Nat → Nat
  β : Nat → Nat
  α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂
  β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂
  ε : Nat
  η : Nat
  mid : Q → Nat → Q
  sim_block : ∀ k s q r w s',
    Epoch (σ k) s → M.d (π s) q ≤ r →
    w.length = σ (k + 1) - σ k → Trace P s w s' →
    ∃ b q', R.step q b q' ∧ M.d (π s') q' ≤ α r + ε
  excursion : ∀ k s q r w₁ u,
    Epoch (σ k) s → M.d (π s) q ≤ r →
    w₁.length < σ (k + 1) - σ k → Trace P s w₁ u →
    M.d (π u) (mid q w₁.length) ≤ β r + η

/-- Direct embedding of `PathResidualSim` into `Becoming.PathLaxSim` (`EpochQ _ _ := True`). -/
def PathResidualSim.toPathLaxSim {S A Q B : Type}
    {P : Process S A} {R : Process Q B}
    {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathResidualSim P R π σ M) : PathLaxSim P R π σ M where
  strict := sim.strict
  Epoch := sim.Epoch
  EpochQ _ _ := True
  epoch_step := sim.epoch_step
  α := sim.α
  β := sim.β
  α_mono := sim.α_mono
  β_mono := sim.β_mono
  ε := sim.ε
  η := sim.η
  mid := sim.mid
  sim_block k s q r w s' ep _ hd hw tr := by
    obtain ⟨b, q', hStep, hDist⟩ := sim.sim_block k s q r w s' ep hd hw tr
    exact ⟨b, q', hStep, trivial, hDist⟩
  excursion k s q r w₁ u ep _ hd hlt tr :=
    sim.excursion k s q r w₁ u ep hd hlt tr

/-- Convert a `Becoming.PathLaxSim` whose `EpochQ` is trivial back to `PathResidualSim`. -/
def PathResidualSim.ofPathLaxSimTrivial {S A Q B : Type}
    {P : Process S A} {R : Process Q B}
    {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M)
    (hEpQ : ∀ k q, sim.EpochQ k q) : PathResidualSim P R π σ M where
  strict := sim.strict
  Epoch := sim.Epoch
  epoch_step := sim.epoch_step
  α := sim.α
  β := sim.β
  α_mono := sim.α_mono
  β_mono := sim.β_mono
  ε := sim.ε
  η := sim.η
  mid := sim.mid
  sim_block k s q r w s' ep hd hw tr := by
    obtain ⟨b, q', hStep, _, hDist⟩ := sim.sim_block k s q r w s' ep (hEpQ k q) hd hw tr
    exact ⟨b, q', hStep, hDist⟩
  excursion k s q r w₁ u ep hd hlt tr :=
    sim.excursion k s q r w₁ u ep (hEpQ k q) hd hlt tr

theorem macro_block_bound_local {S A Q₁ B₁ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂)
    (hEpQ₁ : ∀ k q, sim₁.EpochQ k q) :
    ∀ k s s' w,
      sim₁.Epoch (σ₁ (σ₂ k)) s →
      w.length = σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧ M₁.d (π₁ s') q₁' ≤
        LaxSim.slack sim₁.α sim₁.ε (σ₂ (k + 1) - σ₂ k) 0 := by
  intro k s s' w epS w_len tr
  let m := σ₂ (k + 1) - σ₂ k
  have hkLe : σ₂ k ≤ σ₂ (k + 1) := Nat.le_of_lt (strict₂ k)
  have hm_eq : σ₂ k + m = σ₂ (k + 1) := by
    dsimp only [m]
    rw [Nat.add_comm]
    exact sub_add_cancel_of_le hkLe
  have h_len_ge : σ₁ (σ₂ k + m) - σ₁ (σ₂ k) ≤ w.length :=
    Nat.le_of_eq ((congrArg (fun x => σ₁ x - σ₁ (σ₂ k)) hm_eq).trans w_len.symm)
  have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
  obtain ⟨u, w_rem, w₁, q₁', rem_eq, w₁_len, tr₁, tr_rem, _, _, d_m⟩ :=
    sim₁.advance_blocks m (σ₂ k) epS (hEpQ₁ (σ₂ k) (π₁ s)) hd0 h_len_ge tr
  have h_rem_zero : w_rem.length = 0 := by
    apply WorldModelLanguage.MetaPolarity.nat_add_right_cancel (c := σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k))
    have h1 : w_rem.length + (σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k)) = w.length := by
      rw [← hm_eq]
      exact rem_eq
    rw [h1, w_len, Nat.zero_add]
  cases w_rem with
  | cons _ _ => exact Nat.noConfusion h_rem_zero
  | nil =>
    cases tr_rem with
    | nil _ => exact ⟨w₁, q₁', w₁_len, tr₁, d_m⟩

theorem macro_excursion_split_local {S A Q₁ B₁ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂)
    (hEpQ₁ : ∀ k q, sim₁.EpochQ k q)
    {k : Nat} {s u : S} {w₁ : List A}
    (epS : sim₁.Epoch (σ₁ (σ₂ k)) s)
    (w₁_lt : w₁.length < σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k))
    (tr : Trace P s w₁ u) :
    ∃ (i : Nat) (s_i : S) (w_rem : List A) (w₁' : List B₁) (q₁' : Q₁),
      i < σ₂ (k + 1) - σ₂ k ∧
      w₁'.length = i ∧
      Trace R₁ (π₁ s) w₁' q₁' ∧
      w_rem.length + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) = w₁.length ∧
      w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) ∧
      Trace P s_i w_rem u ∧
      sim₁.Epoch (σ₁ (σ₂ k + i)) s_i ∧
      M₁.d (π₁ s_i) q₁' ≤ LaxSim.slack sim₁.α sim₁.ε i 0 := by
  have hk_lt_k1 : σ₂ k < σ₂ (k + 1) := strict₂ k
  have hσ_le : σ₁ (σ₂ k) ≤ σ₁ (σ₂ (k + 1)) := strict_mono_le sim₁.strict (Nat.le_of_lt hk_lt_k1)
  have h_pos_le : σ₁ 0 ≤ σ₁ (σ₂ k) + w₁.length :=
    Nat.le_trans (strict_mono_le sim₁.strict (Nat.zero_le (σ₂ k))) (Nat.le_add_right _ _)
  obtain ⟨j, hj_le, hj_lt⟩ := block_of_strict sim₁.strict h_pos_le
  have h_tot_lt : σ₁ (σ₂ k) + w₁.length < σ₁ (σ₂ (k + 1)) := by
    have h1 := Nat.add_lt_add_left w₁_lt (σ₁ (σ₂ k))
    have h2 : σ₁ (σ₂ k) + (σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k)) = σ₁ (σ₂ (k + 1)) := by
      rw [Nat.add_comm]
      exact sub_add_cancel_of_le hσ_le
    exact h2 ▸ h1
  have h_σk_le_j : σ₂ k ≤ j :=
    Nat.le_of_lt_succ (strict_lt_of_lt sim₁.strict (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj_lt))
  have h_j_lt_σk1 : j < σ₂ (k + 1) :=
    strict_lt_of_lt sim₁.strict (Nat.lt_of_le_of_lt hj_le h_tot_lt)
  obtain ⟨i, hi_eq⟩ := Nat.le.dest h_σk_le_j
  have hi_lt : i < σ₂ (k + 1) - σ₂ k := by
    refine lt_of_add_left_lt (c := σ₂ k) ?_
    have hSum : σ₂ k + (σ₂ (k + 1) - σ₂ k) = σ₂ (k + 1) := by
      rw [Nat.add_comm]
      exact sub_add_cancel_of_le (Nat.le_of_lt hk_lt_k1)
    rw [hSum, hi_eq]
    exact h_j_lt_σk1
  have h_base_le : σ₁ (σ₂ k) ≤ σ₁ (σ₂ k + i) :=
    strict_mono_le sim₁.strict (Nat.le_add_right _ _)
  have h_len_ge : σ₁ (σ₂ k + i) - σ₁ (σ₂ k) ≤ w₁.length := by
    apply add_le_right_cancel (c := σ₁ (σ₂ k))
    rw [sub_add_cancel_of_le h_base_le, Nat.add_comm w₁.length _, hi_eq]
    exact hj_le
  have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
  obtain ⟨s_i, w_rem, w₁', q₁', rem_eq, w₁'_len, tr₁, tr_rem, epSi, _, d_i⟩ :=
    sim₁.advance_blocks i (σ₂ k) epS (hEpQ₁ (σ₂ k) (π₁ s)) hd0 h_len_ge tr
  have hj_lt' : σ₁ (σ₂ k) + w₁.length < σ₁ (σ₂ k + i + 1) := hi_eq ▸ hj_lt
  have h_rem_lt : w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) := by
    refine lt_of_add_left_lt (c := σ₁ (σ₂ k + i)) ?_
    have eq1 : σ₁ (σ₂ k + i) + w_rem.length = σ₁ (σ₂ k) + w₁.length := by
      calc σ₁ (σ₂ k + i) + w_rem.length
          = ((σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) + σ₁ (σ₂ k)) + w_rem.length :=
              congrArg (· + w_rem.length) (sub_add_cancel_of_le h_base_le).symm
        _ = (σ₁ (σ₂ k) + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k))) + w_rem.length := by
              rw [Nat.add_comm (σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) (σ₁ (σ₂ k))]
        _ = σ₁ (σ₂ k) + ((σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) + w_rem.length) := Nat.add_assoc _ _ _
        _ = σ₁ (σ₂ k) + (w_rem.length + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k))) :=
              congrArg (σ₁ (σ₂ k) + ·) (Nat.add_comm _ _)
        _ = σ₁ (σ₂ k) + w₁.length := congrArg (σ₁ (σ₂ k) + ·) rem_eq
    have hEnd : σ₁ (σ₂ k + i) + (σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i)) = σ₁ (σ₂ k + i + 1) := by
      rw [Nat.add_comm]
      exact sub_add_cancel_of_le (Nat.le_of_lt (sim₁.strict (σ₂ k + i)))
    rw [eq1, hEnd]
    exact hj_lt'
  exact ⟨i, s_i, w_rem, w₁', q₁', hi_lt, w₁'_len, tr₁, rem_eq, h_rem_lt, tr_rem, epSi, d_i⟩

/-- **Two-step path-residual composition (`PathResidualSim.comp`, ZERO `epoch_proj₁`):**
Composes `sim₁` and `sim₂` using `Becoming.PathLaxSim.compOf`, tracking intermediate
macro drift `ρ₁` (`M₁.d (sim₁.mid x i) x ≤ ρ₁`, zero when `sim₁.mid` is constant) and explicit
placement bound `ρ` along `mid` without requiring `epoch_proj₁`. -/
def PathResidualSim.comp {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : PathResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (ρ₁ : Nat) (mid₁_drift : ∀ q₁ i, M₁.d (sim₁.mid q₁ i) q₁ ≤ ρ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ) :
    PathResidualSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  let sim1Path := sim₁.toPathLaxSim
  let sim2Path := sim₂.toPathLaxSim
  let composed : PathLaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
    PathLaxSim.compOf sim2Path (fun k => σ₁ (σ₂ k))
      (sim₁.strict.comp sim₂.strict) sim₁.Epoch sim₁.epoch_step epoch_compat
      mid (μ₂ Δ₁) (μ₂ (sim₁.β Δ₁ + sim₁.η + ρ₁)) ρ
      (fun k s t w es len tr => by
        obtain ⟨bs, x, hbs, tx, dx⟩ :=
          macro_block_bound_local sim1Path sim₂.strict (fun _ _ => trivial) k s t w es len tr
        have hRad : LaxSim.slack sim₁.α sim₁.ε bs.length 0 ≤ Δ₁ :=
          LaxSim.slack_le_of_absorb sim₁.α_mono absorb₁ bs.length 0 (Nat.zero_le Δ₁)
        exact ⟨bs, x, hbs, tx, Nat.le_trans (lip₂ (π₁ t) x) (μ₂_mono (Nat.le_trans dx (hbs ▸ hRad)))⟩)
      (fun k s u w es lt tr => by
        obtain ⟨j, t, wr, bs, x, hj, hbs, tx, offset, hr, remTrace, et, dx⟩ :=
          macro_excursion_split_local sim1Path sim₂.strict (fun _ _ => trivial) es lt tr
        have hAtGrid : M₁.d (π₁ t) x ≤ Δ₁ :=
          Nat.le_trans dx (LaxSim.slack_le_of_absorb sim₁.α_mono absorb₁ j 0 (Nat.zero_le Δ₁))
        have hAtPath : M₁.d (π₁ u) (sim₁.mid x wr.length) ≤ sim₁.β Δ₁ + sim₁.η :=
          sim₁.excursion (σ₂ k + j) t x Δ₁ wr u et hAtGrid hr remTrace
        have hToGrid : M₁.d (π₁ u) x ≤ sim₁.β Δ₁ + sim₁.η + ρ₁ :=
          Nat.le_trans (M₁.tri (π₁ u) (sim₁.mid x wr.length) x)
            (Nat.add_le_add hAtPath (mid₁_drift x wr.length))
        have hLower : σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ w.length := by
          rw [← offset]
          exact Nat.le_add_left _ _
        have hUpper : w.length < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) := by
          rw [← offset]
          have hLt : wr.length + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k)) <
              (σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k + j)) + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k)) :=
            Nat.add_lt_add_right hr _
          have hCancel := CoreHelpers.sub_sub_cancel_mono
            (strict_mono_le sim₁.strict (Nat.le_add_right (σ₂ k) j))
            (Nat.le_of_lt (sim₁.strict (σ₂ k + j)))
          exact hCancel ▸ hLt
        refine ⟨bs, x, hbs ▸ hj, tx, ?_, Nat.le_trans (lip₂ (π₁ u) x) (μ₂_mono hToGrid)⟩
        intro q
        exact hbs ▸ place k j w.length q hj hLower hUpper)
  PathResidualSim.ofPathLaxSimTrivial composed (fun _ _ => trivial)

theorem PathResidualSim.comp_ε {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : PathResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (ρ₁ : Nat) (mid₁_drift : ∀ q₁ i, M₁.d (sim₁.mid q₁ i) q₁ ≤ ρ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ) :
    (PathResidualSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place).ε =
      sim₂.ε + μ₂ Δ₁ := rfl

theorem PathResidualSim.comp_η {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : PathResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (ρ₁ : Nat) (mid₁_drift : ∀ q₁ i, M₁.d (sim₁.mid q₁ i) q₁ ≤ ρ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ) :
    (PathResidualSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place).η =
      sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η + ρ₁) + ρ) := rfl

/-- **Path-residual infinite-horizon viability transfer (`path_residual_transfers_viability`):**
Directly reuses `Becoming.path_lax_kernel_of_certificate` without requiring `epoch_proj`. -/
theorem path_residual_transfers_viability {S A Q B : Type}
    {P : Process S A} {R : Process Q B}
    {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathResidualSim P R π σ M)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) →
      M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (init : K (π s₀)) :
    Viability.Kernel P guardS s₀ :=
  path_lax_kernel_of_certificate sim.toPathLaxSim cert Δ absorb margin epoch₀ trivial init

/-! ### Concrete `[]`-Axiom 3-Layer Non-Exact Witness (`L₀ → L₁ → L₂`) -/

namespace ThreeLayerNonExact

abbrev div2 := WorldModelLanguage.MetaPolarity.div2

def damp43 (x : Nat) : Nat := div2 (43 + x)
def damp21 (x : Nat) : Nat := div2 (21 + x)

def next₀ (s : Nat × Bool) (_ : Unit) : Nat × Bool :=
  (damp43 s.1 + cond s.2 1 0, s.2)

def next₁ (q₁ : Nat) (_ : Unit) : Nat := damp43 q₁
def next₂ (q₂ : Nat) (_ : Unit) : Nat := damp21 (damp21 q₂)

def proc₀ : Process (Nat × Bool) Unit := Viability.disturbed next₀ (fun _ => True)
def proc₁ : Process Nat Unit := Viability.disturbed next₁ (fun _ => True)
def proc₂ : Process Nat Unit := Viability.disturbed next₂ (fun _ => True)

def π₁ (s : Nat × Bool) : Nat := s.1
def π₂ (q₁ : Nat) : Nat := div2 q₁

def σ₁ (j : Nat) : Nat := j
def σ₂ (k : Nat) : Nat := 2 * k

def guard₀ (s : Nat × Bool) : Prop := s.1 ≤ 89
def guard₂ (q₂ : Nat) : Prop := 20 ≤ q₂ ∧ q₂ ≤ 22
def K₂ (q₂ : Nat) : Prop := 20 ≤ q₂ ∧ q₂ ≤ 22

def tag21 : Nat → Bool
  | 21 => false
  | _ => true

def tag10 : Nat → Bool
  | 10 => false
  | _ => true

theorem pi1_not_congruent : ¬ ProjectedLaws.FibreConsistent next₀ π₁ := by
  intro hFc
  have hImg : (21 : Nat) = 22 := hFc (0, false) (0, true) rfl ()
  exact Bool.noConfusion (congrArg tag21 hImg)

theorem pi2_not_congruent : ¬ ProjectedLaws.FibreConsistent next₁ π₂ := by
  intro hFc
  have hImg : (10 : Nat) = 11 := hFc 0 1 rfl ()
  exact Bool.noConfusion (congrArg tag10 hImg)

theorem damp43_lip (x q : Nat) :
    distNat (damp43 x) (damp43 q) ≤ div2 (distNat x q) + 1 := by
  unfold damp43
  have hBase : distNat (div2 (43 + x)) (div2 (43 + q)) ≤ div2 (distNat (43 + x) (43 + q)) + 1 :=
    WorldModelLanguage.MetaPolarity.ThreeLayerWitness.distNat_div2_half_plus_one (43 + x) (43 + q)
  have hDistEq : distNat (43 + x) (43 + q) = distNat x q := distNat_add_const_left 43 x q
  exact hDistEq ▸ hBase

theorem damp21_lip (a b : Nat) :
    distNat (damp21 a) (damp21 b) ≤ div2 (distNat a b) + 1 := by
  unfold damp21
  have hBase : distNat (div2 (21 + a)) (div2 (21 + b)) ≤ div2 (distNat (21 + a) (21 + b)) + 1 :=
    WorldModelLanguage.MetaPolarity.ThreeLayerWitness.distNat_div2_half_plus_one (21 + a) (21 + b)
  have hDistEq : distNat (21 + a) (21 + b) = distNat a b := distNat_add_const_left 21 a b
  exact hDistEq ▸ hBase

theorem damp43_bit_bound (x q : Nat) (b : Bool) :
    distNat (damp43 x + cond b 1 0) (damp43 q) ≤ div2 (distNat x q) + 2 := by
  have hTri := distNat_tri (damp43 x + cond b 1 0) (damp43 x) (damp43 q)
  have hA : distNat (damp43 x + cond b 1 0) (damp43 x) ≤ 1 := by
    cases b
    · change distNat (damp43 x + 0) (damp43 x) ≤ 1
      rw [Nat.add_zero, distNat_self]
      exact Nat.zero_le 1
    · change distNat (damp43 x + 1) (damp43 x) ≤ 1
      rw [distNat_add_one_left]
      exact Nat.le_refl 1
  have hSum := Nat.add_le_add hA (damp43_lip x q)
  have hAssoc : 1 + (div2 (distNat x q) + 1) = div2 (distNat x q) + 2 := by
    rw [Nat.add_comm 1 _, Nat.add_assoc]
  exact Nat.le_trans hTri (hAssoc ▸ hSum)

theorem damp43_step4 (q : Nat) : damp43 (q + 4) = damp43 q + 2 := rfl
theorem div2_step2 (q : Nat) : div2 (q + 2) = div2 q + 1 := rfl
theorem damp21_step2 (q : Nat) : damp21 (q + 2) = damp21 q + 1 := rfl

theorem half_damp43_close : ∀ q₁ : Nat,
    distNat (div2 (damp43 q₁)) (damp21 (div2 q₁)) ≤ 1
  | 0 => show distNat 10 10 ≤ 1 by rw [distNat_self]; exact Nat.zero_le 1
  | 1 => show distNat 11 10 ≤ 1 by rw [distNat_add_one_left]; exact Nat.le_refl 1
  | 2 => show distNat 11 11 ≤ 1 by rw [distNat_self]; exact Nat.zero_le 1
  | 3 => show distNat 11 11 ≤ 1 by rw [distNat_self]; exact Nat.zero_le 1
  | q + 4 => by
    have h1 : div2 (damp43 (q + 4)) = div2 (damp43 q) + 1 := by
      rw [damp43_step4, div2_step2]
    have h2 : damp21 (div2 (q + 4)) = damp21 (div2 q) + 1 := by
      have hd4 : div2 (q + 4) = div2 q + 2 := by
        rw [show q + 4 = (q + 2) + 2 from Nat.add_assoc q 2 2, div2_step2, div2_step2]
      rw [hd4, damp21_step2]
    rw [h1, h2, distNat_succ_succ]
    exact half_damp43_close q

theorem one_step_upper_bound (q₁ q₂ : Nat) :
    distNat (div2 (damp43 q₁)) (damp21 q₂) ≤ distNat (div2 q₁) q₂ + 2 := by
  have hTri := distNat_tri (div2 (damp43 q₁)) (damp21 (div2 q₁)) (damp21 q₂)
  have h1 := half_damp43_close q₁
  have h2 := Nat.le_trans (damp21_lip (div2 q₁) q₂)
    (Nat.add_le_add_right (WorldModelLanguage.MetaPolarity.div2_le_self (distNat (div2 q₁) q₂)) 1)
  have hSum := Nat.add_le_add h1 h2
  have hAssoc : 1 + (distNat (div2 q₁) q₂ + 1) = distNat (div2 q₁) q₂ + 2 := by
    rw [Nat.add_comm 1 _, Nat.add_assoc]
  exact Nat.le_trans hTri (hAssoc ▸ hSum)

theorem two_step_upper_bound (q₁ q₂ : Nat) :
    distNat (div2 (damp43 (damp43 q₁))) (damp21 (damp21 q₂)) ≤ div2 (distNat (div2 q₁) q₂) + 3 := by
  have hTri := distNat_tri (div2 (damp43 (damp43 q₁))) (damp21 (div2 (damp43 q₁))) (damp21 (damp21 q₂))
  have h1 := half_damp43_close (damp43 q₁)
  have h2 := damp21_lip (div2 (damp43 q₁)) (damp21 q₂)
  have h3 := half_damp43_close q₁
  have h4 := damp21_lip (div2 q₁) q₂
  have hMid : distNat (div2 (damp43 q₁)) (damp21 q₂) ≤ div2 (distNat (div2 q₁) q₂) + 2 := by
    have hT := distNat_tri (div2 (damp43 q₁)) (damp21 (div2 q₁)) (damp21 q₂)
    have hS := Nat.add_le_add h3 h4
    have hA : 1 + (div2 (distNat (div2 q₁) q₂) + 1) = div2 (distNat (div2 q₁) q₂) + 2 := by
      rw [Nat.add_comm 1 _, Nat.add_assoc]
    exact Nat.le_trans hT (hA ▸ hS)
  have hDivMid : div2 (distNat (div2 (damp43 q₁)) (damp21 q₂)) ≤
      div2 (div2 (distNat (div2 q₁) q₂) + 2) :=
    WorldModelLanguage.MetaPolarity.div2_le_div2 hMid
  have hStep : div2 (div2 (distNat (div2 q₁) q₂) + 2) =
      div2 (div2 (distNat (div2 q₁) q₂)) + 1 := rfl
  have hSelf : div2 (div2 (distNat (div2 q₁) q₂)) ≤ div2 (distNat (div2 q₁) q₂) :=
    WorldModelLanguage.MetaPolarity.div2_le_self _
  have h2Fin : distNat (damp21 (div2 (damp43 q₁))) (damp21 (damp21 q₂)) ≤
      div2 (distNat (div2 q₁) q₂) + 2 :=
    Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right hDivMid 1)
      (Nat.add_le_add_right (hStep ▸ Nat.add_le_add_right hSelf 1) 1))
  have hSum := Nat.add_le_add h1 h2Fin
  have hA2 : 1 + (div2 (distNat (div2 q₁) q₂) + 2) = div2 (distNat (div2 q₁) q₂) + 3 := by
    rw [Nat.add_comm 1 _, Nat.add_assoc]
  exact Nat.le_trans hTri (hA2 ▸ hSum)

def sim₁ : PathResidualSim proc₀ proc₁ π₁ σ₁ SlackDist.nat where
  strict k := Nat.lt_succ_self k
  Epoch _ _ := True
  epoch_step _ _ _ _ _ _ := trivial
  α r := div2 r
  β r := r
  α_mono {_ _} h := WorldModelLanguage.MetaPolarity.div2_le_div2 h
  β_mono {_ _} h := h
  ε := 2
  η := 0
  mid q _ := q
  sim_block k s q₁ r w s' _ hd hw tr := by
    have hSub : σ₁ (k + 1) - σ₁ k = 1 := by
      change (k + 1) - k = 1
      rw [Nat.add_comm k 1]
      exact add_sub_cancel_right_nat 1 k
    obtain ⟨_, hwEq⟩ := list_len1_cases w (hw.trans hSub)
    subst hwEq
    have hs' : s' = next₀ s () := ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hs'
    refine ⟨(), next₁ q₁ (), ⟨trivial, rfl⟩, ?_⟩
    change distNat (damp43 s.1 + cond s.2 1 0) (damp43 q₁) ≤ div2 r + 2
    exact Nat.le_trans (damp43_bit_bound s.1 q₁ s.2)
      (Nat.add_le_add_right (WorldModelLanguage.MetaPolarity.div2_le_div2 hd) 2)
  excursion k s q₁ r w₁ u _ hd hlt tr := by
    have hSub : σ₁ (k + 1) - σ₁ k = 1 := by
      change (k + 1) - k = 1
      rw [Nat.add_comm k 1]
      exact add_sub_cancel_right_nat 1 k
    have hlt1 : w₁.length < 1 := hSub ▸ hlt
    cases w₁ with
    | nil =>
      have hu : u = s := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact hd
    | cons _ _ => exact absurd hlt1 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))

def mid₂ (q₂ : Nat) : Nat → Nat
  | 0 => q₂
  | _ => damp21 q₂

def sim₂ : PathResidualSim proc₁ proc₂ π₂ σ₂ SlackDist.nat where
  strict k := by
    change 2 * k < 2 * (k + 1)
    rw [Nat.mul_add 2 k 1, Nat.mul_one]
    exact Nat.lt_trans (Nat.lt_succ_self (2 * k)) (Nat.lt_succ_self (2 * k + 1))
  Epoch _ _ := True
  epoch_step _ _ _ _ _ _ := trivial
  α r := div2 r
  β r := r
  α_mono {_ _} h := WorldModelLanguage.MetaPolarity.div2_le_div2 h
  β_mono {_ _} h := h
  ε := 3
  η := 2
  mid := mid₂
  sim_block k q₁ q₂ r w q₁' _ hd hw tr := by
    have hSub : σ₂ (k + 1) - σ₂ k = 2 := by
      change 2 * (k + 1) - 2 * k = 2
      rw [Nat.mul_add 2 k 1, Nat.mul_one]
      exact add_sub_cancel_left_nat (2 * k) 2
    obtain ⟨_, _, hwEq⟩ := list_len2_cases w (hw.trans hSub)
    subst hwEq
    have hq' : q₁' = next₁ (next₁ q₁ ()) () := ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hq'
    refine ⟨(), next₂ q₂ (), ⟨trivial, rfl⟩, ?_⟩
    change distNat (div2 (damp43 (damp43 q₁))) (damp21 (damp21 q₂)) ≤ div2 r + 3
    exact Nat.le_trans (two_step_upper_bound q₁ q₂)
      (Nat.add_le_add_right (WorldModelLanguage.MetaPolarity.div2_le_div2 hd) 3)
  excursion k q₁ q₂ r w₁ u _ hd hlt tr := by
    have hSub : σ₂ (k + 1) - σ₂ k = 2 := by
      change 2 * (k + 1) - 2 * k = 2
      rw [Nat.mul_add 2 k 1, Nat.mul_one]
      exact add_sub_cancel_left_nat (2 * k) 2
    have hlt2 : w₁.length < 2 := hSub ▸ hlt
    cases w₁ with
    | nil =>
      have hu : u = q₁ := ((Viability.trace_disturbed_iff.mp tr).2).symm
      rw [hu]
      change distNat (div2 q₁) q₂ ≤ r + 2
      exact Nat.le_trans hd (Nat.le_add_right r 2)
    | cons _ ws =>
      cases ws with
      | nil =>
        have hu : u = next₁ q₁ () := ((Viability.trace_disturbed_iff.mp tr).2).symm
        rw [hu]
        change distNat (div2 (damp43 q₁)) (damp21 q₂) ≤ r + 2
        exact Nat.le_trans (one_step_upper_bound q₁ q₂) (Nat.add_le_add_right hd 2)
      | cons _ _ => exact absurd hlt2 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

def mid₁₂ (q₂ : Nat) : Nat → Nat
  | 0 => q₂
  | _ => damp21 q₂ + 1

theorem div2_le_div2_nat (a b : Nat) (h : a ≤ b) : div2 a ≤ div2 b :=
  WorldModelLanguage.MetaPolarity.div2_le_div2 h

theorem sim₁₂_distNat_div2_compat (x y : Nat) : distNat (div2 x) (div2 y) ≤ distNat x y :=
  WorldModelLanguage.MetaPolarity.ThreeLayerWitness.distNat_div2_le x y

def sim₁₂ : PathResidualSim proc₀ proc₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) SlackDist.nat :=
  PathResidualSim.comp sim₁ sim₂ (fun _ _ _ => trivial) id (fun h => h)
    sim₁₂_distNat_div2_compat
    4 (Nat.le_refl 4)
    0 (fun q₁ _ => by
      change distNat q₁ q₁ ≤ 0
      rw [distNat_self]
      exact Nat.le_refl 0)
    mid₁₂ 1 (fun k j i q₂ _ hLow hUp => by
      have hLow' : j ≤ i := by
        change σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i at hLow
        unfold σ₁ at hLow
        rw [add_sub_cancel_left_nat] at hLow
        exact hLow
      have hUp' : i < j + 1 := by
        change i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) at hUp
        unfold σ₁ at hUp
        have hEq : (σ₂ k + j + 1) - σ₂ k = j + 1 := by
          rw [Nat.add_assoc]
          exact add_sub_cancel_left_nat (σ₂ k) (j + 1)
        exact hEq ▸ hUp
      have hjEq : j = i := Nat.le_antisymm hLow' (Nat.le_of_lt_succ hUp')
      subst hjEq
      cases j with
      | zero =>
        change distNat q₂ q₂ ≤ 1
        rw [distNat_self]
        exact Nat.zero_le 1
      | succ _ =>
        change distNat (damp21 q₂) (damp21 q₂ + 1) ≤ 1
        rw [distNat_add_one_right]
        exact Nat.le_refl 1)

theorem sim₁₂_slacks : sim₁₂.ε = 7 ∧ sim₁₂.η = 7 := ⟨rfl, rfl⟩

theorem damp21_preserves_band {q : Nat} (hLo : 20 ≤ q) (hHi : q ≤ 22) :
    20 ≤ damp21 q ∧ damp21 q ≤ 22 := by
  have h1 : damp21 20 ≤ damp21 q := div2_le_div2_nat (21 + 20) (21 + q) (Nat.add_le_add_left hLo 21)
  have h2 : damp21 q ≤ damp21 22 := div2_le_div2_nat (21 + q) (21 + 22) (Nat.add_le_add_left hHi 21)
  have hEqLo : damp21 20 = 20 := rfl
  have hEqHi : damp21 22 = 21 := rfl
  exact ⟨hEqLo ▸ h1, Nat.le_trans h2 (hEqHi ▸ Nat.le_succ 21)⟩

def cert₂ : Viability.Certificate proc₂ guard₂ K₂ where
  within _ h := h
  closed _ _ q' hStep hIn := by
    obtain ⟨_, moved⟩ := hStep
    subst moved
    obtain ⟨hLo, hHi⟩ := hIn
    change 20 ≤ damp21 (damp21 _) ∧ damp21 (damp21 _) ≤ 22
    have hOne := damp21_preserves_band hLo hHi
    exact damp21_preserves_band hOne.1 hOne.2

theorem le_two_mul_div2_add_one (n : Nat) : n ≤ 2 * div2 n + 1 :=
  WorldModelLanguage.MetaPolarity.ThreeLayerWitness.le_two_mul_div2_add_one n

theorem le_of_distNat_le {a b d : Nat} (h : distNat a b ≤ d) : a ≤ b + d := by
  have hSub : a - b ≤ d := Nat.le_trans (Nat.le_add_right (a - b) (b - a)) h
  cases Nat.le_total b a with
  | inl hba =>
    have h1 : a ≤ b + (a - b) := by
      rw [Nat.add_comm b (a - b), sub_add_cancel_of_le hba]
      exact Nat.le_refl a
    exact Nat.le_trans h1 (Nat.add_le_add_left hSub b)
  | inr hab => exact Nat.le_trans hab (Nat.le_add_right b d)

theorem three_layer_non_exact_certified : Viability.Kernel proc₀ guard₀ (42, true) := by
  refine path_residual_transfers_viability sim₁₂ cert₂ 14
    (Nat.le_refl 14)
    (fun q₂ i u ⟨hLo, hHi⟩ _ hDist => by
      change u.1 ≤ 89
      have hMid : mid₁₂ q₂ i ≤ 23 := by
        cases i with
        | zero => exact Nat.le_trans hHi (Nat.le_succ 22)
        | succ _ =>
          have hBand := damp21_preserves_band hLo hHi
          exact Nat.succ_le_succ hBand.2
      have hDiv : div2 u.1 ≤ 44 :=
        Nat.le_trans (le_of_distNat_le (by exact hDist : distNat (div2 u.1) (mid₁₂ q₂ i) ≤ 21))
          (Nat.add_le_add_right hMid 21)
      exact Nat.le_trans (le_two_mul_div2_add_one u.1) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hDiv) 1))
    trivial ⟨Nat.le_succ 20, Nat.le_succ 21⟩

theorem three_layer_non_exact_nontrivial : ¬ Viability.Kernel proc₀ guard₀ (100, true) := by
  intro hKern
  have hBad : (100 : Nat) ≤ 89 := hKern (100, true) (Reach.refl proc₀ (100, true))
  have hLt : (89 : Nat) < 100 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 10)
  exact Nat.not_le_of_gt hLt hBad

end ThreeLayerNonExact

/-! ## Part 2: Quantitative Compression × Slack Minimax Join -/

/-- Compression lower bound imported directly from `Becoming.HandoffOptionEntry`:
encoding budget `B` into `M > 0` codewords under `SafeHandoff` loses at least `B / M` safe requests. -/
theorem handoff_safe_compression_loss (B M : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M)
    (allow : Nat → Nat → Bool) (hSafe : SafeHandoff B enc allow) :
    ∃ r, r ≤ B ∧ B / M ≤ handoffLoss enc allow r :=
  (handoff_safe_implies_loss_ge_div B M hM enc hEnc allow hSafe).1

/-- Multi-scale residual composition shrinks any fixed guard headroom `G - ε` by `μ₂ Δ₁`:
composite block slack is `sim₂.ε + μ₂ Δ₁`, so `(G - ε₁₂) + μ₂ Δ₁ = G - sim₂.ε`. -/
theorem residual_comp_headroom_shrink {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : PathResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (ρ₁ : Nat) (mid₁_drift : ∀ q₁ i, M₁.d (sim₁.mid q₁ i) q₁ ≤ ρ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ)
    (G : Nat) (hBud : sim₂.ε + μ₂ Δ₁ ≤ G) :
    let sim₁₂ := PathResidualSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place
    (G - sim₁₂.ε) + μ₂ Δ₁ = G - sim₂.ε ∧ sim₁₂.ε - sim₂.ε = μ₂ Δ₁ := by
  intro sim₁₂
  have hEps : sim₁₂.ε = sim₂.ε + μ₂ Δ₁ :=
    PathResidualSim.comp_ε sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place
  rw [hEps]
  have hSub : (G - (sim₂.ε + μ₂ Δ₁)) + μ₂ Δ₁ = G - sim₂.ε := by
    apply WorldModelLanguage.MetaPolarity.nat_add_right_cancel (c := sim₂.ε)
    rw [Nat.add_assoc, Nat.add_comm (μ₂ Δ₁) sim₂.ε, sub_add_cancel_of_le hBud]
    exact (sub_add_cancel_of_le (Nat.le_trans (Nat.le_add_right sim₂.ε (μ₂ Δ₁)) hBud)).symm
  exact ⟨hSub, add_sub_cancel_left_nat sim₂.ε (μ₂ Δ₁)⟩

/-- **Quantitative Compression × Slack Minimax Tradeoff (`compression_slack_minimax_tradeoff`):**
Across any architecture combining a finite-codeword `enc/allow` interface (budget `B`, `M > 0`
codewords) with 2-scale residual transfer (`sim₁`, `sim₂`, budget `G ≥ sim₂.ε + μ₂ Δ₁`):
1. Any `SafeHandoff` encoder-decoder loses at least `B / M` safe continuations OR residual
   headroom `G - ε₁₂` shrinks by `μ₂ Δ₁`;
2. When both `SafeHandoff` and 2-step residual composition hold simultaneously, their combined
   additive penalty satisfies `B / M + μ₂ Δ₁ ≤ handoffLoss enc allow r + (ε₁₂ - sim₂.ε)` at
   some witness remainder `r ≤ B`. -/
theorem compression_slack_minimax_tradeoff {S A Q₁ B₁ Q₂ B₂ : Type}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathResidualSim P R₁ π₁ σ₁ M₁)
    (sim₂ : PathResidualSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (ρ₁ : Nat) (mid₁_drift : ∀ q₁ i, M₁.d (sim₁.mid q₁ i) q₁ ≤ ρ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ)
    (B M G : Nat) (hM : 0 < M)
    (enc : Nat → Nat) (hEnc : ∀ r, r ≤ B → enc r < M)
    (allow : Nat → Nat → Bool)
    (hJoint : SafeHandoff B enc allow ∧ sim₂.ε + μ₂ Δ₁ ≤ G) :
    let sim₁₂ := PathResidualSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place
    ((∃ r, r ≤ B ∧ B / M ≤ handoffLoss enc allow r) ∨
      ((G - sim₁₂.ε) + μ₂ Δ₁ = G - sim₂.ε)) ∧
    (∃ r, r ≤ B ∧
      B / M + μ₂ Δ₁ ≤ handoffLoss enc allow r + (sim₁₂.ε - sim₂.ε) ∧
      (G - sim₁₂.ε) + μ₂ Δ₁ = G - sim₂.ε) := by
  intro sim₁₂
  obtain ⟨hSafe, hBud⟩ := hJoint
  obtain ⟨r, hrB, hrLoss⟩ := handoff_safe_compression_loss B M hM enc hEnc allow hSafe
  obtain ⟨hHeadroom, hSlackDiff⟩ :=
    residual_comp_headroom_shrink sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ ρ₁ mid₁_drift mid ρ place G hBud
  refine ⟨Or.inl ⟨r, hrB, hrLoss⟩, ⟨r, hrB, ?_, hHeadroom⟩⟩
  rw [hSlackDiff]
  exact Nat.add_le_add_right hrLoss (μ₂ Δ₁)

/-- Concrete tight witness attaining exact equality in `compression_slack_minimax_tradeoff`:
`B = 30`, `M = 8` (`B / M = 3`), `G = 10`, `sim₂.ε = 1`, `μ₂ Δ₁ = 2` (`ε₁₂ = 3`, headroom `7 = 9 - 2`),
achieving `handoffLoss encOpt allowOpt 3 = 3` and exact equality `B / M + μ₂ Δ₁ = 5 = 3 + (3 - 1)`. -/
def tightDampProc : Process Nat Unit :=
  Viability.disturbed (fun n _ => ThreeLayerNonExact.damp21 n) (fun _ => True)

theorem tight_damp21_lip (n q : Nat) :
    distNat (ThreeLayerNonExact.damp21 n) (ThreeLayerNonExact.damp21 q) ≤
      WorldModelLanguage.MetaPolarity.div2 (distNat n q) + 1 := by
  have hBase : distNat (WorldModelLanguage.MetaPolarity.div2 (21 + n))
      (WorldModelLanguage.MetaPolarity.div2 (21 + q)) ≤
      WorldModelLanguage.MetaPolarity.div2 (distNat (21 + n) (21 + q)) + 1 :=
    WorldModelLanguage.MetaPolarity.ThreeLayerWitness.distNat_div2_half_plus_one (21 + n) (21 + q)
  have hDist : distNat (21 + n) (21 + q) = distNat n q := distNat_add_const_left 21 n q
  exact Eq.subst (motive := fun x =>
    distNat (WorldModelLanguage.MetaPolarity.div2 (21 + n))
      (WorldModelLanguage.MetaPolarity.div2 (21 + q)) ≤
      WorldModelLanguage.MetaPolarity.div2 x + 1) hDist hBase

def tightSim₁ : PathResidualSim tightDampProc tightDampProc id (fun k => k) SlackDist.nat where
  strict k := Nat.lt_succ_self k
  Epoch _ _ := True
  epoch_step _ _ _ _ _ _ := trivial
  α r := WorldModelLanguage.MetaPolarity.div2 r
  β r := r
  α_mono {_ _} h := WorldModelLanguage.MetaPolarity.div2_le_div2 h
  β_mono {_ _} h := h
  ε := 1
  η := 0
  mid q _ := q
  sim_block k n q r w n' _ hd hw tr := by
    have hSub : (k + 1) - k = 1 := by
      rw [Nat.add_comm k 1]
      exact add_sub_cancel_right_nat 1 k
    obtain ⟨_, hwEq⟩ := list_len1_cases w (hw.trans hSub)
    subst hwEq
    have hn' : n' = ThreeLayerNonExact.damp21 n := ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hn'
    refine ⟨(), ThreeLayerNonExact.damp21 q, ⟨trivial, rfl⟩, ?_⟩
    exact Nat.le_trans (tight_damp21_lip n q)
      (Nat.add_le_add_right (WorldModelLanguage.MetaPolarity.div2_le_div2 hd) 1)
  excursion k n q r w₁ u _ hd hlt tr := by
    have hSub : (k + 1) - k = 1 := by
      rw [Nat.add_comm k 1]
      exact add_sub_cancel_right_nat 1 k
    have hlt1 : w₁.length < 1 := hSub ▸ hlt
    cases w₁ with
    | nil =>
      have hu : u = n := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact hd
    | cons _ _ => exact absurd hlt1 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))

def tightSim₂ : PathResidualSim tightDampProc tightDampProc id (fun k => k) SlackDist.nat :=
  tightSim₁

def tightSim₁₂ : PathResidualSim tightDampProc tightDampProc (fun n => id (id n)) (fun k => k) SlackDist.nat :=
  PathResidualSim.comp tightSim₁ tightSim₂ (fun _ _ _ => trivial) id (fun h => h)
    (fun _ _ => Nat.le_refl _) 2 (Nat.le_refl 2)
    0 (fun q _ => by change distNat q q ≤ 0; rw [distNat_self]; exact Nat.le_refl 0)
    (fun q _ => q) 0
    (fun _ _ _ q _ _ _ => by
      change distNat q q ≤ 0
      rw [distNat_self]
      exact Nat.le_refl 0)

theorem tight_compression_slack_witness :
    SafeHandoff 30 (PremiseRecognition.encOpt 30 8) (PremiseRecognition.allowOpt 30 8 0) ∧
    (tightSim₁₂.ε = 3 ∧ (10 - tightSim₁₂.ε) + 2 = 10 - tightSim₂.ε) ∧
    30 / 8 + 2 =
      handoffLoss (PremiseRecognition.encOpt 30 8) (PremiseRecognition.allowOpt 30 8 0) (30 / 8) +
        (tightSim₁₂.ε - tightSim₂.ε) := by
  have hTight := handoff_loss_tight 30 8 (Nat.zero_lt_succ 7)
  have hEq : handoffLoss (PremiseRecognition.encOpt 30 8)
      (PremiseRecognition.allowOpt 30 8 0) (30 / 8) = 30 / 8 := hTight.2.2.2.2
  have hSum : 30 / 8 + 2 = 30 / 8 + (tightSim₁₂.ε - tightSim₂.ε) := rfl
  exact ⟨hTight.2.1, ⟨rfl, rfl⟩,
    hSum.trans (congrArg (fun x => x + (tightSim₁₂.ε - tightSim₂.ε)) hEq.symm)⟩

end WorldModelLanguage.CompressionSlackMinimax
