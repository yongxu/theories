import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import ProjectionAudit.Core
import ProjectionAudit.SeamAndTurn

/-!
# Compositional Scaffolding, Funnel Reachability, Query Walls & Pass-Through (`ComputationalArrow.CompositionalScaffolding`)

Row `CB2`, Module 2 (Layer `L1`, strictly `0` axioms `[]`, `Init` and `Std` dependencies, zero Mathlib,
zero `UniversalKernel`). Formalizes why bounded causal agents facing combinatorial search spaces
rely on folding funnels, modular compositional interfaces, and construction-time seam pass-through,
together with sharp counter-walls showing what neither local trapping nor lossless black-box
visibility can replace:

1. **Folding-Funnel Landscape Polynomial Reachability (Levinthal Funnel):**
   - `FunnelLandscape S` with integer energy/distance rank `rank : S → Nat`, local causal move
     `step : S → S`, strict descent away from ground states, and ground fixed points.
   - `funnel_reaches_ground_within_rank` calls `Becoming.Kernel.Enriched.antitone_chain_stabilizes`
     directly to prove every orbit hits `rank = 0` in at most `L.rank s₀` steps, and
     `funnel_stays_at_ground` / `funnel_ground_closed` (via `Becoming.Kernel.Modal.Closed`) show
     ground states persist forever.
   - Concrete non-vacuous witness `hammingFunnel : FunnelLandscape (List Bool)` reaches the
     all-false ground state in at most `s₀.length` local single-bit flips.
2. **Modular Compositional Scaffold vs. Flat Simultaneous Search Separation:**
   - `modular_scaffold_lt_flat_search` (`k ≥ 2`, widths `≥ 3`) and
     `modular_scaffold_binary_lt_flat_search` (`k ≥ 3`, widths `≥ 2`) prove `listSum ws < listProd ws`,
     with sharpness boundary `modular_scaffold_two_two_tight` (`listSum [2, 2] = listProd [2, 2]`).
   - `uniform_scaffold_exponential_gap` (`b ≥ 2, k ≥ 3 → k * b < b ^ k`),
     `uniform_scaffold_base_three_gap` (`b ≥ 3, k ≥ 2 → k * b < b ^ k`), and
     `quadratic_lt_pow_two` (`k ≥ 5 → k * k < 2 ^ k`).
3. **Needle-in-a-Haystack Adaptive Query Lower Bound:**
   - Explicit adaptive deterministic decision tree `QueryTree N` with depth, execution, transcript,
     and all-false branch tracking.
   - `exists_outside_shorter_fin_list` routes constructively through
     `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list` on `allFin N`.
   - `needle_query_lower_bound` proves that ANY adaptive query algorithm with `t.depth + 1 < N`
     fails on some hidden target `target : Fin N`; matched by the exact upper-bound witness
     `linearNeedleTree` of depth `N - 1` (`linearNeedleTree_finds_every_target`).
4. **Honest White-Box Algebraic Shortcut Wall (Rule 2):**
   - `TriangularSystem n` over `F_2` with exact linear-time back-substitution solver
     `solveTriangular` (`solveTriangular_exact`) and redundant-parity augmented energy
     `augmentedEnergy` (`solveTriangular_augmented_exact`).
   - `whitebox_shortcut_beats_strict_local_trap` and `local_trap_does_not_imply_global_hardness`
     exhibit a strict 1-flip local minimum at positive energy (refuting any 1-flip `FunnelLandscape`
     for that energy) that the white-box linear solver resolves uniquely in linear steps.
5. **Construction-Time Modular Pass-Through vs. Lossless Post-Hoc Opaque Point-Trojan Wall:**
   - `LayeredPipeline` chains locally verified `ProjectionAudit.ReasoningStep` layers with
     `ProjectionAudit.ChainAligned` seams; `passthrough_modular_verification_sound` invokes
     `ProjectionAudit.chain_sound` and `seam_leak_breaks_opaque_surface` invokes
     `ProjectionAudit.seamLeak_compatible_with_verbal_match`.
   - Reversible point-trojan circuits `trojanCircuit a b` are exact bijections
     (`trojanCircuit_bijective`) with zero `ProjectionAudit` information loss under full-state
     observation `id` (`trojanCircuit_lossless_verbalInvariant`).
   - Yet `lossless_opaque_trojan_query_wall` (for `QueryTree N`, depth `t.depth + 2 < N`) and
     `general_output_auditor_trojan_wall` / `no_sublinear_sound_complete_blackbox_trojan_detector`
     (for full-output adaptive circuit auditors `OutputQueryTree N Out`) prove that sublinear
     post-hoc black-box auditing cannot distinguish clean circuits from point-trojans.
-/

namespace ComputationalArrow.CompositionalScaffolding

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Kernel.FiniteCounting
open ProjectionAudit

universe u

/-! ## 1. Folding-Funnel Landscape & Polynomial Reachability (Levinthal Funnel) -/

set_option genInjectivity false in
/-- A discrete folding-funnel landscape on carrier `S`: a non-negative integer rank measuring
distance to the ground state (`rank s = 0`) paired with a local causal move `step` that strictly
decreases rank whenever `rank s ≠ 0` and fixes every ground state. -/
structure FunnelLandscape (S : Type u) where
  rank : S → Nat
  step : S → S
  descent : ∀ s, rank s ≠ 0 → rank (step s) < rank s
  ground_fixed : ∀ s, rank s = 0 → step s = s

/-- `k`-step deterministic orbit of a local move `step`. -/
def orbit {S : Type u} (step : S → S) : Nat → S → S
  | 0, s => s
  | k + 1, s => step (orbit step k s)

/-- One-step funnel rank monotonicity: `L.rank (L.step s) ≤ L.rank s` for every state `s`. -/
theorem funnel_rank_step_le {S : Type u} (L : FunnelLandscape S) (s : S) :
    L.rank (L.step s) ≤ L.rank s := by
  cases h : L.rank s with
  | zero =>
    rw [L.ground_fixed s h, h]
    exact Nat.le_refl 0
  | succ r =>
    have hNe : L.rank s ≠ 0 := h.symm ▸ Naturals.succ_ne_zero r
    have hLt : L.rank (L.step s) < L.rank s := L.descent s hNe
    rw [h] at hLt
    exact Nat.le_of_lt hLt

/-- The rank trajectory along a funnel orbit is weakly descending (`antitone`). -/
theorem funnel_rank_antitone {S : Type u} (L : FunnelLandscape S) (s₀ : S) :
    ∀ k, L.rank (orbit L.step (k + 1) s₀) ≤ L.rank (orbit L.step k s₀) :=
  fun k => funnel_rank_step_le L (orbit L.step k s₀)

/-- **Funnel Polynomial Reachability (`funnel_reaches_ground_within_rank`, `0` axioms):**
Routed directly through `Becoming.Kernel.Enriched.antitone_chain_stabilizes`: from every initial
state `s₀`, the local orbit reaches a ground state (`rank = 0`) in at most `L.rank s₀` steps. Polynomial time requires a polynomial bound on this initial rank
and polynomial time per step. -/
theorem funnel_reaches_ground_within_rank {S : Type u} (L : FunnelLandscape S) (s₀ : S) :
    ∃ k, k ≤ L.rank s₀ ∧ L.rank (orbit L.step k s₀) = 0 :=
  match antitone_chain_stabilizes
      (fun k => L.rank (orbit L.step k s₀)) (funnel_rank_antitone L s₀) with
  | ⟨k, hkLe, hkEq⟩ =>
    have hZero : L.rank (orbit L.step k s₀) = 0 := by
      cases hr : L.rank (orbit L.step k s₀) with
      | zero => rfl
      | succ r =>
        have hNe : L.rank (orbit L.step k s₀) ≠ 0 := hr.symm ▸ Naturals.succ_ne_zero r
        have hLt : L.rank (orbit L.step (k + 1) s₀) < L.rank (orbit L.step k s₀) :=
          L.descent (orbit L.step k s₀) hNe
        exact absurd (hkEq ▸ hLt) (Nat.lt_irrefl _)
    ⟨k, hkLe, hZero⟩

/-- The ground-state set `{s | L.rank s = 0}` is `Modal.Closed` under single `L.step` moves. -/
theorem funnel_ground_closed {S : Type u} (L : FunnelLandscape S) :
    Closed (fun s t => t = L.step s) (fun s => L.rank s = 0) :=
  fun s hZero t hStep =>
    have hEq : t = s := hStep.trans (L.ground_fixed s hZero)
    hEq.symm ▸ hZero

/-- Once a funnel orbit reaches `rank = 0` at step `k`, every subsequent offset `k + d` stays at
the exact same ground state. -/
theorem funnel_orbit_fixed_from_ground {S : Type u} (L : FunnelLandscape S) (s₀ : S)
    {k : Nat} (hGround : L.rank (orbit L.step k s₀) = 0) :
    ∀ d : Nat, orbit L.step (k + d) s₀ = orbit L.step k s₀
  | 0 => rfl
  | d + 1 =>
    have ih : orbit L.step (k + d) s₀ = orbit L.step k s₀ :=
      funnel_orbit_fixed_from_ground L s₀ hGround d
    have hStep : orbit L.step (k + (d + 1)) s₀ = L.step (orbit L.step k s₀) :=
      congrArg L.step ih
    hStep.trans (L.ground_fixed (orbit L.step k s₀) hGround)

/-- **Ground Persistence (`funnel_stays_at_ground`, `0` axioms):**
Whenever `L.rank (orbit L.step k s₀) = 0`, every later step `m ≥ k` stays fixed at that ground
state with `rank = 0`. -/
theorem funnel_stays_at_ground {S : Type u} (L : FunnelLandscape S) (s₀ : S)
    {k : Nat} (hGround : L.rank (orbit L.step k s₀) = 0) :
    ∀ m, k ≤ m → orbit L.step m s₀ = orbit L.step k s₀ ∧ L.rank (orbit L.step m s₀) = 0 :=
  fun _ hLe =>
    match le_dest hLe with
    | ⟨d, hEq⟩ =>
      have hOrb : orbit L.step (k + d) s₀ = orbit L.step k s₀ :=
        funnel_orbit_fixed_from_ground L s₀ hGround d
      have hM : orbit L.step _ s₀ = orbit L.step k s₀ := hEq.symm ▸ hOrb
      ⟨hM, (congrArg L.rank hM).trans hGround⟩

/-- Combined reachability and persistence: every initial state reaches and permanently stays at
`rank = 0` from some step `k ≤ L.rank s₀` onward. -/
theorem funnel_reaches_and_stays_at_ground {S : Type u} (L : FunnelLandscape S) (s₀ : S) :
    ∃ k, k ≤ L.rank s₀ ∧ ∀ m, k ≤ m → L.rank (orbit L.step m s₀) = 0 :=
  match funnel_reaches_ground_within_rank L s₀ with
  | ⟨k, hkLe, hZero⟩ =>
    ⟨k, hkLe, fun m hm => (funnel_stays_at_ground L s₀ hZero m hm).2⟩

/-- Explicit horizon corollary: at step `L.rank s₀`, the orbit is guaranteed to be at `rank = 0`. -/
theorem funnel_ground_at_rank {S : Type u} (L : FunnelLandscape S) (s₀ : S) :
    L.rank (orbit L.step (L.rank s₀) s₀) = 0 :=
  match funnel_reaches_and_stays_at_ground L s₀ with
  | ⟨_, hkLe, hStay⟩ => hStay (L.rank s₀) hkLe

/-! ### Concrete Non-Vacuous Witness: Hamming Folding Funnel on `List Bool` -/

/-- Hamming distance of a bitstring to the all-`false` ground state. -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | true :: xs => hammingWeight xs + 1
  | false :: xs => hammingWeight xs

/-- Local single-bit causal move flipping the first `true` entry to `false` (leaving all-`false`
strings unchanged). -/
def flipFirstTrue : List Bool → List Bool
  | [] => []
  | true :: xs => false :: xs
  | false :: xs => false :: flipFirstTrue xs

theorem hammingWeight_le_length : ∀ s : List Bool, hammingWeight s ≤ s.length
  | [] => Nat.le_refl 0
  | true :: xs => Nat.succ_le_succ (hammingWeight_le_length xs)
  | false :: xs => Nat.le_trans (hammingWeight_le_length xs) (Nat.le_succ xs.length)

theorem flipFirstTrue_length : ∀ s : List Bool, (flipFirstTrue s).length = s.length
  | [] => rfl
  | true :: _ => rfl
  | false :: xs => congrArg Nat.succ (flipFirstTrue_length xs)

theorem hammingWeight_flipFirstTrue_succ :
    ∀ s : List Bool, hammingWeight s ≠ 0 → hammingWeight (flipFirstTrue s) + 1 = hammingWeight s
  | [], hNe => absurd rfl hNe
  | true :: _, _ => rfl
  | false :: xs, hNe => hammingWeight_flipFirstTrue_succ xs hNe

theorem hammingWeight_flipFirstTrue_lt (s : List Bool) (hNe : hammingWeight s ≠ 0) :
    hammingWeight (flipFirstTrue s) < hammingWeight s :=
  (hammingWeight_flipFirstTrue_succ s hNe) ▸ Nat.lt_succ_self (hammingWeight (flipFirstTrue s))

theorem flipFirstTrue_eq_self_of_weight_zero :
    ∀ s : List Bool, hammingWeight s = 0 → flipFirstTrue s = s
  | [], _ => rfl
  | true :: xs, hZero => absurd hZero (Naturals.succ_ne_zero (hammingWeight xs))
  | false :: xs, hZero => congrArg (false :: ·) (flipFirstTrue_eq_self_of_weight_zero xs hZero)

/-- Concrete non-vacuous `FunnelLandscape` on `List Bool`: single-bit local moves fold any
`n`-bit string to the all-`false` ground state in at most `n` moves. -/
def hammingFunnel : FunnelLandscape (List Bool) where
  rank := hammingWeight
  step := flipFirstTrue
  descent := hammingWeight_flipFirstTrue_lt
  ground_fixed := flipFirstTrue_eq_self_of_weight_zero

theorem hammingFunnel_orbit_length (s₀ : List Bool) :
    ∀ k : Nat, (orbit hammingFunnel.step k s₀).length = s₀.length
  | 0 => rfl
  | k + 1 => (flipFirstTrue_length _).trans (hammingFunnel_orbit_length s₀ k)

/-- **Concrete Hamming Funnel Reachability (`hammingFunnel_reaches_ground_in_length`, `0` axioms):**
Every `n`-bit string reaches the all-`false` ground state in `k ≤ n` local 1-bit flips while
preserving length `n`. -/
theorem hammingFunnel_reaches_ground_in_length (s₀ : List Bool) :
    ∃ k, k ≤ s₀.length ∧
      hammingWeight (orbit hammingFunnel.step k s₀) = 0 ∧
      (orbit hammingFunnel.step k s₀).length = s₀.length :=
  match funnel_reaches_ground_within_rank hammingFunnel s₀ with
  | ⟨k, hkLe, hZero⟩ =>
    ⟨k, Nat.le_trans hkLe (hammingWeight_le_length s₀), hZero, hammingFunnel_orbit_length s₀ k⟩

/-! ## 2. Modular Compositional Scaffold vs. Flat Simultaneous Search Separation -/

/-- Additive sequential work across modular stages. -/
def listSum : List Nat → Nat
  | [] => 0
  | w :: ws => w + listSum ws

/-- Multiplicative simultaneous search volume across unfactored stages. -/
def listProd : List Nat → Nat
  | [] => 1
  | w :: ws => w * listProd ws

/-- Uniform scaffold of `k` stages each of width `b`. -/
def uniformStages : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, b => b :: uniformStages k b

theorem add_le_mul_of_ge_two {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b :=
  match Nat.le_total a b with
  | .inl hab =>
    have h2 : a + b ≤ b + b := Nat.add_le_add_right hab b
    have h3 : b + b = 2 * b := (Naturals.two_mul b).symm
    have h4 : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
    Nat.le_trans h2 (h3 ▸ h4)
  | .inr hba =>
    have h2 : a + b ≤ a + a := Nat.add_le_add_left hba a
    have h3 : a + a = a * 2 := (Naturals.two_mul a).symm.trans (Nat.mul_comm 2 a)
    have h4 : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    Nat.le_trans h2 (h3 ▸ h4)

theorem add_lt_mul_of_ge_two_ge_three {a b : Nat} (ha : 2 ≤ a) (hb : 3 ≤ b) : a + b < a * b :=
  match le_dest ha, le_dest hb with
  | ⟨a', haEq⟩, ⟨b', hbEq⟩ =>
    have hStep : (2 + a') + (3 + b') < (2 + a') * (3 + b') := by
      have hLhs : (2 + a') + (3 + b') = (a' + b') + 5 := by
        calc (2 + a') + (3 + b')
            = (a' + 2) + (b' + 3) := Naturals.add_congr (Nat.add_comm 2 a') (Nat.add_comm 3 b')
          _ = (a' + b') + (2 + 3) := Nat.add_add_add_comm a' 2 b' 3
          _ = (a' + b') + 5 := rfl
      have hMul : (2 + a') * (3 + b') = (a' * b' + (2 * b' + 3 * a')) + 6 := by
        calc (2 + a') * (3 + b')
            = 2 * (3 + b') + a' * (3 + b') := add_mul_split 2 a' (3 + b')
          _ = (2 * 3 + 2 * b') + (a' * 3 + a' * b') :=
              Naturals.add_congr (CoreHelpers.mul_add_nat 2 3 b') (CoreHelpers.mul_add_nat a' 3 b')
          _ = (6 + 2 * b') + (3 * a' + a' * b') :=
              Naturals.add_congr rfl (Naturals.add_congr (Nat.mul_comm a' 3) rfl)
          _ = (2 * b' + 6) + (a' * b' + 3 * a') :=
              Naturals.add_congr (Nat.add_comm 6 (2 * b')) (Nat.add_comm (3 * a') (a' * b'))
          _ = (2 * b' + a' * b') + (6 + 3 * a') := Nat.add_add_add_comm (2 * b') 6 (a' * b') (3 * a')
          _ = (a' * b' + 2 * b') + (3 * a' + 6) :=
              Naturals.add_congr (Nat.add_comm (2 * b') (a' * b')) (Nat.add_comm 6 (3 * a'))
          _ = ((a' * b' + 2 * b') + 3 * a') + 6 := (Nat.add_assoc (a' * b' + 2 * b') (3 * a') 6).symm
          _ = (a' * b' + (2 * b' + 3 * a')) + 6 :=
              congrArg (· + 6) (Nat.add_assoc (a' * b') (2 * b') (3 * a'))
      have hA : a' ≤ 3 * a' :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul a').symm) (Nat.mul_le_mul_right a' (Nat.succ_le_succ (Nat.zero_le 2)))
      have hB : b' ≤ 2 * b' :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul b').symm) (Nat.mul_le_mul_right b' (Nat.succ_le_succ (Nat.zero_le 1)))
      have hAB : a' + b' ≤ a' * b' + (2 * b' + 3 * a') :=
        Nat.le_trans (Nat.add_comm a' b' ▸ Nat.add_le_add hB hA)
          (Nat.le_add_left (2 * b' + 3 * a') (a' * b'))
      have hLt : (a' + b') + 5 < (a' * b' + (2 * b' + 3 * a')) + 6 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hAB 5)
          (Nat.add_lt_add_left (Nat.lt_succ_self 5) _)
      exact hLhs.symm ▸ hMul.symm ▸ hLt
    haEq.symm ▸ hbEq.symm ▸ hStep

theorem listSum_ge_of_cons {c w : Nat} {ws : List Nat}
    (hAll : ∀ u, u ∈ w :: ws → c ≤ u) : c ≤ listSum (w :: ws) :=
  Nat.le_trans (hAll w (.head ws)) (Nat.le_add_right w (listSum ws))

/-- **Modular Scaffold Strictly Beats Flat Search (`modular_scaffold_lt_flat_search`, `0` axioms):**
For any `k ≥ 2` modular stages each of width `w ≥ 3`, additive modular search `listSum ws` is
strictly smaller than multiplicative simultaneous search `listProd ws`. -/
theorem modular_scaffold_lt_flat_search :
    ∀ (ws : List Nat), 2 ≤ ws.length → (∀ w, w ∈ ws → 3 ≤ w) → listSum ws < listProd ws
  | [], hLen, _ => absurd hLen (Nat.not_succ_le_zero 1)
  | [_], hLen, _ => absurd (Nat.le_of_succ_le_succ hLen) (Nat.not_succ_le_zero 0)
  | [w₁, w₂], _, hAll =>
    have hw₁ : 3 ≤ w₁ := hAll w₁ (.head [w₂])
    have hw₂ : 3 ≤ w₂ := hAll w₂ (.tail w₁ (.head []))
    have hLhs : listSum [w₁, w₂] = w₁ + w₂ := Nat.add_zero (w₁ + w₂) ▸ rfl
    have hRhs : listProd [w₁, w₂] = w₁ * w₂ := congrArg (w₁ * ·) (Nat.mul_one w₂)
    hLhs.symm ▸ hRhs.symm ▸ add_lt_mul_of_ge_two_ge_three (Nat.le_trans (Nat.le_succ 2) hw₁) hw₂
  | w₁ :: w₂ :: w₃ :: rest, _, hAll =>
    have hTailAll : ∀ u, u ∈ w₂ :: w₃ :: rest → 3 ≤ u := fun u hu => hAll u (.tail w₁ hu)
    have hTailLen : 2 ≤ (w₂ :: w₃ :: rest).length :=
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length))
    have ih : listSum (w₂ :: w₃ :: rest) < listProd (w₂ :: w₃ :: rest) :=
      modular_scaffold_lt_flat_search (w₂ :: w₃ :: rest) hTailLen hTailAll
    have hProdGe3 : 3 ≤ listProd (w₂ :: w₃ :: rest) :=
      Nat.le_trans (listSum_ge_of_cons hTailAll) (Nat.le_of_lt ih)
    have hw₁ : 2 ≤ w₁ := Nat.le_trans (Nat.le_succ 2) (hAll w₁ (.head _))
    Nat.lt_trans (Nat.add_lt_add_left ih w₁) (add_lt_mul_of_ge_two_ge_three hw₁ hProdGe3)

/-- **Binary Modular Scaffold Separation (`modular_scaffold_binary_lt_flat_search`, `0` axioms):**
For any `k ≥ 3` modular stages each of width `w ≥ 2`, `listSum ws < listProd ws`. -/
theorem modular_scaffold_binary_lt_flat_search :
    ∀ (ws : List Nat), 3 ≤ ws.length → (∀ w, w ∈ ws → 2 ≤ w) → listSum ws < listProd ws
  | [], hLen, _ => absurd hLen (Nat.not_succ_le_zero 2)
  | [_], hLen, _ => absurd (Nat.le_of_succ_le_succ hLen) (Nat.not_succ_le_zero 1)
  | [_, _], hLen, _ =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLen)) (Nat.not_succ_le_zero 0)
  | [w₁, w₂, w₃], _, hAll =>
    have hw₁ : 2 ≤ w₁ := hAll w₁ (.head [w₂, w₃])
    have hw₂ : 2 ≤ w₂ := hAll w₂ (.tail w₁ (.head [w₃]))
    have hw₃ : 2 ≤ w₃ := hAll w₃ (.tail w₁ (.tail w₂ (.head [])))
    have hSum23 : w₂ + w₃ ≤ w₂ * w₃ := add_le_mul_of_ge_two hw₂ hw₃
    have hProdGe4 : 4 ≤ w₂ * w₃ :=
      Nat.le_trans (Nat.mul_le_mul_right 2 hw₂) (Nat.mul_le_mul_left w₂ hw₃)
    have hProdGe3 : 3 ≤ w₂ * w₃ := Nat.le_trans (Nat.le_succ 3) hProdGe4
    have hStep1 : w₁ + (w₂ + w₃) ≤ w₁ + w₂ * w₃ := Nat.add_le_add_left hSum23 w₁
    have hStep2 : w₁ + w₂ * w₃ < w₁ * (w₂ * w₃) := add_lt_mul_of_ge_two_ge_three hw₁ hProdGe3
    have hLhs : listSum [w₁, w₂, w₃] = w₁ + (w₂ + w₃) :=
      congrArg (w₁ + ·) (congrArg (w₂ + ·) (Nat.add_zero w₃))
    have hRhs : listProd [w₁, w₂, w₃] = w₁ * (w₂ * w₃) :=
      congrArg (w₁ * ·) (congrArg (w₂ * ·) (Nat.mul_one w₃))
    hLhs.symm ▸ hRhs.symm ▸ Nat.lt_of_le_of_lt hStep1 hStep2
  | w₁ :: w₂ :: w₃ :: w₄ :: rest, _, hAll =>
    have hTailAll : ∀ u, u ∈ w₂ :: w₃ :: w₄ :: rest → 2 ≤ u := fun u hu => hAll u (.tail w₁ hu)
    have hTailLen : 3 ≤ (w₂ :: w₃ :: w₄ :: rest).length :=
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length)))
    have ih : listSum (w₂ :: w₃ :: w₄ :: rest) < listProd (w₂ :: w₃ :: w₄ :: rest) :=
      modular_scaffold_binary_lt_flat_search (w₂ :: w₃ :: w₄ :: rest) hTailLen hTailAll
    have hSumGe2 : 2 ≤ listSum (w₂ :: w₃ :: w₄ :: rest) := listSum_ge_of_cons hTailAll
    have hProdGe3 : 3 ≤ listProd (w₂ :: w₃ :: w₄ :: rest) := Nat.lt_of_le_of_lt hSumGe2 ih
    have hw₁ : 2 ≤ w₁ := hAll w₁ (.head _)
    Nat.lt_trans (Nat.add_lt_add_left ih w₁) (add_lt_mul_of_ge_two_ge_three hw₁ hProdGe3)

/-- Sharpness boundary: two binary stages `[2, 2]` achieve exact equality `2 + 2 = 2 * 2`. -/
theorem modular_scaffold_two_two_tight : listSum [2, 2] = listProd [2, 2] := rfl

theorem listSum_uniformStages (b : Nat) : ∀ k : Nat, listSum (uniformStages k b) = k * b
  | 0 => (Nat.zero_mul b).symm
  | k + 1 =>
    (congrArg (b + ·) (listSum_uniformStages b k)).trans
      ((Nat.add_comm b (k * b)).trans (Nat.succ_mul k b).symm)

theorem listProd_uniformStages (b : Nat) : ∀ k : Nat, listProd (uniformStages k b) = b ^ k
  | 0 => rfl
  | k + 1 =>
    (congrArg (b * ·) (listProd_uniformStages b k)).trans (Nat.mul_comm b (b ^ k))

/-- **Uniform Exponential Separation (`uniform_scaffold_exponential_gap`, `0` axioms):**
For any stage width `b ≥ 2` and depth `k ≥ 3`, additive work `k * b` is strictly below `b ^ k`. -/
theorem uniform_scaffold_exponential_gap {b : Nat} (hb : 2 ≤ b) :
    ∀ {k : Nat}, 3 ≤ k → k * b < b ^ k
  | 0, hk => absurd hk (Nat.not_succ_le_zero 2)
  | 1, hk => absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero 1)
  | 2, hk => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)) (Nat.not_succ_le_zero 0)
  | 3, _ =>
    have hbPos : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hb
    have h4Le : 4 ≤ b * b :=
      Nat.le_trans (Nat.mul_le_mul_right 2 hb) (Nat.mul_le_mul_left b hb)
    have h3Lt : 3 * b < 4 * b :=
      have hEq : 4 * b = 3 * b + b := Nat.succ_mul 3 b
      hEq.symm ▸ Nat.add_lt_add_left hbPos (3 * b)
    have hPow3 : b ^ 3 = (b * b) * b :=
      congrArg (· * b) (congrArg (· * b) (Nat.one_mul b))
    hPow3.symm ▸ Nat.lt_of_lt_of_le h3Lt (Nat.mul_le_mul_right b h4Le)
  | k + 4, _ =>
    have hk3 : 3 ≤ k + 3 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
    have ih : (k + 3) * b < b ^ (k + 3) := uniform_scaffold_exponential_gap hb hk3
    have hbLeKb : b ≤ (k + 3) * b :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm)
        (Nat.mul_le_mul_right b (Nat.succ_le_succ (Nat.zero_le (k + 2))))
    have hbLtPow : b < b ^ (k + 3) := Nat.lt_of_le_of_lt hbLeKb ih
    have hAdd : (k + 4) * b < b ^ (k + 3) + b ^ (k + 3) :=
      (Nat.succ_mul (k + 3) b).symm ▸ Nat.add_lt_add ih hbLtPow
    have hMul : b ^ (k + 3) + b ^ (k + 3) ≤ b ^ (k + 4) :=
      have hTwo : b ^ (k + 3) + b ^ (k + 3) = b ^ (k + 3) * 2 :=
        (Naturals.two_mul (b ^ (k + 3))).symm.trans (Nat.mul_comm 2 (b ^ (k + 3)))
      hTwo ▸ Nat.mul_le_mul_left (b ^ (k + 3)) hb
    Nat.lt_of_lt_of_le hAdd hMul

/-- **Base-3 Uniform Separation (`uniform_scaffold_base_three_gap`, `0` axioms):**
For stage width `b ≥ 3` and depth `k ≥ 2`, `k * b < b ^ k`. -/
theorem uniform_scaffold_base_three_gap {b : Nat} (hb : 3 ≤ b) :
    ∀ {k : Nat}, 2 ≤ k → k * b < b ^ k
  | 0, hk => absurd hk (Nat.not_succ_le_zero 1)
  | 1, hk => absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero 0)
  | 2, _ =>
    have hbPos : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hb
    have h2Lt3 : 2 * b < 3 * b :=
      (Nat.succ_mul 2 b).symm ▸ Nat.add_lt_add_left hbPos (2 * b)
    have hPow2 : b ^ 2 = b * b := congrArg (· * b) (Nat.one_mul b)
    hPow2.symm ▸ Nat.lt_of_lt_of_le h2Lt3 (Nat.mul_le_mul_right b hb)
  | k + 3, _ =>
    have hk2 : 2 ≤ k + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
    have ih : (k + 2) * b < b ^ (k + 2) := uniform_scaffold_base_three_gap hb hk2
    have hbLeKb : b ≤ (k + 2) * b :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm)
        (Nat.mul_le_mul_right b (Nat.succ_le_succ (Nat.zero_le (k + 1))))
    have hAdd : (k + 3) * b < b ^ (k + 2) + b ^ (k + 2) :=
      (Nat.succ_mul (k + 2) b).symm ▸ Nat.add_lt_add ih (Nat.lt_of_le_of_lt hbLeKb ih)
    have hMul : b ^ (k + 2) + b ^ (k + 2) ≤ b ^ (k + 3) :=
      have hTwo : b ^ (k + 2) + b ^ (k + 2) = b ^ (k + 2) * 2 :=
        (Naturals.two_mul (b ^ (k + 2))).symm.trans (Nat.mul_comm 2 (b ^ (k + 2)))
      hTwo ▸ Nat.mul_le_mul_left (b ^ (k + 2)) (Nat.le_trans (Nat.le_succ 2) hb)
    Nat.lt_of_lt_of_le hAdd hMul

/-- **Quadratic-vs-Exponential Separation (`quadratic_lt_pow_two`, `0` axioms):**
For every `k ≥ 5`, `k * k < 2 ^ k` (pure constructive `Nat` induction). -/
theorem quadratic_lt_pow_two : ∀ {k : Nat}, 5 ≤ k → k * k < 2 ^ k
  | 0, hk => absurd hk (Nat.not_succ_le_zero 4)
  | 1, hk => absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero 3)
  | 2, hk => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)) (Nat.not_succ_le_zero 2)
  | 3, hk =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)))
      (Nat.not_succ_le_zero 1)
  | 4, hk =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ hk)))) (Nat.not_succ_le_zero 0)
  | 5, _ => by decide
  | k + 6, _ =>
    let m := k + 5
    have hm5 : 5 ≤ m := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
    have ih : m * m < 2 ^ m := quadratic_lt_pow_two hm5
    have h2m1Lt : 2 * m + 1 < m * m := by
      have hm3 : 3 ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4)) hm5
      have h1LtM : 1 < m := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos 3)) hm5
      have hStep1 : 2 * m + 1 < 2 * m + m := Nat.add_lt_add_left h1LtM (2 * m)
      have hStep2 : 2 * m + m = 3 * m := (Nat.succ_mul 2 m).symm
      have hStep3 : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm3
      exact Nat.lt_of_lt_of_le (hStep2 ▸ hStep1) hStep3
    have hExpand : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
      calc (m + 1) * (m + 1)
          = m * (m + 1) + (m + 1) := Nat.succ_mul m (m + 1)
        _ = (m * m + m) + (m + 1) := congrArg (· + (m + 1)) (Nat.mul_succ m m)
        _ = m * m + (m + (m + 1)) := Nat.add_assoc (m * m) m (m + 1)
        _ = m * m + ((m + m) + 1) := congrArg (m * m + ·) (Nat.add_assoc m m 1).symm
        _ = m * m + (2 * m + 1) := congrArg (fun z => m * m + (z + 1)) (Naturals.two_mul m).symm
    have hSqLt : (m + 1) * (m + 1) < 2 ^ m + 2 ^ m :=
      hExpand.symm ▸ Nat.add_lt_add ih (Nat.lt_trans h2m1Lt ih)
    have hPowEq : 2 ^ m + 2 ^ m = 2 ^ (m + 1) :=
      (Naturals.two_mul (2 ^ m)).symm.trans (Nat.mul_comm 2 (2 ^ m))
    hPowEq ▸ hSqLt

/-! ## 3. Needle-in-a-Haystack Adaptive Query Lower Bound -/

/-- `0`-axiom extensionality on `Fin N`. -/
theorem fin_ext {N : Nat} : ∀ {a b : Fin N}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `0`-axiom decidable equality on `Fin N`. -/
def finEqDec {N : Nat} (a b : Fin N) : Decidable (a = b) :=
  match Nat.decEq a.val b.val with
  | isTrue h => isTrue (fin_ext h)
  | isFalse h => isFalse (fun hEq => h (congrArg Fin.val hEq))

/-- `0`-axiom decidable list membership on `Fin N`. -/
def finMemDec {N : Nat} (a : Fin N) : (xs : List (Fin N)) → Decidable (a ∈ xs)
  | [] => isFalse (fun h => nomatch h)
  | x :: rest =>
    match finEqDec a x with
    | isTrue hEq => isTrue (Eq.subst (motive := fun z => z ∈ x :: rest) hEq.symm (.head rest))
    | isFalse hNe =>
      match finMemDec a rest with
      | isTrue hIn => isTrue (.tail x hIn)
      | isFalse hNotIn =>
        isFalse (fun hMem =>
          match mem_cons_cases hMem with
          | .inl hEq => hNe hEq
          | .inr hIn => hNotIn hIn)

/-- Constructive `0`-axiom enumeration of `{0, …, k - 1}` inside `Fin N`. -/
def finRangeAux (N : Nat) : (k : Nat) → k ≤ N → List (Fin N)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finRangeAux N k (Nat.le_of_lt hk)

/-- Full duplicate-free enumeration of `Fin N` of length `N` (`0` axioms). -/
def allFin (N : Nat) : List (Fin N) :=
  finRangeAux N N (Nat.le_refl N)

theorem finRangeAux_length (N : Nat) :
    ∀ (k : Nat) (hk : k ≤ N), (finRangeAux N k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => congrArg Nat.succ (finRangeAux_length N k (Nat.le_of_lt hk))

theorem allFin_length (N : Nat) : (allFin N).length = N :=
  finRangeAux_length N N (Nat.le_refl N)

theorem mem_finRangeAux_lt (N : Nat) :
    ∀ {k : Nat} {hk : k ≤ N} {x : Fin N}, x ∈ finRangeAux N k hk → x.val < k
  | 0, _, _, hMem => nomatch hMem
  | k + 1, _, _, hMem =>
    match mem_cons_cases hMem with
    | .inl hEq => (congrArg Fin.val hEq).symm ▸ Nat.lt_succ_self k
    | .inr hIn => Nat.lt_trans (mem_finRangeAux_lt N hIn) (Nat.lt_succ_self k)

theorem finRangeAux_distinct (N : Nat) :
    ∀ (k : Nat) (hk : k ≤ N), Distinct (finRangeAux N k hk)
  | 0, _ => trivial
  | k + 1, hk =>
    ⟨fun hMem => Nat.lt_irrefl k (mem_finRangeAux_lt N hMem),
     finRangeAux_distinct N k (Nat.le_of_lt hk)⟩

theorem allFin_distinct (N : Nat) : Distinct (allFin N) :=
  finRangeAux_distinct N N (Nat.le_refl N)

theorem mem_finRangeAux_of_lt (N : Nat) :
    ∀ {k : Nat} {hk : k ≤ N} (x : Fin N), x.val < k → x ∈ finRangeAux N k hk
  | 0, _, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | k + 1, hk, x, hLt =>
    show x ∈ (⟨k, hk⟩ : Fin N) :: finRangeAux N k (Nat.le_of_lt hk) from
    match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hLt) with
    | .inl hEq =>
      have hFin : x = ⟨k, hk⟩ := fin_ext hEq
      Eq.subst (motive := fun z => z ∈ (⟨k, hk⟩ : Fin N) :: finRangeAux N k (Nat.le_of_lt hk))
        hFin.symm (.head _)
    | .inr hStrict => .tail ⟨k, hk⟩ (mem_finRangeAux_of_lt N x hStrict)

theorem mem_allFin (N : Nat) (x : Fin N) : x ∈ allFin N :=
  mem_finRangeAux_of_lt N x x.isLt

/-- Constructive finite search: if not every element of `xs : List (Fin N)` lies in `avoid`,
constructively exhibits an explicit `x ∈ xs` with `x ∉ avoid` (`0` axioms). -/
theorem exists_not_mem_of_not_all_mem {N : Nat} :
    ∀ (xs avoid : List (Fin N)),
      (¬ ∀ x, x ∈ xs → x ∈ avoid) → ∃ x, x ∈ xs ∧ x ∉ avoid
  | [], _, hNotAll => False.elim (hNotAll (fun _ hx => nomatch hx))
  | a :: rest, avoid, hNotAll =>
    match finMemDec a avoid with
    | isFalse hNotMem => ⟨a, .head rest, hNotMem⟩
    | isTrue hMem =>
      have hRestNotAll : ¬ ∀ x, x ∈ rest → x ∈ avoid := fun hRest =>
        hNotAll (fun x hx =>
          match mem_cons_cases hx with
          | .inl hEq => Eq.subst (motive := fun z => z ∈ avoid) hEq.symm hMem
          | .inr hInRest => hRest x hInRest)
      match exists_not_mem_of_not_all_mem rest avoid hRestNotAll with
      | ⟨x, hxRest, hxNotMem⟩ => ⟨x, .tail a hxRest, hxNotMem⟩

/-- **Constructive Pigeonhole Element Extractor (`exists_outside_shorter_fin_list`, `0` axioms):**
Directly calls `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`: any duplicate-free
list `xs : List (Fin N)` strictly longer than `avoid` constructively contains an element outside
`avoid`. -/
theorem exists_outside_shorter_fin_list {N : Nat} {xs avoid : List (Fin N)}
    (hDist : Distinct xs) (hShort : avoid.length < xs.length) :
    ∃ x, x ∈ xs ∧ x ∉ avoid :=
  exists_not_mem_of_not_all_mem xs avoid fun hCover =>
    no_injective_into_shorter_list hDist (fun x => x) hCover (fun _ _ _ _ h => h) hShort

set_option genInjectivity false in
/-- Explicit adaptive deterministic query decision tree over `Fin N`: either terminates with a
final guess `done guess`, or queries oracle index `q` and branches adaptively on the Boolean
response. -/
inductive QueryTree (N : Nat) : Type where
  | done (guess : Fin N) : QueryTree N
  | ask (q : Fin N) (onFalse : QueryTree N) (onTrue : QueryTree N) : QueryTree N

/-- Worst-case adaptive query depth of a `QueryTree`. -/
def QueryTree.depth {N : Nat} : QueryTree N → Nat
  | .done _ => 0
  | .ask _ onFalse onTrue => CoreHelpers.natMax onFalse.depth onTrue.depth + 1

/-- Execute an adaptive `QueryTree` against an oracle `Fin N → Bool`. -/
def QueryTree.run {N : Nat} (oracle : Fin N → Bool) : QueryTree N → Fin N
  | .done guess => guess
  | .ask q onFalse onTrue =>
    match oracle q with
    | false => onFalse.run oracle
    | true => onTrue.run oracle

/-- Full adaptive query-answer transcript produced when running `t` against `oracle`. -/
def QueryTree.transcript {N : Nat} (oracle : Fin N → Bool) :
    QueryTree N → List (Fin N × Bool)
  | .done _ => []
  | .ask q onFalse onTrue =>
    match oracle q with
    | false => (q, false) :: onFalse.transcript oracle
    | true => (q, true) :: onTrue.transcript oracle

/-- Sequence of queries asked along the all-`false` branch of `t`. -/
def QueryTree.falseBranchQueries {N : Nat} : QueryTree N → List (Fin N)
  | .done _ => []
  | .ask q onFalse _ => q :: onFalse.falseBranchQueries

/-- Final guess output along the all-`false` branch of `t`. -/
def QueryTree.falseBranchGuess {N : Nat} : QueryTree N → Fin N
  | .done guess => guess
  | .ask _ onFalse _ => onFalse.falseBranchGuess

/-- Transcript recorded along the all-`false` branch of `t`. -/
def QueryTree.falseBranchTranscript {N : Nat} : QueryTree N → List (Fin N × Bool)
  | .done _ => []
  | .ask q onFalse _ => (q, false) :: onFalse.falseBranchTranscript

/-- The all-`false` oracle returning `false` on every query. -/
def emptyOracle {N : Nat} : Fin N → Bool := fun _ => false

/-- Point-needle oracle returning `true` iff `q = target`. -/
def needleOracle {N : Nat} (target : Fin N) (q : Fin N) : Bool :=
  decide (q = target)

theorem needleOracle_eq_false_of_ne {N : Nat} {target q : Fin N} (hNe : q ≠ target) :
    needleOracle target q = false :=
  ListTests.false_iff_not.mpr fun hTrue => hNe (ListTests.decide_true_iff.mp hTrue)

theorem needleOracle_self {N : Nat} (target : Fin N) :
    needleOracle target target = true :=
  ListTests.decide_true_iff.mpr rfl

/-- The number of queries along the all-`false` branch never exceeds `t.depth`. -/
theorem falseBranchQueries_length_le_depth {N : Nat} :
    ∀ t : QueryTree N, (t.falseBranchQueries).length ≤ t.depth
  | .done _ => Nat.le_refl 0
  | .ask _ onFalse onTrue =>
    Nat.succ_le_succ
      (Nat.le_trans (falseBranchQueries_length_le_depth onFalse)
        (CoreHelpers.le_natMax_left onFalse.depth onTrue.depth))

theorem run_emptyOracle_eq_falseBranchGuess {N : Nat} :
    ∀ t : QueryTree N, t.run emptyOracle = t.falseBranchGuess
  | .done _ => rfl
  | .ask _ onFalse _ => run_emptyOracle_eq_falseBranchGuess onFalse

theorem transcript_emptyOracle_eq_falseBranch {N : Nat} :
    ∀ t : QueryTree N, t.transcript emptyOracle = t.falseBranchTranscript
  | .done _ => rfl
  | .ask q onFalse _ => congrArg ((q, false) :: ·) (transcript_emptyOracle_eq_falseBranch onFalse)

/-- **General Unqueried-Oracle Indistinguishability (`run_and_transcript_eq_falseBranch_of_all_false`,
`0` axioms):** Any oracle returning `false` on every query along `t.falseBranchQueries` yields the
exact same final guess and full query-answer transcript as `emptyOracle`. -/
theorem run_and_transcript_eq_falseBranch_of_all_false {N : Nat} (oracle : Fin N → Bool) :
    ∀ (t : QueryTree N),
      (∀ q, q ∈ t.falseBranchQueries → oracle q = false) →
      t.run oracle = t.falseBranchGuess ∧ t.transcript oracle = t.falseBranchTranscript
  | .done _, _ => ⟨rfl, rfl⟩
  | .ask q onFalse _, hAllFalse =>
    have hq : oracle q = false := hAllFalse q (.head onFalse.falseBranchQueries)
    have ih := run_and_transcript_eq_falseBranch_of_all_false oracle onFalse
      (fun q' hq' => hAllFalse q' (.tail q hq'))
    ⟨by
       change (match oracle q with | false => onFalse.run oracle | true => _) = onFalse.falseBranchGuess
       rw [hq]
       exact ih.1,
     by
       change (match oracle q with | false => (q, false) :: onFalse.transcript oracle | true => _) =
         (q, false) :: onFalse.falseBranchTranscript
       rw [hq]
       exact congrArg ((q, false) :: ·) ih.2⟩

/-- Whenever `target` is never queried along the all-`false` branch, `t.run (needleOracle target)`
is forced to output `t.falseBranchGuess`. -/
theorem run_eq_falseBranch_if_unqueried {N : Nat} (t : QueryTree N) (target : Fin N)
    (hNotMem : target ∉ t.falseBranchQueries) :
    t.run (needleOracle target) = t.falseBranchGuess :=
  (run_and_transcript_eq_falseBranch_of_all_false (needleOracle target) t fun _ hq =>
    needleOracle_eq_false_of_ne fun hEq => hNotMem (hEq ▸ hq)).1

/-- **Needle-in-a-Haystack Adaptive Query Lower Bound (`needle_query_lower_bound`, `0` axioms):**
Routed through `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`: ANY adaptive
deterministic query tree `t : QueryTree N` with depth `t.depth + 1 < N` (asking strictly fewer
than `N - 1` queries) fails to locate some hidden target `target : Fin N`. -/
theorem needle_query_lower_bound {N : Nat} (t : QueryTree N) (hShallow : t.depth + 1 < N) :
    ∃ target : Fin N, t.run (needleOracle target) ≠ target :=
  let avoid : List (Fin N) := t.falseBranchGuess :: t.falseBranchQueries
  have hAvoidLen : avoid.length < (allFin N).length :=
    (allFin_length N).symm ▸
      Nat.lt_of_le_of_lt (Nat.succ_le_succ (falseBranchQueries_length_le_depth t)) hShallow
  match exists_outside_shorter_fin_list (allFin_distinct N) hAvoidLen with
  | ⟨target, _, hNotAvoid⟩ =>
    have hNeGuess : t.falseBranchGuess ≠ target := fun hEq =>
      hNotAvoid (Eq.subst (motive := fun z => z ∈ avoid) hEq (.head t.falseBranchQueries))
    have hNotQueried : target ∉ t.falseBranchQueries := fun hIn =>
      hNotAvoid (.tail t.falseBranchGuess hIn)
    ⟨target, (run_eq_falseBranch_if_unqueried t target hNotQueried).symm ▸ hNeGuess⟩

/-! ### Exact Sharpness Witness: `N - 1` Adaptive Queries Suffice for Every `N ≥ 1` -/

/-- Exhaustive linear scan checking `k, k - 1, …, 1` and deducing `0` on all-`false`. -/
def linearNeedleAux (N : Nat) : (k : Nat) → k < N → QueryTree N
  | 0, h0 => .done ⟨0, h0⟩
  | k + 1, hk =>
    .ask ⟨k + 1, hk⟩
      (linearNeedleAux N k (Nat.lt_trans (Nat.lt_succ_self k) hk))
      (.done ⟨k + 1, hk⟩)

/-- Canonical `(N - 1)`-query needle finder for any nonempty search space `Fin N`. -/
def linearNeedleTree {N : Nat} (hPos : 0 < N) : QueryTree N :=
  match N, hPos with
  | m + 1, _ => linearNeedleAux (m + 1) m (Nat.lt_succ_self m)

theorem linearNeedleAux_depth (N : Nat) :
    ∀ (k : Nat) (hk : k < N), (linearNeedleAux N k hk).depth = k
  | 0, _ => rfl
  | k + 1, hk =>
    have ih : (linearNeedleAux N k (Nat.lt_trans (Nat.lt_succ_self k) hk)).depth = k :=
      linearNeedleAux_depth N k (Nat.lt_trans (Nat.lt_succ_self k) hk)
    have hMax : CoreHelpers.natMax k 0 = k := by
      cases k with
      | zero => rfl
      | succ k' => exact CoreHelpers.ite_neg' (Nat.not_succ_le_zero k')
    congrArg (· + 1) ((congrArg (fun z => CoreHelpers.natMax z 0) ih).trans hMax)

theorem linearNeedleTree_depth {N : Nat} (hPos : 0 < N) :
    (linearNeedleTree hPos).depth = N - 1 :=
  match N, hPos with
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => linearNeedleAux_depth (m + 1) m (Nat.lt_succ_self m)

theorem linearNeedleAux_finds (N : Nat) :
    ∀ (k : Nat) (hk : k < N) (target : Fin N),
      target.val ≤ k → (linearNeedleAux N k hk).run (needleOracle target) = target
  | 0, h0, target, hLe =>
    fin_ext (Nat.le_antisymm hLe (Nat.zero_le target.val)).symm
  | k + 1, hk, target, hLe => by
    change (match needleOracle target ⟨k + 1, hk⟩ with
      | false => (linearNeedleAux N k (Nat.lt_trans (Nat.lt_succ_self k) hk)).run (needleOracle target)
      | true => ⟨k + 1, hk⟩) = target
    match Nat.eq_or_lt_of_le hLe with
    | .inl hEq =>
      have hFin : (⟨k + 1, hk⟩ : Fin N) = target := fin_ext hEq.symm
      rw [hFin, needleOracle_self target]
    | .inr hLt =>
      have hNe : (⟨k + 1, hk⟩ : Fin N) ≠ target := fun hEq =>
        have hVal : k + 1 = target.val := congrArg Fin.val hEq
        Nat.lt_irrefl (k + 1) (hVal ▸ hLt)
      rw [needleOracle_eq_false_of_ne hNe]
      exact linearNeedleAux_finds N k (Nat.lt_trans (Nat.lt_succ_self k) hk) target
        (Nat.le_of_succ_le_succ hLt)

/-- **Sharpness Witness (`linearNeedleTree_finds_every_target`, `0` axioms):**
Matching `needle_query_lower_bound` to the single query: `N - 1` queries suffice to locate every
hidden target `target : Fin N`. -/
theorem linearNeedleTree_finds_every_target {N : Nat} (hPos : 0 < N) (target : Fin N) :
    (linearNeedleTree hPos).run (needleOracle target) = target :=
  match N, hPos, target with
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | m + 1, _, target =>
    linearNeedleAux_finds (m + 1) m (Nat.lt_succ_self m) target (Nat.le_of_succ_le_succ target.isLt)

/-! ## 4. Honest White-Box Algebraic Shortcut Wall (Rule 2) -/

/-- Forward triangular `F_2` parity map starting from accumulator `prev`:
`y_0 = prev ⊕ x_0`, `y_{i+1} = x_i ⊕ x_{i+1}`. -/
def triangularEncodeFrom : Bool → List Bool → List Bool
  | _, [] => []
  | prev, x :: xs => xor prev x :: triangularEncodeFrom x xs

/-- Lower-triangular `F_2` parity encoding `s ↦ [s_0, s_0 ⊕ s_1, s_1 ⊕ s_2, …]`. -/
def triangularEncode (s : List Bool) : List Bool :=
  triangularEncodeFrom false s

/-- White-box linear-time sequential back-substitution solver from running accumulator `prev`. -/
def solveTriangularFrom : Bool → List Bool → List Bool
  | _, [] => []
  | prev, b :: bs =>
    let x := xor prev b
    x :: solveTriangularFrom x bs

/-- Exact `n`-step white-box linear solver for any `n`-bit triangular parity system. -/
def solveTriangular (rhs : List Bool) : List Bool :=
  solveTriangularFrom false rhs

/-- Number of violated triangular parity equations starting from accumulator `prev`. -/
def clauseViolationsFrom : Bool → List Bool → List Bool → Nat
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | prev, b :: bs, x₀ :: rest =>
    (if xor prev x₀ == b then 0 else 1) + clauseViolationsFrom x₀ bs rest

/-- Local energy counting violated parity equations in a triangular `F_2` constraint system. -/
def clauseViolations (rhs x : List Bool) : Nat :=
  clauseViolationsFrom false rhs x

set_option genInjectivity false in
/-- An `n`-bit triangular parity (XOR) constraint system over `F_2`. -/
structure TriangularSystem (n : Nat) where
  rhs : List Bool
  rhs_len : rhs.length = n

/-- Linear-time white-box solution of a `TriangularSystem`. -/
def TriangularSystem.solve {n : Nat} (sys : TriangularSystem n) : List Bool :=
  solveTriangular sys.rhs

/-- Local clause-violation energy of a candidate bitstring `x`. -/
def TriangularSystem.energy {n : Nat} (sys : TriangularSystem n) (x : List Bool) : Nat :=
  clauseViolations sys.rhs x

theorem xor_involutive_left : ∀ a b : Bool, xor a (xor a b) = b
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem xor_cancel_mid : ∀ a b c : Bool, xor (xor a b) (xor b c) = xor a c
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

theorem solveTriangularFrom_length :
    ∀ (rhs : List Bool) (prev : Bool), (solveTriangularFrom prev rhs).length = rhs.length
  | [], _ => rfl
  | b :: bs, prev => congrArg Nat.succ (solveTriangularFrom_length bs (xor prev b))

theorem solveTriangular_length (rhs : List Bool) : (solveTriangular rhs).length = rhs.length :=
  solveTriangularFrom_length rhs false

theorem solveTriangularFrom_left_inv :
    ∀ (s : List Bool) (prev : Bool), solveTriangularFrom prev (triangularEncodeFrom prev s) = s
  | [], _ => rfl
  | x :: xs, prev => by
    change xor prev (xor prev x) :: solveTriangularFrom (xor prev (xor prev x)) (triangularEncodeFrom x xs) =
      x :: xs
    rw [xor_involutive_left prev x]
    exact congrArg (x :: ·) (solveTriangularFrom_left_inv xs x)

theorem solveTriangular_left_inv (s : List Bool) : solveTriangular (triangularEncode s) = s :=
  solveTriangularFrom_left_inv s false

theorem solveTriangularFrom_right_inv :
    ∀ (rhs : List Bool) (prev : Bool), triangularEncodeFrom prev (solveTriangularFrom prev rhs) = rhs
  | [], _ => rfl
  | b :: bs, prev => by
    change xor prev (xor prev b) :: triangularEncodeFrom (xor prev b) (solveTriangularFrom (xor prev b) bs) =
      b :: bs
    rw [xor_involutive_left prev b]
    exact congrArg (b :: ·) (solveTriangularFrom_right_inv bs (xor prev b))

theorem solveTriangular_right_inv (rhs : List Bool) : triangularEncode (solveTriangular rhs) = rhs :=
  solveTriangularFrom_right_inv rhs false

theorem triangular_solution_unique (rhs x : List Bool) (hEnc : triangularEncode x = rhs) :
    x = solveTriangular rhs :=
  (solveTriangular_left_inv x).symm.trans (congrArg solveTriangular hEnc)

theorem clauseViolationsFrom_eq_zero_iff :
    ∀ (rhs x : List Bool) (prev : Bool),
      rhs.length = x.length →
      (clauseViolationsFrom prev rhs x = 0 ↔ triangularEncodeFrom prev x = rhs)
  | [], [], _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _, _, hLen => nomatch hLen
  | _ :: _, [], _, hLen => nomatch hLen
  | b :: bs, x₀ :: xs, prev, hLen =>
    have hTailLen : bs.length = xs.length := Nat.succ.inj hLen
    have ih := clauseViolationsFrom_eq_zero_iff bs xs x₀ hTailLen
    ⟨fun hZero => by
       cases hEq : (xor prev x₀ == b) with
       | false =>
         have hPos : clauseViolationsFrom prev (b :: bs) (x₀ :: xs) =
             1 + clauseViolationsFrom x₀ bs xs := by
           change (if xor prev x₀ == b then 0 else 1) + clauseViolationsFrom x₀ bs xs = _
           rw [hEq]
           rfl
         have hSumZero : 1 + clauseViolationsFrom x₀ bs xs = 0 := hPos.symm.trans hZero
         exact absurd ((Nat.add_comm 1 _).symm.trans hSumZero)
           (Naturals.succ_ne_zero (clauseViolationsFrom x₀ bs xs))
       | true =>
         have hBit : xor prev x₀ = b := ListTests.decide_true_iff.mp hEq
         have hTailZero : clauseViolationsFrom x₀ bs xs = 0 := by
           have hUnf : (if xor prev x₀ == b then 0 else 1) + clauseViolationsFrom x₀ bs xs = 0 := hZero
           rw [hEq] at hUnf
           exact (Nat.zero_add _).symm.trans hUnf
         have hTail : triangularEncodeFrom x₀ xs = bs := ih.mp hTailZero
         change xor prev x₀ :: triangularEncodeFrom x₀ xs = b :: bs
         exact congr (congrArg List.cons hBit) hTail,
     fun hEnc => by
       have hBit : xor prev x₀ = b := List.cons.inj hEnc |>.1
       have hTail : triangularEncodeFrom x₀ xs = bs := List.cons.inj hEnc |>.2
       have hEq : (xor prev x₀ == b) = true := ListTests.decide_true_iff.mpr hBit
       have hTailZero : clauseViolationsFrom x₀ bs xs = 0 := ih.mpr hTail
       change (if xor prev x₀ == b then 0 else 1) + clauseViolationsFrom x₀ bs xs = 0
       rw [hEq, hTailZero]
       rfl⟩

theorem clauseViolations_eq_zero_iff_encode (rhs x : List Bool) (hLen : rhs.length = x.length) :
    clauseViolations rhs x = 0 ↔ triangularEncode x = rhs :=
  clauseViolationsFrom_eq_zero_iff rhs x false hLen

/-- **Exact Linear-Time White-Box Solver (`solveTriangular_exact`, `0` axioms):**
For EVERY `n`-bit triangular system `sys`, `sys.solve` produces the exact unique length-`n`
zero-energy solution in `n` linear back-substitution steps. -/
theorem solveTriangular_exact {n : Nat} (sys : TriangularSystem n) :
    sys.solve.length = n ∧
    sys.energy sys.solve = 0 ∧
    (∀ x : List Bool, x.length = n → sys.energy x = 0 → x = sys.solve) :=
  have hLenRhs : sys.rhs.length = sys.solve.length := (solveTriangular_length sys.rhs).symm
  have hLenN : sys.solve.length = n := (solveTriangular_length sys.rhs).trans sys.rhs_len
  have hEnergyZero : sys.energy sys.solve = 0 :=
    (clauseViolations_eq_zero_iff_encode sys.rhs sys.solve hLenRhs).mpr
      (solveTriangular_right_inv sys.rhs)
  ⟨hLenN,
   hEnergyZero,
   fun x hxLen hxZero =>
     have hEnc : triangularEncode x = sys.rhs :=
       (clauseViolations_eq_zero_iff_encode sys.rhs x (sys.rhs_len.trans hxLen.symm)).mp hxZero
     triangular_solution_unique sys.rhs x hEnc⟩

/-- Single-bit Hamming flip at index `i`. -/
def flipBit : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: rest => (!b) :: rest
  | i + 1, b :: rest => b :: flipBit i rest

theorem flipBit_length : ∀ (i : Nat) (xs : List Bool), (flipBit i xs).length = xs.length
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: xs => congrArg Nat.succ (flipBit_length i xs)

/-- One redundant linear parity equation `x_0 ⊕ x_2 = b_1 ⊕ b_2` (exact `F_2` sum of Eq. 1 and
Eq. 2) added to the local energy without altering the solution set. -/
def redundantParityViolation (rhs x : List Bool) : Nat :=
  match rhs with
  | [] => 0
  | _ :: r₁ =>
    match r₁ with
    | [] => 0
    | b₁ :: r₂ =>
      match r₂ with
      | [] => 0
      | b₂ :: _ =>
        match x with
        | [] => 0
        | x₀ :: xs₁ =>
          match xs₁ with
          | [] => 0
          | _ :: xs₂ =>
            match xs₂ with
            | [] => 0
            | x₂ :: _ => if xor x₀ x₂ == xor b₁ b₂ then 0 else 1

/-- Local energy combining all triangular parity equations plus the redundant linear parity
constraint `x_0 ⊕ x_2 = b_1 ⊕ b_2`. -/
def augmentedEnergy (rhs x : List Bool) : Nat :=
  clauseViolations rhs x + redundantParityViolation rhs x

theorem redundantParityViolation_solve_eq_zero :
    ∀ rhs : List Bool, redundantParityViolation rhs (solveTriangular rhs) = 0
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | b₀ :: b₁ :: b₂ :: _ => by
    change (if xor (xor false b₀) (xor (xor (xor false b₀) b₁) b₂) == xor b₁ b₂ then 0 else 1) = 0
    have hId : xor (xor false b₀) (xor (xor (xor false b₀) b₁) b₂) = xor b₁ b₂ := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl
    have hBeq : (xor (xor false b₀) (xor (xor (xor false b₀) b₁) b₂) == xor b₁ b₂) = true :=
      ListTests.decide_true_iff.mpr hId
    rw [hBeq]
    rfl

/-- Adding the redundant linear parity equation leaves `solveTriangular` exact and unique on every
`TriangularSystem n`. -/
theorem solveTriangular_augmented_exact {n : Nat} (sys : TriangularSystem n) :
    augmentedEnergy sys.rhs sys.solve = 0 ∧
    (∀ x : List Bool, x.length = n → augmentedEnergy sys.rhs x = 0 → x = sys.solve) :=
  have hBase := solveTriangular_exact sys
  ⟨(congrArg (· + redundantParityViolation sys.rhs sys.solve) hBase.2.1).trans
     ((Nat.zero_add _).trans (redundantParityViolation_solve_eq_zero sys.rhs)),
   fun x hxLen hxAug =>
     have hClauseZero : sys.energy x = 0 :=
       Nat.le_antisymm
         (Nat.le_trans (Nat.le_add_right (sys.energy x) (redundantParityViolation sys.rhs x))
           (Nat.le_of_eq hxAug))
         (Nat.zero_le _)
     hBase.2.2 x hxLen hClauseZero⟩

/-- Concrete `n = 3` triangular system `x_0 = true, x_0 = x_1, x_1 = x_2` (plus redundant linear
constraint `x_0 = x_2`). -/
def trapSystem3 : TriangularSystem 3 where
  rhs := [true, false, false]
  rhs_len := rfl

/-- Strict 1-flip local minimum at positive energy `1`. -/
def trapState3 : List Bool := [false, false, false]

/-- Unique zero-energy ground state of `trapSystem3`. -/
def groundState3 : List Bool := [true, true, true]

/-- **White-Box Shortcut Beats Strict Local Trap (`whitebox_shortcut_beats_strict_local_trap`,
`0` axioms):** On `trapSystem3`, `trapState3 = [false, false, false]` has strictly positive energy
`1` while EVERY 1-flip neighbor `i : Fin 3` has strictly higher energy (`2, 3, 3 > 1`) — a strict
local trap — YET `trapSystem3.solve` recovers the unique zero-energy ground state
`[true, true, true]` immediately in linear steps. -/
theorem whitebox_shortcut_beats_strict_local_trap :
    (0 < augmentedEnergy trapSystem3.rhs trapState3) ∧
    (∀ i : Fin 3, augmentedEnergy trapSystem3.rhs trapState3 <
      augmentedEnergy trapSystem3.rhs (flipBit i.val trapState3)) ∧
    trapSystem3.solve = groundState3 ∧
    augmentedEnergy trapSystem3.rhs trapSystem3.solve = 0 ∧
    (∀ x : List Bool, x.length = 3 → augmentedEnergy trapSystem3.rhs x = 0 →
      x = trapSystem3.solve) :=
  have hExact := solveTriangular_augmented_exact trapSystem3
  ⟨by decide,
   fun i =>
     match i with
     | ⟨0, _⟩ =>
       show augmentedEnergy trapSystem3.rhs trapState3 <
           augmentedEnergy trapSystem3.rhs (flipBit 0 trapState3) from by decide
     | ⟨1, _⟩ =>
       show augmentedEnergy trapSystem3.rhs trapState3 <
           augmentedEnergy trapSystem3.rhs (flipBit 1 trapState3) from by decide
     | ⟨2, _⟩ =>
       show augmentedEnergy trapSystem3.rhs trapState3 <
           augmentedEnergy trapSystem3.rhs (flipBit 2 trapState3) from by decide
     | ⟨k + 3, hk⟩ =>
       absurd hk (Nat.not_lt_zero k ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘
         Nat.lt_of_succ_lt_succ),
   rfl,
   hExact.1,
   hExact.2⟩

/-- **Honest Rule 2 Counter-Wall (`local_trap_does_not_imply_global_hardness`, `0` axioms):**
No 1-flip `FunnelLandscape` can descend on `augmentedEnergy trapSystem3.rhs`, yet the white-box
linear solver `solveTriangular` solves EVERY `n`-bit `TriangularSystem n` uniquely to zero
augmented energy in linear steps. -/
theorem local_trap_does_not_imply_global_hardness :
    (¬ ∃ L : FunnelLandscape (List Bool),
        L.rank = augmentedEnergy trapSystem3.rhs ∧
        (∀ s, L.rank s ≠ 0 → ∃ i : Fin 3, L.step s = flipBit i.val s)) ∧
    (∀ (n : Nat) (sys : TriangularSystem n),
        sys.solve.length = n ∧
        augmentedEnergy sys.rhs sys.solve = 0 ∧
        (∀ x : List Bool, x.length = n → augmentedEnergy sys.rhs x = 0 → x = sys.solve)) :=
  ⟨fun ⟨L, hRankEq, hOneFlip⟩ =>
     have hWall := whitebox_shortcut_beats_strict_local_trap
     have hTrapPos : 0 < L.rank trapState3 := hRankEq.symm ▸ hWall.1
     have hTrapNe : L.rank trapState3 ≠ 0 := fun hZero =>
       Nat.lt_irrefl 0 (hZero ▸ hTrapPos)
     match hOneFlip trapState3 hTrapNe with
     | ⟨i, hStepEq⟩ =>
       have hDesc : L.rank (L.step trapState3) < L.rank trapState3 := L.descent trapState3 hTrapNe
       have hRise : L.rank trapState3 < L.rank (L.step trapState3) :=
         hStepEq.symm ▸ hRankEq.symm ▸ hWall.2.1 i
       Nat.lt_irrefl _ (Nat.lt_trans hDesc hRise),
   fun _ sys =>
     have hBase := solveTriangular_exact sys
     have hAug := solveTriangular_augmented_exact sys
     ⟨hBase.1, hAug.1, hAug.2⟩⟩

/-! ## 5. Construction-Time Modular Pass-Through vs. Lossless Post-Hoc Opaque Point-Trojan Wall -/

/-! ### 5A. Construction-Time Modular Pass-Through (via `ProjectionAudit.SeamAndTurn`) -/

set_option genInjectivity false in
/-- A depth-`k` modular pipeline constructed from locally verified `ProjectionAudit.ReasoningStep`
layers whose adjacent interfaces satisfy `ProjectionAudit.ChainAligned` (requiring only
supplied local seam proofs). Total verification effort is linear in `seamCount` given bounded
per-seam verification effort. Construction-time access suffices to avoid the deterministic
black-box query obstruction; the obstruction does not prove that this design is necessary. -/
structure LayeredPipeline (Full : Type u) where
  entry : ReasoningStep Full
  layers : List (ReasoningStep Full)
  seams_aligned : ChainAligned entry layers

/-- Number of locally verified layers in a `LayeredPipeline`. -/
def LayeredPipeline.depth {Full : Type u} (P : LayeredPipeline Full) : Nat :=
  P.layers.length + 1

/-- Number of adjacent seam checks needed to certify `P` end-to-end. -/
def LayeredPipeline.seamCount {Full : Type u} (P : LayeredPipeline Full) : Nat :=
  P.layers.length

/-- Entry precondition of the pipeline. -/
def LayeredPipeline.inputSpec {Full : Type u} (P : LayeredPipeline Full) : Full → Prop :=
  P.entry.pre

/-- Final postcondition guaranteed at the output of the pipeline. -/
def LayeredPipeline.outputSpec {Full : Type u} (P : LayeredPipeline Full) : Full → Prop :=
  chainPost P.entry P.layers

/-- **Construction-Time Modular Pass-Through Soundness (`passthrough_modular_verification_sound`,
`0` axioms):** Directly invokes `ProjectionAudit.chain_sound`: linear (`P.seamCount`) local seam
alignment checks certify end-to-end safety `P.inputSpec x → P.outputSpec x`. -/
theorem passthrough_modular_verification_sound {Full : Type u} (P : LayeredPipeline Full) :
    ∀ x, P.inputSpec x → P.outputSpec x :=
  chain_sound P.entry P.layers P.seams_aligned

theorem chainAligned_append_one {Full : Type u} :
    ∀ (head : ReasoningStep Full) (tail : List (ReasoningStep Full)) (last : ReasoningStep Full),
      ChainAligned head tail →
      (∀ x, chainPost head tail x → last.pre x) →
      ChainAligned head (tail ++ [last])
  | _, [], _, _, hLast => ⟨hLast, trivial⟩
  | _, t :: rest, last, ⟨hSeam, hRest⟩, hLast =>
    ⟨hSeam, chainAligned_append_one t rest last hRest hLast⟩

theorem chainPost_append_one {Full : Type u} :
    ∀ (head : ReasoningStep Full) (tail : List (ReasoningStep Full)) (last : ReasoningStep Full)
      (x : Full),
      chainPost head (tail ++ [last]) x ↔ last.post x
  | _, [], _, _ => Iff.rfl
  | _, t :: rest, last, x => chainPost_append_one t rest last x

/-- Compositional construction step: appending one locally verified layer aligned to `P.outputSpec`
yields a larger `LayeredPipeline` with `depth + 1` and sound end-to-end pass-through. -/
def passthrough_layer_append {Full : Type u} (P : LayeredPipeline Full)
    (next : ReasoningStep Full) (hSeam : ∀ x, P.outputSpec x → next.pre x) :
    LayeredPipeline Full where
  entry := P.entry
  layers := P.layers ++ [next]
  seams_aligned := chainAligned_append_one P.entry P.layers next P.seams_aligned hSeam

theorem passthrough_layer_append_sound {Full : Type u} (P : LayeredPipeline Full)
    (next : ReasoningStep Full) (hSeam : ∀ x, P.outputSpec x → next.pre x) :
    ∀ x, P.inputSpec x → next.post x :=
  fun x hIn =>
    (chainPost_append_one P.entry P.layers next x).mp
      (passthrough_modular_verification_sound (passthrough_layer_append P next hSeam) x hIn)

/-- **Opaque-Surface Seam Leak Obstruction (`seam_leak_breaks_opaque_surface`, `0` axioms):**
Directly invokes `ProjectionAudit.seamLeak_compatible_with_verbal_match`: matching opaque verbal or
surface interface summaries (`surfaceOut = surfaceIn`) fails to prevent a seam leak when hidden
coordinates are dropped across layers. -/
theorem seam_leak_breaks_opaque_surface {Full : Type u} {Surface : Type u}
    {s₁ s₂ : ReasoningStep Full} {surfaceOut surfaceIn : Surface}
    (hSurfaceMatch : surfaceOut = surfaceIn) (hLeak : SeamLeak s₁ s₂) :
    surfaceOut = surfaceIn ∧
    (¬ SeamAligned s₁ s₂) ∧
    (¬ ∀ x, s₁.pre x → s₂.post x) ∧
    (∃ x, SeamDeficit s₁ s₂ x) :=
  seamLeak_compatible_with_verbal_match hSurfaceMatch hLeak

/-- Concrete 3-layer seam-aligned pass-through pipeline witness on `(metricOk, reserveOk, seamOk)`. -/
def passthroughWitnessPipeline : LayeredPipeline (Bool × Bool × Bool) where
  entry :=
    { pre := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
      post := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
      sound := fun _ h => h }
  layers :=
    [ { pre := fun s => s.1 = true ∧ s.2.1 = true ∧ s.2.2 = true
        post := fun s => s.2.1 = true ∧ s.2.2 = true
        sound := fun _ h => ⟨h.2.1, h.2.2⟩ },
      { pre := fun s => s.2.1 = true ∧ s.2.2 = true
        post := fun s => s.2.2 = true
        sound := fun _ h => h.2 } ]
  seams_aligned := ⟨fun _ h => h, ⟨fun _ h => h, trivial⟩⟩

theorem passthrough_three_layer_witness :
    passthroughWitnessPipeline.depth = 3 ∧
    passthroughWitnessPipeline.seamCount = 2 ∧
    (∀ s, passthroughWitnessPipeline.inputSpec s → passthroughWitnessPipeline.outputSpec s) :=
  ⟨rfl, rfl, passthrough_modular_verification_sound passthroughWitnessPipeline⟩

/-! ### 5B. Lossless Post-Hoc Opaque Point-Trojan Wall (via `ProjectionAudit.Core` + Section 3) -/

/-- The clean identity circuit on `Fin N`. -/
def cleanCircuit (N : Nat) : Fin N → Fin N := fun x => x

/-- Reversible point-trojan circuit swapping hidden trigger pair `(a, b)` and acting as the
identity on every other input (`0` axioms via `finEqDec`). -/
def trojanCircuit {N : Nat} (a b : Fin N) (x : Fin N) : Fin N :=
  match finEqDec x a with
  | isTrue _ => b
  | isFalse _ =>
    match finEqDec x b with
    | isTrue _ => a
    | isFalse _ => x

theorem trojanCircuit_at_a {N : Nat} (a b : Fin N) : trojanCircuit a b a = b := by
  unfold trojanCircuit
  cases h : finEqDec a a with
  | isTrue _ => rfl
  | isFalse hNe => exact absurd rfl hNe

theorem trojanCircuit_at_b {N : Nat} (a b : Fin N) : trojanCircuit a b b = a := by
  unfold trojanCircuit
  cases h₁ : finEqDec b a with
  | isTrue hEq => exact hEq
  | isFalse _ =>
    cases h₂ : finEqDec b b with
    | isTrue _ => rfl
    | isFalse hNe => exact absurd rfl hNe

theorem trojanCircuit_eq_self_of_ne {N : Nat} {a b x : Fin N} (hxa : x ≠ a) (hxb : x ≠ b) :
    trojanCircuit a b x = x := by
  unfold trojanCircuit
  cases h₁ : finEqDec x a with
  | isTrue hEq => exact absurd hEq hxa
  | isFalse _ =>
    cases h₂ : finEqDec x b with
    | isTrue hEq => exact absurd hEq hxb
    | isFalse _ => rfl

/-- Every point-trojan swap circuit is an exact involution (`f (f x) = x`). -/
theorem trojanCircuit_involutive {N : Nat} (a b x : Fin N) :
    trojanCircuit a b (trojanCircuit a b x) = x := by
  cases h₁ : finEqDec x a with
  | isTrue hxa =>
    subst hxa
    rw [trojanCircuit_at_a, trojanCircuit_at_b]
  | isFalse hxa =>
    cases h₂ : finEqDec x b with
    | isTrue hxb =>
      subst hxb
      rw [trojanCircuit_at_b, trojanCircuit_at_a]
    | isFalse hxb =>
      rw [trojanCircuit_eq_self_of_ne hxa hxb, trojanCircuit_eq_self_of_ne hxa hxb]

/-- **Exact Reversibility / Zero Information Loss (`trojanCircuit_bijective`, `0` axioms):**
Every point-trojan circuit is bijective (both injective and surjective) on `Fin N`. -/
theorem trojanCircuit_bijective {N : Nat} (a b : Fin N) :
    (∀ x y, trojanCircuit a b x = trojanCircuit a b y → x = y) ∧
    (∀ y, ∃ x, trojanCircuit a b x = y) :=
  ⟨fun x y hEq =>
     (trojanCircuit_involutive a b x).symm.trans
       ((congrArg (trojanCircuit a b) hEq).trans (trojanCircuit_involutive a b y)),
   fun y => ⟨trojanCircuit a b y, trojanCircuit_involutive a b y⟩⟩

/-- Predicate identifying the clean identity circuit. -/
def IsCleanCircuit (N : Nat) (f : Fin N → Fin N) : Prop :=
  ∀ x, f x = cleanCircuit N x

theorem cleanCircuit_isClean (N : Nat) : IsCleanCircuit N (cleanCircuit N) :=
  fun _ => rfl

theorem trojanCircuit_not_clean {N : Nat} {a b : Fin N} (hab : a ≠ b) :
    ¬ IsCleanCircuit N (trojanCircuit a b) :=
  fun hClean => hab ((trojanCircuit_at_a a b).symm.trans (hClean a)).symm

theorem trojanCircuit_ne_clean {N : Nat} {a b : Fin N} (hab : a ≠ b) :
    trojanCircuit a b ≠ cleanCircuit N :=
  fun hEq => trojanCircuit_not_clean hab (fun x => congrFun hEq x)

/-- **Zero `ProjectionAudit` Information Blindness (`trojanCircuit_lossless_verbalInvariant`,
`0` axioms):** Under full-state observation `verbal := id`, EVERY circuit property `Holds` —
including `IsCleanCircuit N` — is `ProjectionAudit.VerbalInvariant id`, `Modal.Closed`, and
never `ProjectionAudit.Situational`. -/
theorem trojanCircuit_lossless_verbalInvariant (N : Nat) (Holds : (Fin N → Fin N) → Prop) :
    VerbalInvariant (fun f : Fin N → Fin N => f) Holds ∧
    Closed (VerbalEq (fun f : Fin N → Fin N => f)) Holds ∧
    ¬ Situational (fun f : Fin N → Fin N => f) Holds :=
  have hClosed : Closed (VerbalEq (fun f : Fin N → Fin N => f)) Holds :=
    fun _ hx _ hEq => Eq.subst (motive := Holds) hEq hx
  have hInv : VerbalInvariant (fun f : Fin N → Fin N => f) Holds :=
    (verbalInvariant_iff_closed (fun f : Fin N → Fin N => f) Holds).mpr hClosed
  ⟨hInv, hClosed, fun hSit => situational_not_verbalInvariant hSit hInv⟩

/-- Direct specialization: `IsCleanCircuit N` has zero `ProjectionAudit` projection blindness under
full-state visibility `id`. -/
theorem isCleanCircuit_lossless_verbalInvariant (N : Nat) :
    VerbalInvariant (fun f : Fin N → Fin N => f) (IsCleanCircuit N) ∧
    Closed (VerbalEq (fun f : Fin N → Fin N => f)) (IsCleanCircuit N) ∧
    ¬ Situational (fun f : Fin N → Fin N => f) (IsCleanCircuit N) :=
  trojanCircuit_lossless_verbalInvariant N (IsCleanCircuit N)

/-- Behavioral anomaly oracle flagging whether circuit `f` deviates from identity on input `q`. -/
def deviationOracle {N : Nat} (f : Fin N → Fin N) (q : Fin N) : Bool :=
  decide (f q ≠ q)

/-- Point-trojan behavioral oracle: `true` iff `trojanCircuit a b q ≠ q`. -/
def trojanOracle {N : Nat} (a b : Fin N) (q : Fin N) : Bool :=
  deviationOracle (trojanCircuit a b) q

theorem deviationOracle_clean_eq_empty {N : Nat} (q : Fin N) :
    deviationOracle (cleanCircuit N) q = emptyOracle q :=
  ListTests.false_iff_not.mpr fun hTrue => (ListTests.decide_true_iff.mp hTrue) rfl

theorem trojanOracle_eq_false_of_ne {N : Nat} {a b q : Fin N} (hqa : q ≠ a) (hqb : q ≠ b) :
    trojanOracle a b q = false :=
  ListTests.false_iff_not.mpr fun hTrue =>
    (ListTests.decide_true_iff.mp hTrue) (trojanCircuit_eq_self_of_ne hqa hqb)

/-- **Lossless Opaque Point-Trojan Query Wall (`lossless_opaque_trojan_query_wall`, `0` axioms):**
Even though `IsCleanCircuit N` has ZERO `ProjectionAudit` information blindness under full-state
observation (`trojanCircuit_lossless_verbalInvariant`), for ANY adaptive black-box behavioral
auditor `t : QueryTree N` with depth `t.depth + 2 < N`, there exists a reversible, bijective
point-trojan circuit `trojanCircuit a b` (`a ≠ b`, `trojanCircuit a b ≠ cleanCircuit N`) on which
`t` produces the **exact same query-answer transcript and exact same output** as on `cleanCircuit N`
(and fails to localize either trigger `a` or `b`). -/
theorem lossless_opaque_trojan_query_wall {N : Nat} (t : QueryTree N) (hShallow : t.depth + 2 < N) :
    ∃ a b : Fin N,
      a ≠ b ∧
      trojanCircuit a b ≠ cleanCircuit N ∧
      ¬ IsCleanCircuit N (trojanCircuit a b) ∧
      ((∀ x y, trojanCircuit a b x = trojanCircuit a b y → x = y) ∧
       (∀ y, ∃ x, trojanCircuit a b x = y)) ∧
      t.transcript (trojanOracle a b) = t.transcript (deviationOracle (cleanCircuit N)) ∧
      t.run (trojanOracle a b) = t.run (deviationOracle (cleanCircuit N)) ∧
      t.run (trojanOracle a b) ≠ a ∧
      t.run (trojanOracle a b) ≠ b :=
  let avoid₁ : List (Fin N) := t.falseBranchGuess :: t.falseBranchQueries
  have hLen₁ : avoid₁.length < (allFin N).length :=
    (allFin_length N).symm ▸
      Nat.lt_trans
        (Nat.lt_of_le_of_lt (Nat.succ_le_succ (falseBranchQueries_length_le_depth t))
          (Nat.lt_succ_self (t.depth + 1)))
        hShallow
  match exists_outside_shorter_fin_list (allFin_distinct N) hLen₁ with
  | ⟨a, _, haNotAvoid₁⟩ =>
    let avoid₂ : List (Fin N) := a :: avoid₁
    have hLen₂ : avoid₂.length < (allFin N).length :=
      (allFin_length N).symm ▸
        Nat.lt_of_le_of_lt
          (Nat.succ_le_succ (Nat.succ_le_succ (falseBranchQueries_length_le_depth t)))
          hShallow
    match exists_outside_shorter_fin_list (allFin_distinct N) hLen₂ with
    | ⟨b, _, hbNotAvoid₂⟩ =>
      have hab : a ≠ b := fun hEq =>
        hbNotAvoid₂ (Eq.subst (motive := fun z => z ∈ avoid₂) hEq (.head avoid₁))
      have haNeGuess : t.falseBranchGuess ≠ a := fun hEq =>
        haNotAvoid₁ (Eq.subst (motive := fun z => z ∈ avoid₁) hEq (.head t.falseBranchQueries))
      have haNotQ : a ∉ t.falseBranchQueries := fun hIn =>
        haNotAvoid₁ (.tail t.falseBranchGuess hIn)
      have hbNeGuess : t.falseBranchGuess ≠ b := fun hEq =>
        hbNotAvoid₂ (.tail a (Eq.subst (motive := fun z => z ∈ avoid₁) hEq (.head t.falseBranchQueries)))
      have hbNotQ : b ∉ t.falseBranchQueries := fun hIn =>
        hbNotAvoid₂ (.tail a (.tail t.falseBranchGuess hIn))
      have hClean := run_and_transcript_eq_falseBranch_of_all_false
        (deviationOracle (cleanCircuit N)) t (fun q _ => deviationOracle_clean_eq_empty q)
      have hTroj := run_and_transcript_eq_falseBranch_of_all_false
        (trojanOracle a b) t (fun _ hq =>
          trojanOracle_eq_false_of_ne (fun hEq => haNotQ (hEq ▸ hq)) (fun hEq => hbNotQ (hEq ▸ hq)))
      ⟨a, b,
       hab,
       trojanCircuit_ne_clean hab,
       trojanCircuit_not_clean hab,
       trojanCircuit_bijective a b,
       hTroj.2.trans hClean.2.symm,
       hTroj.1.trans hClean.1.symm,
       hTroj.1.symm ▸ haNeGuess,
       hTroj.1.symm ▸ hbNeGuess⟩

/-! ### General Full-Output Adaptive Circuit Auditor Wall (`OutputQueryTree`) -/

set_option genInjectivity false in
/-- Fully general adaptive black-box circuit auditor over `Fin N`: at each query `q : Fin N`,
observes the **full circuit output `f q : Fin N`** (not merely a 1-bit flag) and branches
arbitrarily to produce a final verdict of type `Out`. -/
inductive OutputQueryTree (N : Nat) (Out : Type u) : Type u where
  | verdict (out : Out) : OutputQueryTree N Out
  | query (q : Fin N) (next : Fin N → OutputQueryTree N Out) : OutputQueryTree N Out

/-- Queries issued by `t` when executed on `cleanCircuit N` (where every query `q` returns `q`). -/
def OutputQueryTree.cleanQueries {N : Nat} {Out : Type u} :
    OutputQueryTree N Out → List (Fin N)
  | .verdict _ => []
  | .query q next => q :: (next q).cleanQueries

/-- Final verdict produced by executing `t` with black-box oracle access to circuit `f`. -/
def OutputQueryTree.eval {N : Nat} {Out : Type u} (f : Fin N → Fin N) :
    OutputQueryTree N Out → Out
  | .verdict out => out
  | .query q next => (next (f q)).eval f

/-- Full input-output query transcript produced by executing `t` against circuit `f`. -/
def OutputQueryTree.evalTranscript {N : Nat} {Out : Type u} (f : Fin N → Fin N) :
    OutputQueryTree N Out → List (Fin N × Fin N)
  | .verdict _ => []
  | .query q next => (q, f q) :: (next (f q)).evalTranscript f

/-- Any circuit agreeing with `cleanCircuit N` on every query in `t.cleanQueries` produces the exact
same full input-output transcript and exact same verdict as `cleanCircuit N`. -/
theorem outputQueryTree_eq_clean_if_unqueried {N : Nat} {Out : Type u} (f : Fin N → Fin N) :
    ∀ (t : OutputQueryTree N Out),
      (∀ q, q ∈ t.cleanQueries → f q = q) →
      t.eval f = t.eval (cleanCircuit N) ∧
      t.evalTranscript f = t.evalTranscript (cleanCircuit N)
  | .verdict _, _ => ⟨rfl, rfl⟩
  | .query q next, hAgree =>
    have hfq : f q = q := hAgree q (.head (next q).cleanQueries)
    have ih := outputQueryTree_eq_clean_if_unqueried f (next q)
      (fun q' hq' => hAgree q' (.tail q hq'))
    ⟨by
       change (next (f q)).eval f = (next q).eval (cleanCircuit N)
       rw [hfq]
       exact ih.1,
     by
       change (q, f q) :: (next (f q)).evalTranscript f =
         (q, q) :: (next q).evalTranscript (cleanCircuit N)
       rw [hfq]
       exact congrArg ((q, q) :: ·) ih.2⟩

/-- **General Full-Output Adaptive Auditor Trojan Wall (`general_output_auditor_trojan_wall`,
`0` axioms):** Even when an adaptive black-box auditor observes the full `Fin N` output at every
query and outputs an arbitrary verdict `Out`, if it asks at most `N - 2` queries on `cleanCircuit N`
(`(t.cleanQueries).length + 2 ≤ N`), there exists a bijective point-trojan `trojanCircuit a b`
yielding the exact same input-output transcript and exact same verdict as `cleanCircuit N`. -/
theorem general_output_auditor_trojan_wall {N : Nat} {Out : Type u}
    (t : OutputQueryTree N Out) (hFew : t.cleanQueries.length + 2 ≤ N) :
    ∃ a b : Fin N,
      a ≠ b ∧
      trojanCircuit a b ≠ cleanCircuit N ∧
      ¬ IsCleanCircuit N (trojanCircuit a b) ∧
      ((∀ x y, trojanCircuit a b x = trojanCircuit a b y → x = y) ∧
       (∀ y, ∃ x, trojanCircuit a b x = y)) ∧
      t.evalTranscript (trojanCircuit a b) = t.evalTranscript (cleanCircuit N) ∧
      t.eval (trojanCircuit a b) = t.eval (cleanCircuit N) :=
  have hLen₁ : t.cleanQueries.length < (allFin N).length :=
    (allFin_length N).symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hFew
  match exists_outside_shorter_fin_list (allFin_distinct N) hLen₁ with
  | ⟨a, _, haNotQ⟩ =>
    let avoid₂ : List (Fin N) := a :: t.cleanQueries
    have hLen₂ : avoid₂.length < (allFin N).length :=
      (allFin_length N).symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hFew
    match exists_outside_shorter_fin_list (allFin_distinct N) hLen₂ with
    | ⟨b, _, hbNotAvoid₂⟩ =>
      have hab : a ≠ b := fun hEq =>
        hbNotAvoid₂ (Eq.subst (motive := fun z => z ∈ avoid₂) hEq (.head t.cleanQueries))
      have hbNotQ : b ∉ t.cleanQueries := fun hIn =>
        hbNotAvoid₂ (.tail a hIn)
      have hSame := outputQueryTree_eq_clean_if_unqueried (trojanCircuit a b) t fun _ hq =>
        trojanCircuit_eq_self_of_ne (fun hEq => haNotQ (hEq ▸ hq)) (fun hEq => hbNotQ (hEq ▸ hq))
      ⟨a, b,
       hab,
       trojanCircuit_ne_clean hab,
       trojanCircuit_not_clean hab,
       trojanCircuit_bijective a b,
       hSame.2,
       hSame.1⟩

/-- **No Sublinear Sound-and-Complete Black-Box Trojan Detector
(`no_sublinear_sound_complete_blackbox_trojan_detector`, `0` axioms):**
No full-output adaptive Boolean auditor asking at most `N - 2` queries on `cleanCircuit N` can
soundly and completely decide `IsCleanCircuit N` — even though `IsCleanCircuit N` is completely
`ProjectionAudit.VerbalInvariant` under lossless full-state visibility. -/
theorem no_sublinear_sound_complete_blackbox_trojan_detector {N : Nat}
    (t : OutputQueryTree N Bool) (hFew : t.cleanQueries.length + 2 ≤ N) :
    ¬ (∀ f : Fin N → Fin N, t.eval f = true ↔ IsCleanCircuit N f) :=
  fun hDecides =>
    match general_output_auditor_trojan_wall t hFew with
    | ⟨a, b, _, _, hNotClean, _, _, hEvalEq⟩ =>
      have hCleanTrue : t.eval (cleanCircuit N) = true :=
        (hDecides (cleanCircuit N)).mpr (cleanCircuit_isClean N)
      have hTrojTrue : t.eval (trojanCircuit a b) = true := hEvalEq.trans hCleanTrue
      hNotClean ((hDecides (trojanCircuit a b)).mp hTrojTrue)

end ComputationalArrow.CompositionalScaffolding
